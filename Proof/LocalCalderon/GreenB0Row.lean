module

public import Proof.LocalCalderon.GreenB0Kern
public import Proof.LocalCalderon.GreenB0Reg
import Mathlib

/-! B0, step 6: the global kernel `G(x, y) = lim_k (R ρₖ(· - y))~(x)`, its rows, measurability,
and the row identity `∫ G(x, ·) f = (R f)~(x)` for data in `Lᵠ`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 Metric
open scoped ContDiff Topology ENNReal NNReal

variable {n : ℕ}

/-- The global kernel. -/
def gK (R : (E n → ℂ) → E n → ℂ) (p : P n) : ℂ :=
  limUnder atTop (fun k => prep (R (moll k p.2)) p.1)

theorem eventually_indicator_moll {A : Set (E n)} {y : E n} (hy : y ∈ interior A) :
    ∀ᶠ k in atTop, A.indicator (moll k y) = moll k y := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with k hk
  funext z
  by_cases hz : z ∈ A
  · simp [hz]
  · rw [indicator_of_notMem hz]
    symm
    apply moll_eq_zero
    by_contra hlt
    push Not at hlt
    exact hz (interior_subset (hball (by rw [mem_ball]; linarith)))

theorem gK_eq_limUnder (R : (E n → ℂ) → E n → ℂ) {A : Set (E n)} {x y : E n}
    (hy : y ∈ interior A) :
    gK R (x, y) = limUnder atTop (fun k => Gk (fun f => prep (R (A.indicator f))) k (x, y)) := by
  unfold gK limUnder
  rw [Filter.map_congr]
  filter_upwards [eventually_indicator_moll hy] with k hk
  simp [Gk, hk]

section
variable {R : (E n → ℂ) → E n → ℂ} {A : Set (E n)} {q : ℝ≥0∞} {W V : Set (E n)} {B : ℝ}

/-- Rows of the kernel are the Riesz representers. -/
theorem row_rep (hA : IsCompact A) [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (hP : PtBd A q W V (fun f => prep (R (A.indicator f))) B) (hVW : V ⊆ W) {x : E n}
    (hx : x ∈ V) :
    ∃ a : E n → ℂ, MemLp a q.conjExponent (volume.restrict A) ∧
      eLpNorm a q.conjExponent (volume.restrict A) ≤ ENNReal.ofReal B ∧
      (∀ f, MemLp f q (volume.restrict A) → prep (R (A.indicator f)) x = ∫ y in A, a y * f y) ∧
      (∀ᵐ y, y ∈ interior A → gK R (x, y) = a y) ∧
      ∀ᵐ y, y ∈ interior A → Tendsto (fun k => Gk (fun f => prep (R (A.indicator f))) k (x, y))
        atTop (𝓝 (gK R (x, y))) := by
  obtain ⟨a, ha, hab, hrep⟩ := hP.riesz hq hA hVW hx
  have hconj : q.conjExponent.HolderConjugate q := inferInstance
  have : Fact (1 ≤ q.conjExponent) := ⟨hconj.one_le⟩
  have hT := Gk_tendsto (Φ := fun f => prep (R (A.indicator f))) hA ha
    (fun k y => hrep _ (moll_memLp k y q A))
  have hg : ∀ᵐ y, y ∈ interior A → gK R (x, y) = a y := by
    filter_upwards [hT] with y hy hyA
    rw [gK_eq_limUnder R hyA, hy.limUnder_eq, indicator_of_mem (interior_subset hyA)]
  refine ⟨a, ha, hab, hrep, hg, ?_⟩
  filter_upwards [hT, hg] with y hy hy2 hyA
  rw [hy2 hyA, ← indicator_of_mem (interior_subset hyA) a]
  exact hy

/-- Measurability of the kernel. -/
theorem gK_aesm (hA : IsCompact A) (hW : IsOpen W)
    (hP : PtBd A q W V (fun f => prep (R (A.indicator f))) B) (hVW : V ⊆ W) {Q : Set (P n)}
    (hQ : Q ⊆ interior V ×ˢ interior A) (hQm : MeasurableSet Q) :
    AEStronglyMeasurable (gK R) (volume.restrict Q) :=
  aestronglyMeasurable_of_eq_limUnder (isOpen_interior.prod isOpen_univ)
    (hP.Gk_continuousOn hA hW hVW) (fun p hp => ⟨(hQ hp).1, mem_univ _⟩) hQm
    (fun p hp => by
      obtain ⟨x, y⟩ := p
      exact gK_eq_limUnder R (hQ hp).2)

/-- **Row identity** for data in `Lᵠ(A)` supported in `K ⊆ int A`. -/
theorem row_identity {U : Set (E n)} (hA : IsCompact A) (hAU : A ⊆ U) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) (hP : PtBd A q W V (fun f => prep (R (A.indicator f))) B) (hVW : V ⊆ W)
    {x : E n} (hx : x ∈ V) {K : Set (E n)} (hKA : K ⊆ interior A) {f : E n → ℂ}
    (hf : MemLp f q (volume.restrict A)) (hf0 : ∀ y, y ∉ K → f y = 0) :
    Integrable (fun y => gK R (x, y) * f y) (volume.restrict U) ∧
      kernelOp U (gK R) f x = prep (R f) x := by
  obtain ⟨a, ha, -, hrep, hae, -⟩ := row_rep hA hq hP hVW hx
  have hAm : MeasurableSet A := hA.isClosed.measurableSet
  have hconj : q.conjExponent.HolderConjugate q := inferInstance
  have hint : Integrable (fun y => a y * f y) (volume.restrict A) := ha.integrable_mul hf
  have heq : (fun y => gK R (x, y) * f y) =ᵐ[volume] A.indicator (fun y => a y * f y) := by
    filter_upwards [hae] with y hy
    by_cases hyK : y ∈ K
    · rw [hy (hKA hyK), indicator_of_mem (interior_subset (hKA hyK))]
    · by_cases hyA : y ∈ A <;> simp [hf0 y hyK, hyA]
  have hindf : A.indicator f = f := by
    funext y
    by_cases hy : y ∈ A
    · simp [hy]
    · rw [indicator_of_notMem hy, hf0 y (fun h => hy (interior_subset (hKA h)))]
  refine ⟨((integrable_indicator_iff hAm).2 hint).restrict.congr (ae_restrict_of_ae heq.symm),
    ?_⟩
  unfold kernelOp
  rw [integral_congr_ae (ae_restrict_of_ae heq), setIntegral_indicator hAm,
    inter_eq_right.mpr hAU, ← hrep f hf, hindf]

end

end LocalCalderon.Thm21.GK0
