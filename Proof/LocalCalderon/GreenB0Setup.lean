module

public import Proof.LocalCalderon.GreenB0Bound
public import Proof.LocalCalderon.GreenB0Kern
import Mathlib

/-! B0, setup: the hypotheses of `greenKernel_exists` bundled, the solution operator `R` as a
`SolOp`, and the pointwise bound in the form `PtBd`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 Metric
open TauCeti TauCeti.MeasureTheory
open scoped ContDiff Topology ENNReal NNReal

variable {n : ℕ}

/-- The hypotheses of `greenKernel_exists`. -/
structure B0Hyp (L : Op n) (U : Opens (E n)) (R : (E n → ℂ) → E n → ℂ) : Prop where
  adm : L.Admissible U
  lin : ∀ (f₁ f₂ : E n → ℂ) (c : ℂ), R (f₁ + c • f₂) = R f₁ + c • R f₂
  ae : ∀ f₁ f₂ : E n → ℂ, f₁ =ᵐ[volume] f₂ → R f₁ =ᵐ[volume.restrict U] R f₂
  bd : ∀ K ⊆ (U : Set (E n)), IsCompact K → ∃ C : ℝ, ∀ f : E n → ℂ, MemLp f 2 volume →
    (∀ y, y ∉ K → f y = 0) →
    eLpNorm (R f) 2 (volume.restrict K) ≤ ENNReal.ofReal C * eLpNorm f 2 volume
  right : ∀ f : E n → ℂ, MemLp f 2 volume → HasCompactSupport f → tsupport f ⊆ U →
    ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, R f x * L.appT φ x = ∫ x, f x * φ x
  left : ∀ u Du D2u, H2Loc U u Du D2u → HasCompactSupport u → tsupport u ⊆ U →
    R (L.jet u Du D2u) =ᵐ[volume.restrict U] u

theorem hasCompactSupport_of_admD {A : Set (E n)} (hA : IsCompact A) {f : E n → ℂ}
    (hf : ∀ y, y ∉ A → f y = 0) : HasCompactSupport f ∧ tsupport f ⊆ A := by
  have hs : tsupport f ⊆ A := closure_minimal (fun y hy => by
    by_contra h; exact hy (hf y h)) hA.isClosed
  exact ⟨hA.of_isClosed_subset (isClosed_tsupport f) hs, hs⟩

/-- `L²` on a compact set from the bound and measurability. -/
theorem B0Hyp.memLp_R {L : Op n} {U : Opens (E n)} {R : (E n → ℂ) → E n → ℂ}
    (H : B0Hyp L U R) {A : Set (E n)} (hA : IsCompact A) (hAU : A ⊆ U) {f : E n → ℂ}
    (hf : MemLp f 2 volume) (hfA : ∀ y, y ∉ A → f y = 0) {K : Set (E n)} (hK : IsCompact K)
    (hKU : K ⊆ U) : MemLp (R f) 2 (volume.restrict K) := by
  obtain ⟨C, hC⟩ := H.bd (K ∪ A) (union_subset hKU hAU) (hK.union hA)
  have h1 := hC f hf (fun y hy => hfA y (fun h => hy (Or.inr h)))
  have h2 : eLpNorm (R f) 2 (volume.restrict K) ≤ eLpNorm (R f) 2 (volume.restrict (K ∪ A)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono subset_union_left le_rfl)
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  exact lt_of_le_of_lt (h2.trans h1) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- `R` is a solution operator for data in a compact `A ⊆ U`. -/
theorem B0Hyp.solOp {L : Op n} {U : Opens (E n)} {R : (E n → ℂ) → E n → ℂ}
    (H : B0Hyp L U R) {A : Set (E n)} (hA : IsCompact A) (hAU : A ⊆ U) : SolOp L U A R where
  lin f₁ f₂ _ _ c := by rw [H.lin]
  congr f₁ f₂ _ _ h := H.ae f₁ f₂ h
  bd K hKU hK := by
    obtain ⟨C, hC⟩ := H.bd (K ∪ A) (union_subset hKU hAU) (hK.union hA)
    refine ⟨C, fun f hf => ?_⟩
    have h1 := hC f hf.1 (fun y hy => hf.2 y (fun h => hy (Or.inr h)))
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono subset_union_left le_rfl)).trans h1
  sol f hf := by
    obtain ⟨hc, hs⟩ := hasCompactSupport_of_admD hA hf.2
    refine ⟨fun K hKU hK => H.memLp_R hA hAU hf.1 hf.2 hK hKU, fun φ h1 h2 h3 => ?_⟩
    exact H.right f hf.1 hc (hs.trans hAU) φ h1 h2 h3

/-- The pointwise bound packaged as `PtBd`. -/
theorem ptBd_of_solOp (hn : 2 ≤ n) {M : Op n} {Ω : Opens (E n)} (hM : M.Admissible Ω)
    {A : Set (E n)} (hA : IsCompact A) {S : (E n → ℂ) → E n → ℂ}
    (hS : SolOp M Ω A S) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq2 : 2 ≤ q) {W : Opens (E n)}
    (hWΩ : (W : Set (E n)) ⊆ Ω) {r : ℝ≥0} [Fact (1 ≤ (r : ℝ≥0∞))] (hr : 2 ≤ r)
    (hnr : (n : ℝ≥0∞) < 2 * r)
    (hWr : ∀ f : E n → ℂ, MemLp f q (volume.restrict A) → ∀ K ⊆ (W : Set (E n)), IsCompact K →
      MemLp (A.indicator f) r (volume.restrict K))
    (V : Opens (E n)) (hVc : IsCompact (closure (V : Set (E n))))
    (hVW : closure (V : Set (E n)) ⊆ W) :
    ∃ B, PtBd A q W (closure (V : Set (E n))) (fun f => prep (S (A.indicator f))) B := by
  obtain ⟨B, hB⟩ := supBound hn hM hA hS hq2 hWΩ hr hnr hWr V hVc hVW
  refine ⟨max B 0, le_max_right _ _, fun f hf => (reg_ind hn hM hA hS hq2 hWΩ hr hnr hWr hf).1,
    fun f₁ f₂ h₁ h₂ c x hx => prep_lin hn hM hA hS hq2 hWΩ hr hnr hWr h₁ h₂ c hx,
    fun f₁ f₂ h₁ h₂ h x hx => prep_congr hA hS hq2 h₁ h₂ h (hWΩ hx),
    fun f hf x hx => (hB f hf x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg

set_option maxHeartbeats 1000000 in
theorem memLp_apply2 {α X : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : α → X →L[ℝ] X →L[ℝ] ℂ} (hD : MemLp D 2 μ) (v w : X) :
    MemLp (fun x => D x v w) 2 μ :=
  MemLp.of_le_mul (f := fun x => D x v w) (g := D) (c := ‖v‖ * ‖w‖) hD
    ((by fun_prop : Continuous (fun T : X →L[ℝ] X →L[ℝ] ℂ => T v w)).comp_aestronglyMeasurable
      hD.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      have := (D x).le_opNorm₂ v w
      linarith)

theorem memLp_apply1 {α X : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : α → X →L[ℝ] ℂ} (hD : MemLp D 2 μ) (v : X) :
    MemLp (fun x => D x v) 2 μ :=
  MemLp.of_le_mul (f := fun x => D x v) (g := D) (c := ‖v‖) hD
    ((by fun_prop : Continuous (fun T : X →L[ℝ] ℂ => T v)).comp_aestronglyMeasurable
      hD.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      have := (D x).le_opNorm v
      linarith)

/-- `L²` bound of a jet on a compact subset. -/
theorem memLp_jet {L : Op n} {U : Opens (E n)} (hL : L.Admissible U) {K : Set (E n)}
    (hK : IsCompact K) (hKU : K ⊆ U) {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ}
    {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ} (hu : MemLp u 2 (volume.restrict K))
    (hDu : MemLp Du 2 (volume.restrict K)) (hD2u : MemLp D2u 2 (volume.restrict K)) :
    MemLp (L.jet u Du D2u) 2 (volume.restrict K) := by
  obtain ⟨ha, hb, hc, -⟩ := hL
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hbdd : ∀ {g : E n → ℂ}, ContinuousOn g U →
      AEStronglyMeasurable g (volume.restrict K) ∧ ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict K), ‖g x‖ ≤ C :=
    fun hg => by
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hg.mono hKU)
      exact ⟨(hg.mono hKU).aestronglyMeasurable hKm,
        C, (ae_restrict_iff' hKm).2 (Eventually.of_forall hC)⟩
  have hc' : MemLp L.c ⊤ (volume.restrict K) := hc K hKU hK
  obtain ⟨Cc, hCc⟩ := ae_bound_of_memLp_top hc'
  have hik : ∀ i k, MemLp (fun x => L.a x i k * D2u x (axis i) (axis k)) 2
      (volume.restrict K) := fun i k => by
    obtain ⟨m, C, hC⟩ := hbdd (ha i k).continuousOn
    have h1 : MemLp (fun x => D2u x (axis i) (axis k)) 2 (volume.restrict K) :=
      memLp_apply2 hD2u _ _
    exact memLp_mul_ae_bdd h1 m hC
  have hi : ∀ i, MemLp (fun x => ∑ k, L.a x i k * D2u x (axis i) (axis k)) 2
      (volume.restrict K) := fun i =>
    memLp_finsetSum Finset.univ (f := fun k x => L.a x i k * D2u x (axis i) (axis k))
      (fun k _ => hik i k)
  have t1 : MemLp (fun x => ∑ i, ∑ k, L.a x i k * D2u x (axis i) (axis k)) 2
      (volume.restrict K) :=
    memLp_finsetSum Finset.univ (f := fun i x => ∑ k, L.a x i k * D2u x (axis i) (axis k))
      (fun i _ => hi i)
  have t2 : MemLp (fun x => ∑ i, L.b x i * Du x (axis i)) 2 (volume.restrict K) :=
    memLp_finsetSum Finset.univ (f := fun i x => L.b x i * Du x (axis i)) (fun i _ => by
      obtain ⟨m, C, hC⟩ := hbdd (hb i).continuousOn
      have h1 : MemLp (fun x => Du x (axis i)) 2 (volume.restrict K) :=
        memLp_apply1 hDu _
      exact memLp_mul_ae_bdd h1 m hC)
  have t3 : MemLp (fun x => L.c x * u x) 2 (volume.restrict K) :=
    memLp_mul_ae_bdd hu hc'.aestronglyMeasurable hCc
  have he : L.jet u Du D2u = fun x => (-(∑ i, ∑ k, L.a x i k * D2u x (axis i) (axis k)) +
      ∑ i, L.b x i * Du x (axis i)) + L.c x * u x := by
    funext x; simp only [Op.jet]
  rw [he]
  exact (t1.neg.add t2).add t3

end LocalCalderon.Thm21.GK0
