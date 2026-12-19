module

public import Proof.LocalCalderon.GreenB0Moll
public import Proof.LocalCalderon.Thm21Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import TauCeti.MeasureTheory.Function.Lp.Dual
import Mathlib

/-! B0, step 3: from a pointwise bounded family of solutions to kernels.

`Φ f x` stands for the continuous representative at `x` of the solution with data `f` on `A`.
A pointwise bound `|Φ f x| ≤ B ‖f‖_{L^q(A)}` gives Riesz representers `aₓ ∈ L^{q'}(A)`; the
mollified kernels `Φ (ρₖ(· - y)) x` are jointly continuous and converge to `aₓ(y)` for a.e. `y`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 Metric
open scoped ContDiff Topology ENNReal NNReal

variable {n : ℕ}

/-- A pointwise bounded linear family of continuous functions indexed by data on `A`. -/
structure PtBd (A : Set (E n)) (q : ℝ≥0∞) (W V : Set (E n))
    (Φ : (E n → ℂ) → E n → ℂ) (B : ℝ) : Prop where
  B_nonneg : 0 ≤ B
  cont : ∀ f, MemLp f q (volume.restrict A) → ContinuousOn (Φ f) W
  lin : ∀ f₁ f₂, MemLp f₁ q (volume.restrict A) → MemLp f₂ q (volume.restrict A) → ∀ c : ℂ,
    ∀ x ∈ W, Φ (f₁ + c • f₂) x = Φ f₁ x + c * Φ f₂ x
  congr : ∀ f₁ f₂, MemLp f₁ q (volume.restrict A) → MemLp f₂ q (volume.restrict A) →
    f₁ =ᵐ[volume.restrict A] f₂ → ∀ x ∈ W, Φ f₁ x = Φ f₂ x
  bd : ∀ f, MemLp f q (volume.restrict A) → ∀ x ∈ V,
    ‖Φ f x‖ ≤ B * (eLpNorm f q (volume.restrict A)).toReal

/-- The mollified kernel. -/
def Gk (Φ : (E n → ℂ) → E n → ℂ) (k : ℕ) (p : P n) : ℂ := Φ (moll k p.2) p.1

theorem moll_memLp (k : ℕ) (y : E n) (q : ℝ≥0∞) (A : Set (E n)) :
    MemLp (moll k y) q (volume.restrict A) :=
  ((moll_continuous k y).memLp_of_hasCompactSupport (moll_hasCompactSupport k y)).restrict A

section
variable {A : Set (E n)} {q : ℝ≥0∞} {W V : Set (E n)} {Φ : (E n → ℂ) → E n → ℂ} {B : ℝ}

theorem PtBd.zero (hP : PtBd A q W V Φ B) {x : E n} (hx : x ∈ W) : Φ 0 x = 0 := by
  have := hP.lin 0 0 MemLp.zero MemLp.zero 1 x hx
  simp only [smul_zero, add_zero, one_mul] at this
  linear_combination -this

theorem PtBd.sub (hP : PtBd A q W V Φ B) {f₁ f₂ : E n → ℂ} (h₁ : MemLp f₁ q (volume.restrict A))
    (h₂ : MemLp f₂ q (volume.restrict A)) {x : E n} (hx : x ∈ W) :
    Φ (f₁ - f₂) x = Φ f₁ x - Φ f₂ x := by
  have e : f₁ - f₂ = f₁ + (-1 : ℂ) • f₂ := by funext z; simp [sub_eq_add_neg]
  rw [e, hP.lin _ _ h₁ h₂ _ x hx]; ring

/-- **Riesz representers.** -/
theorem PtBd.riesz [Fact (1 ≤ q)] (hq : q ≠ ⊤) (hA : IsCompact A) (hP : PtBd A q W V Φ B)
    (hVW : V ⊆ W) {x : E n} (hx : x ∈ V) :
    ∃ a : E n → ℂ, MemLp a q.conjExponent (volume.restrict A) ∧
      eLpNorm a q.conjExponent (volume.restrict A) ≤ ENNReal.ofReal B ∧
      ∀ f, MemLp f q (volume.restrict A) → Φ f x = ∫ y in A, a y * f y := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA.measure_lt_top.ne
  have hxW := hVW hx
  have hconj : q.conjExponent.HolderConjugate q := inferInstance
  have : Fact (1 ≤ q.conjExponent) := ⟨hconj.one_le⟩
  let Λ₀ : Lp ℂ q (volume.restrict A) →ₗ[ℂ] ℂ :=
    { toFun := fun g => Φ g x
      map_add' := fun g₁ g₂ => by
        have h1 : (⇑(g₁ + g₂) : E n → ℂ) =ᵐ[volume.restrict A] ⇑g₁ + (1 : ℂ) • ⇑g₂ := by
          filter_upwards [Lp.coeFn_add g₁ g₂] with z hz
          rw [hz]; simp
        rw [hP.congr _ _ (Lp.memLp _) ((Lp.memLp g₁).add ((Lp.memLp g₂).const_smul 1)) h1 x hxW,
          hP.lin _ _ (Lp.memLp g₁) (Lp.memLp g₂) 1 x hxW, one_mul]
      map_smul' := fun c g => by
        have h1 : (⇑(c • g) : E n → ℂ) =ᵐ[volume.restrict A] (0 : E n → ℂ) + c • ⇑g := by
          filter_upwards [Lp.coeFn_smul c g] with z hz
          rw [hz]; simp
        rw [hP.congr _ _ (Lp.memLp _) (MemLp.zero.add ((Lp.memLp g).const_smul c)) h1 x hxW,
          hP.lin _ _ MemLp.zero (Lp.memLp g) c x hxW, hP.zero hxW, zero_add]
        rfl }
  let Λ : StrongDual ℂ (Lp ℂ q (volume.restrict A)) :=
    Λ₀.mkContinuous B fun g => by
      have := hP.bd _ (Lp.memLp g) x hx
      simpa [Λ₀, Lp.norm_def] using this
  set a := (Lp.dualEquiv ℂ (volume.restrict A) q.conjExponent q hq).symm Λ with ha
  refine ⟨a, Lp.memLp a, ?_, fun f hf => ?_⟩
  · have hn : ‖a‖ ≤ B := by
      rw [ha, LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ hP.B_nonneg _
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top a)]
    exact ENNReal.ofReal_le_ofReal (by rw [← Lp.norm_def]; exact hn)
  · have h1 := Lp.integral_dualEquiv_symm_mul (μ := volume.restrict A) (p := q.conjExponent)
      hq Λ (hf.toLp f)
    have h2 : Λ (hf.toLp f) = Φ f x := by
      change Φ _ x = Φ f x
      exact hP.congr _ _ (Lp.memLp _) hf hf.coeFn_toLp x hxW
    rw [← h2, ← h1, ← ha]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [hz]

/-- Joint continuity of the mollified kernel. -/
theorem PtBd.Gk_continuousOn (hA : IsCompact A) (hW : IsOpen W) (hP : PtBd A q W V Φ B)
    (hVW : V ⊆ W) (k : ℕ) : ContinuousOn (Gk Φ k) (interior V ×ˢ univ) := by
  intro p hp
  have hxV : p.1 ∈ interior V := hp.1
  have hxW : p.1 ∈ W := hVW (interior_subset hxV)
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set CA : ℝ := ((volume A) ^ q.toReal⁻¹).toReal
  have hCA : 0 ≤ CA := ENNReal.toReal_nonneg
  have hBC : 0 < B * CA + 1 := by have := mul_nonneg hP.B_nonneg hCA; linarith
  set ε' : ℝ := ε / (2 * (B * CA + 1))
  have hε' : 0 < ε' := div_pos hε (mul_pos two_pos hBC)
  obtain ⟨δ₁, hδ₁, hu⟩ := moll_uniform (n := n) k hε'
  have hc : ContinuousAt (Φ (moll k p.2)) p.1 :=
    (hP.cont _ (moll_memLp k p.2 q A)).continuousAt (hW.mem_nhds hxW)
  obtain ⟨δ₂, hδ₂, hc'⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (by positivity)
  obtain ⟨δ₃, hδ₃, hb⟩ := Metric.isOpen_iff.mp isOpen_interior p.1 hxV
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun p' hp' => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp'
  obtain ⟨h1, h2⟩ := hp'
  have h1₂ := h1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h1₃ := h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h2₁ := h2.trans_le (min_le_left _ _)
  have hx'V : p'.1 ∈ V := interior_subset (hb (by rw [mem_ball]; exact h1₃))
  have hx'W : p'.1 ∈ W := hVW hx'V
  simp only [Gk]
  -- split the difference
  have hsplit : Φ (moll k p'.2) p'.1 - Φ (moll k p.2) p.1 =
      Φ (moll k p'.2 - moll k p.2) p'.1 + (Φ (moll k p.2) p'.1 - Φ (moll k p.2) p.1) := by
    rw [hP.sub (moll_memLp k _ q A) (moll_memLp k _ q A) hx'W]; ring
  rw [dist_eq_norm, hsplit]
  have hbd1 : ‖Φ (moll k p'.2 - moll k p.2) p'.1‖ ≤ B * (CA * ε') := by
    refine (hP.bd _ ((moll_memLp k _ q A).sub (moll_memLp k _ q A)) _ hx'V).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hP.B_nonneg
    have hle := eLpNorm_le_of_ae_bound (p := q) (μ := volume.restrict A) (C := ε')
      ((moll_continuous k _).sub (moll_continuous k _)).aestronglyMeasurable
      (Eventually.of_forall fun z => hu _ _ h2₁ z)
    rw [Measure.restrict_apply_univ] at hle
    have hfin : (volume A) ^ q.toReal⁻¹ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hA.measure_lt_top.ne
    calc (eLpNorm (moll k p'.2 - moll k p.2) q (volume.restrict A)).toReal
        ≤ ((volume A) ^ q.toReal⁻¹ * ENNReal.ofReal ε').toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) hle
      _ = CA * ε' := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε'.le]
  have hbd2 : ‖Φ (moll k p.2) p'.1 - Φ (moll k p.2) p.1‖ < ε / 2 := by
    rw [← dist_eq_norm]; exact hc' h1₂
  have hkey : B * (CA * ε') ≤ ε / 2 := by
    have : B * CA * ε' ≤ (B * CA + 1) * ε' :=
      mul_le_mul_of_nonneg_right (by linarith) hε'.le
    have e : (B * CA + 1) * ε' = ε / 2 := by
      simp only [ε']; field_simp [hBC.ne']
    linarith [mul_assoc B CA ε']
  calc ‖Φ (moll k p'.2 - moll k p.2) p'.1 + (Φ (moll k p.2) p'.1 - Φ (moll k p.2) p.1)‖
      ≤ ‖Φ (moll k p'.2 - moll k p.2) p'.1‖ + ‖Φ (moll k p.2) p'.1 - Φ (moll k p.2) p.1‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- Convergence of the mollified kernel to the Riesz representer. -/
theorem Gk_tendsto {a : E n → ℂ} (hA : IsCompact A) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : MemLp a p (volume.restrict A)) {x : E n}
    (hrep : ∀ k y, Φ (moll k y) x = ∫ z in A, a z * moll k y z) :
    ∀ᵐ y, Tendsto (fun k => Gk Φ k (x, y)) atTop (𝓝 (A.indicator a y)) := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA.measure_lt_top.ne
  have hint : Integrable (A.indicator a) volume :=
    (integrable_indicator_iff hA.isClosed.measurableSet).mpr (ha.integrable Fact.out)
  filter_upwards [ae_tendsto_integral_mul_moll hint.locallyIntegrable] with y hy
  refine hy.congr fun k => ?_
  simp only [Gk, hrep]
  rw [← integral_indicator hA.isClosed.measurableSet]
  congr 1
  funext z
  by_cases hz : z ∈ A <;> simp [hz]

end

/-- Measurability of a limit of the mollified kernels on an open set of continuity. -/
theorem aestronglyMeasurable_of_eq_limUnder {Φ : (E n → ℂ) → E n → ℂ} {O Q : Set (P n)}
    (hO : IsOpen O) (hc : ∀ k, ContinuousOn (Gk Φ k) O) (hQO : Q ⊆ O) (hQm : MeasurableSet Q)
    {H : P n → ℂ}
    (hH : ∀ p ∈ Q, H p = limUnder atTop (fun k => Gk Φ k p)) :
    AEStronglyMeasurable H (volume.restrict Q) := by
  classical
  have hm : ∀ k, StronglyMeasurable (O.piecewise (Gk Φ k) 0) := fun k =>
    ((hc k).measurable_piecewise continuousOn_const hO.measurableSet).stronglyMeasurable
  have hlim := StronglyMeasurable.limUnder (l := atTop) hm
  refine hlim.aestronglyMeasurable.congr ?_
  rw [EventuallyEq, ae_restrict_iff' hQm]
  refine Eventually.of_forall fun p hp => ?_
  rw [hH p hp]
  congr 1
  funext k
  simp [Set.piecewise, hQO hp]

end LocalCalderon.Thm21.GK0
