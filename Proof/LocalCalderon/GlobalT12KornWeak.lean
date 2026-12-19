module

public import Proof.LocalCalderon.GlobalT12KornApprox
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! # T12: Korn's estimate for weak tangential derivatives -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private theorem norm_toLp_sq_real {w : E n → ℝ} (hw : MemLp w 2 volume) :
    ‖hw.toLp w‖ ^ 2 = ∫ x, (w x)^2 := by
  rw [hw.norm_toLp_sq]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem smooth_partial_memLp {w : E n → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (i : Fin n) : MemLp (partialD i w) 2 volume :=
  ((hw.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hwc.fderiv_apply (𝕜 := ℝ) (axis i))

private theorem smooth_korn_component (s : Finset (Fin n)) {u : Fin n → E n → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i))
    {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) :
    (∫ x, (partialD i (u j) x)^2) ≤
      ∑ a ∈ s, ∑ b ∈ s, ∫ x, (partialD a (u b) x + partialD b (u a) x)^2 := by
  have hn (a b : Fin n) : 0 ≤ ∫ x, (partialD a (u b) x)^2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hD : 0 ≤ ∫ x, (∑ a ∈ s, partialD a (u a) x)^2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hle : (∫ x, (partialD i (u j) x)^2) ≤
      ∑ a ∈ s, ∑ b ∈ s, ∫ x, (partialD a (u b) x)^2 :=
    (Finset.single_le_sum (fun b _ => hn i b) hj).trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hn a b) hi)
  rw [smooth_korn_identity s u hu hc]
  linarith [hn i j]

private theorem tendsto_integral_mul {w : E n → ℝ} (hw : MemLp w 2 volume)
    {F : ℕ → Lp ℝ 2 (volume : Measure (E n))} {g : Lp ℝ 2 (volume : Measure (E n))}
    (h : Tendsto F atTop (𝓝 g)) :
    Tendsto (fun k => ∫ x, w x * F k x) atTop (𝓝 (∫ x, w x * g x)) := by
  have he (v : Lp ℝ 2 (volume : Measure (E n))) :
      ⟪v, hw.toLp w⟫_ℝ = ∫ x, w x * v x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp] with x hx
    simp [hx]
  simpa only [id_eq, Function.comp_def, he] using
    (((continuous_id.inner continuous_const : Continuous
      (fun v : Lp ℝ 2 (volume : Measure (E n)) => ⟪v, hw.toLp w⟫_ℝ)).tendsto g).comp h)

/-- If the distributional tangential symmetric gradient is square integrable, each of the
selected first derivatives exists weakly and is square integrable. -/
theorem exists_weak_tangentialDerivative (s : Finset (Fin n))
    {u : E n → E n} (hu : MemLp u 2 volume)
    {e : Fin n → Fin n → E n → ℝ} (he : ∀ i ∈ s, ∀ j ∈ s, MemLp (e i j) 2 volume)
    (hSym : ∀ i ∈ s, ∀ j ∈ s, SymmetricDerivative u i j (e i j))
    {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) :
    ∃ g : E n → ℝ, MemLp g 2 volume ∧
      TauCeti.HasWeakLineDerivOn volume (⊤ : Opens (E n)) (fun x => u x j) g (axis i) := by
  obtain ⟨f, hf, hf₀, hSymLim⟩ := exists_smooth_symmetricDerivative_approx s hu he hSym
  let c (k : ℕ) (b : Fin n) : E n → ℝ := fun x => f k x b
  have hcs (k : ℕ) (b : Fin n) : ContDiff ℝ ∞ (c k b) :=
    (EuclideanSpace.proj b : E n →L[ℝ] ℝ).contDiff.comp (hf k).1
  have hcc (k : ℕ) (b : Fin n) : HasCompactSupport (c k b) :=
    (hf k).2.comp_left ((EuclideanSpace.proj b : E n →L[ℝ] ℝ).map_zero)
  let d (k : ℕ) (a b : Fin n) := partialD a (c k b)
  have hd (k : ℕ) (a b : Fin n) : MemLp (d k a b) 2 volume :=
    smooth_partial_memLp (hcs k b) (hcc k b) a
  let S (k : ℕ) (a b : Fin n) := d k a b + d k b a
  have hS (k : ℕ) (a b : Fin n) : MemLp (S k a b) 2 volume := (hd k a b).add (hd k b a)
  let D (a b : Fin n) (k : ℕ) : Lp ℝ 2 (volume : Measure (E n)) := (hd k a b).toLp _
  let A (a b : Fin n) (k : ℕ) : Lp ℝ 2 (volume : Measure (E n)) := (hS k a b).toLp _
  have hAlim (a : Fin n) (ha : a ∈ s) (b : Fin n) (hb : b ∈ s) :
      Tendsto (A a b) atTop (𝓝 ((he a ha b hb).toLp (e a b))) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun k => hS k a b) _ (he a ha b hb)).2
      (hSymLim a ha b hb)
  have hpd (k l : ℕ) (a b : Fin n) : partialD a (c k b - c l b) = d k a b - d l a b := by
    funext x
    simp only [partialD, fderiv_sub ((hcs k b).differentiable (by simp) x)
      ((hcs l b).differentiable (by simp) x), Pi.sub_apply, d]
    rfl
  have hineq (k l : ℕ) :
      dist (D i j k) (D i j l) ≤
        Real.sqrt (∑ a ∈ s, ∑ b ∈ s, dist (A a b k) (A a b l) ^ 2) := by
    have h := smooth_korn_component s (u := fun b => c k b - c l b)
      (fun b => (hcs k b).sub (hcs l b)) (fun b => (hcc k b).sub (hcc l b)) hi hj
    simp only [hpd] at h
    have hcalc (a b : Fin n) :
        dist (A a b k) (A a b l) ^ 2 =
          ∫ x, ((d k a b - d l a b) x + (d k b a - d l b a) x)^2 := by
      simp only [dist_eq_norm, A]
      rw [← MemLp.toLp_sub, norm_toLp_sq_real]
      simp only [S, Pi.sub_apply, Pi.add_apply]
      exact integral_congr_ae (.of_forall fun _ => by ring)
    rw [← Real.sqrt_sq (dist_nonneg (x := D i j k) (y := D i j l))]
    refine Real.sqrt_le_sqrt ?_
    rw [dist_eq_norm (D i j k) (D i j l)]
    simp only [D]
    rw [← MemLp.toLp_sub, norm_toLp_sq_real]
    simpa only [hcalc] using h
  have hsum : Tendsto (fun kl : ℕ × ℕ =>
      ∑ a ∈ s, ∑ b ∈ s, dist (A a b kl.1) (A a b kl.2) ^ 2) atTop (𝓝 0) := by
    have hrow (a : Fin n) (ha : a ∈ s) :
        Tendsto (fun kl : ℕ × ℕ => ∑ b ∈ s, dist (A a b kl.1) (A a b kl.2) ^ 2)
          atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (a := fun _ : Fin n => (0 : ℝ)) s (fun b hb => by
        have h := cauchySeq_iff_tendsto_dist_atTop_0.1 (hAlim a ha b hb).cauchySeq
        simpa using h.pow 2)
    simpa using tendsto_finsetSum s hrow
  have hC : CauchySeq (D i j) := cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun kl => hineq kl.1 kl.2)
      (by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsum))
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  let uj : E n → ℝ := fun x => u x j
  let proj : E n →L[ℝ] ℝ := EuclideanSpace.proj j
  have huj : MemLp uj 2 volume := proj.comp_memLp' hu
  have hF (k : ℕ) : MemLp (f k) 2 volume :=
    (hf k).1.continuous.memLp_of_hasCompactSupport (hf k).2
  have hFlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hF u hu).2 hf₀
  have hpcont : Continuous (proj.compLp : Lp (E n) 2 (volume : Measure (E n)) →
      Lp ℝ 2 (volume : Measure (E n))) :=
    proj.lipschitzWith.continuous_compLp proj.map_zero
  refine ⟨g, Lp.memLp g, (TauCeti.hasWeakLineDerivOn_iff
    (by simpa [locallyIntegrableOn_univ] using huj.locallyIntegrable one_le_two)
    (by simpa [locallyIntegrableOn_univ] using (Lp.memLp g).locallyIntegrable one_le_two)).2 ?_⟩
  intro φ hφ hφc _
  have hφm : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hφd := smooth_partial_memLp hφ hφc i
  have hleft := tendsto_integral_mul hφd ((hpcont.tendsto _).comp hFlim)
  have hright := tendsto_integral_mul hφm hg
  have hleftLim :
      (∫ x, partialD i φ x * (proj.compLp (hu.toLp u)) x) = ∫ x, partialD i φ x * uj x := by
    refine integral_congr_ae ?_
    filter_upwards [proj.coeFn_compLp (hu.toLp u), hu.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    rfl
  rw [hleftLim] at hleft
  have hleft' : Tendsto (fun k => ∫ x, partialD i φ x * c k j x) atTop
      (𝓝 (∫ x, partialD i φ x * uj x)) := by
    refine hleft.congr fun k => integral_congr_ae ?_
    filter_upwards [proj.coeFn_compLp ((hF k).toLp (f k)), (hF k).coeFn_toLp] with x h1 h2
    simp only [Function.comp_apply]
    rw [h1, h2]
    rfl
  have hright' : Tendsto (fun k => ∫ x, φ x * d k i j x) atTop
      (𝓝 (∫ x, φ x * g x)) :=
    hright.congr fun k => integral_congr_ae ((hd k i j).coeFn_toLp.mono fun x hx => by
      rw [show D i j k x = d k i j x from hx])
  have hparts (k : ℕ) :
      (∫ x, partialD i φ x * c k j x) = -(∫ x, φ x * d k i j x) := by
    have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := axis i) ((hd k i j).integrable_mul hφm)
      ((proj.comp_memLp' (hF k)).integrable_mul hφd)
      ((proj.comp_memLp' (hF k)).integrable_mul hφm)
      (fun x _ => (hcs k j).differentiable (by simp) x)
      (fun x _ => hφ.differentiable (by simp) x)
    simpa only [partialD, d, mul_comm] using h1
  have hpass := tendsto_nhds_unique (hleft'.congr hparts) hright'.neg
  simp only [smul_eq_mul]
  simp_rw [(hφ.differentiable (by simp) _).lineDeriv_eq_fderiv]
  exact hpass

end LocalCalderon.Global.T12
