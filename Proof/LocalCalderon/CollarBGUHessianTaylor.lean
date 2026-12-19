module

public import Proof.LocalCalderon.CollarBGUHessianGeometry
import Proof.LocalCalderon.CollarD1Elem
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Filter Metric
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- Two mean-value estimates on the segment give the quadratic remainder
when the value and first derivative vanish at the centre. -/
theorem norm_le_mul_sq_of_second_jet_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X → Y) (x y : X) (r M : ℝ)
    (hy : y ∈ ball x r) (hM : 0 ≤ M) (hF : ∀ z ∈ ball x r, ContDiffAt ℝ 2 F z)
    (h0 : F x = 0) (h1 : fderiv ℝ F x = 0)
    (h2 : ∀ z ∈ ball x r, ‖iteratedFDeriv ℝ 2 F z‖ ≤ M) :
    ‖F y‖ ≤ M * ‖y - x‖ ^ 2 := by
  let s := closedBall x ‖y - x‖
  have hxy : ‖y - x‖ < r := by simpa [dist_eq_norm] using hy
  have hs : s ⊆ ball x r := closedBall_subset_ball hxy
  have hx : x ∈ s := mem_closedBall_self (norm_nonneg _)
  have hy' : y ∈ s := by simp [s, dist_eq_norm]
  have hC : Convex ℝ s := convex_closedBall _ _
  have hb z (hz : z ∈ s) : ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M := by
    have hh := h2 z (hs hz)
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hh
    exact hh
  have hfd z (hz : z ∈ s) : DifferentiableAt ℝ (fderiv ℝ F) z :=
    ((hF z (hs hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hB z (hz : z ∈ s) : ‖fderiv ℝ F z‖ ≤ M * ‖y - x‖ := by
    have hh := hC.norm_image_sub_le_of_norm_fderiv_le hfd hb hx hz
    rw [h1, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm, s] using hz) hM)
  have hh := hC.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hF z (hs hz)).differentiableAt (by norm_num)) hB hx hy'
  rw [h0, sub_zero] at hh
  exact hh.trans_eq (by ring)

theorem chart_distance_lower (k : MetricField n) {a : ℝ} (ha : 0 < a)
    (hs : ∀ i j, ContinuousOn (fun y => k y i j) (ball 0 1))
    (he : ∀ y ∈ ball (0 : E n) 1, ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn k y v v)
    (x y : E n) (hfin : cedist k (ball 0 1) x y ≠ ⊤) :
    Real.sqrt a * ‖y - x‖ ≤ cdist k (ball 0 1) x y := by
  refine le_of_forall_gt fun r hr => ?_
  have hlt : cedist k (ball 0 1) x y < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg |>.2 hr
  have hh := Construct.cedist_lt_dist ha hs he hlt
  rw [dist_eq_norm, norm_sub_rev, lt_div_iff₀ (Real.sqrt_pos.mpr ha)] at hh
  simpa [mul_comm] using hh

/-- The covariant Hessian is local in the function and metric. -/
theorem covHess_congr_germs {k g : MetricField n} {f h : E n → ℝ} {x : E n}
    (hk : k =ᶠ[𝓝 x] g) (hf : f =ᶠ[𝓝 x] h) (u v : Fin n → ℝ) :
    covHess k f x u v = covHess g h x u v := by
  have h₁ (i : Fin n) : d1 f i x = d1 h i x :=
    DFunLike.congr_fun hf.fderiv_eq (axis i)
  have h₂ (i j : Fin n) : d2 f i j x = d2 h i j x := by
    have hL : (fun z => fderiv ℝ f z (axis j)) =ᶠ[𝓝 x] fun z => fderiv ℝ h z (axis j) :=
      hf.fderiv.mono fun z hz => DFunLike.congr_fun hz (axis j)
    exact DFunLike.congr_fun hL.fderiv_eq (axis i)
  simp only [covHess, h₁, h₂, christoffel_eq_of_eventuallyEq hk]

theorem covHess_const_smul (k : MetricField n) (f : E n → ℝ) (a : ℝ) (x : E n)
    (hf : ContDiffAt ℝ 2 f x) (u v : Fin n → ℝ) :
    covHess k (fun z => a • f z) x u v = a * covHess k f x u v := by
  have hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
    (hf.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h₁ j : (fun z => d1 (fun q => a • f q) j z) =ᶠ[𝓝 x] fun z => a • d1 f j z := by
    filter_upwards [hd] with z hz
    exact DFunLike.congr_fun (hz.hasFDerivAt.const_smul a).fderiv (axis j)
  have h₂ i j : d2 (fun q => a • f q) i j x = a • d2 f i j x := by
    change fderiv ℝ (fun z => d1 (fun q => a • f q) j z) x (axis i) = _
    rw [(h₁ j).fderiv_eq]
    have hdiff : DifferentiableAt ℝ (fun z => d1 f j z) x :=
      ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
    exact DFunLike.congr_fun (hdiff.hasFDerivAt.const_smul a).fderiv (axis i)
  have h₂mul i j : d2 (fun q => a * f q) i j x = a * d2 f i j x := h₂ i j
  have h₁mul j : d1 (fun q => a * f q) j x = a * d1 f j x := (h₁ j).self_of_nhds
  simp only [covHess, smul_eq_mul, h₂mul, h₁mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (∑ l, christoffel k x l i j * (a * d1 f l x)) =
      a * ∑ l, christoffel k x l i j * d1 f l x by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring]
  ring

end LocalCalderon.Thm21.Geom.BG
