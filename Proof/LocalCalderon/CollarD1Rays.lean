module

public import Proof.LocalCalderon.CollarD1Tools
import Mathlib

/-! # D1 construction, group G3: rays from non-exterior centers that enter `W` stay in `W`

A function `G` with nonpositive `g`-Hessian is concave along `g`-geodesics; if `W = {G < 0}` then
a geodesic ray from a point outside `W` that enters `W` stays in `W`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology Metric
open scoped ContDiff Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

-- Adapted from Proof/LocalCalderon/CollarBridge.lean (anisotropic-calderon-linearizations)
theorem rays_apply_sum_axis' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E n →L[ℝ] F) (a : E n) : L a = ∑ i, a i • L (axis i) := by
  have : a = ∑ i, a i • (axis i : E n) := by
    ext j
    simp [axis, Pi.single_apply]
  conv_lhs => rw [this]
  simp [map_sum]

-- Adapted from Proof/LocalCalderon/CollarBridge.lean (anisotropic-calderon-linearizations)
theorem rays_apply_sum_axis (L : E n →L[ℝ] ℝ) (a : E n) : L a = ∑ i, a i * L (axis i) := by
  simpa using rays_apply_sum_axis' L a

theorem rays_chr_apply (g : MetricField n) (x u v : E n) (k : Fin n) :
    chr g x u v k = ∑ i, ∑ j, christoffel g x k i j * u i * v j := by
  simp [chr, axis, Pi.single_apply]

theorem rays_d2_eq {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    d2 f i j x = fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (axis j : E n) x)).fderiv
  unfold d2
  rw [h]
  simp

/-- The coordinate covariant Hessian as `D²G(w,w) - DG(Γ(w,w))`. -/
theorem covHess_eq_fderiv (g : MetricField n) {G : E n → ℝ} {x : E n} (hG : ContDiffAt ℝ 2 G x)
    (w : E n) :
    covHess g G x (fun i => w i) (fun i => w i) =
      fderiv ℝ (fderiv ℝ G) x w w - fderiv ℝ G x (chr g x w w) := by
  have h1 : fderiv ℝ (fderiv ℝ G) x w w = ∑ i, ∑ j, d2 G i j x * w i * w j := by
    rw [rays_apply_sum_axis' (fderiv ℝ (fderiv ℝ G) x) w]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rays_apply_sum_axis (fderiv ℝ (fderiv ℝ G) x (axis i)) w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rays_d2_eq hG]; ring
  have h2 : fderiv ℝ G x (chr g x w w) =
      ∑ i, ∑ j, (∑ k, christoffel g x k i j * d1 G k x) * w i * w j := by
    rw [rays_apply_sum_axis (fderiv ℝ G x) (chr g x w w)]
    simp only [rays_chr_apply]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [d1]; ring
  rw [h1, h2]
  unfold covHess
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A function with nonpositive `g`-Hessian is concave along `g`-geodesics. -/
theorem concaveOn_comp_geod {g : MetricField n} {Ω : Set (E n)} (hΩ : IsOpen Ω) {G : E n → ℝ}
    (hG : ContDiffOn ℝ 2 G Ω)
    (hH : ∀ x ∈ Ω, ∀ w : E n, covHess g G x (fun i => w i) (fun i => w i) ≤ 0)
    {c : ℝ → E n} (hc : IsGeod g c) (hcΩ : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Ω) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (G ∘ c) := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (G ∘ c) (fderiv ℝ G (c t) (deriv c t)) t ∧
      HasDerivAt (deriv (G ∘ c)) (fderiv ℝ (fderiv ℝ G) (c t) (deriv c t) (deriv c t) +
        fderiv ℝ G (c t) (deriv (deriv c) t)) t := by
    intro t ht
    obtain ⟨hct, hgeo⟩ := hc t ht
    have hGt : ContDiffAt ℝ 2 G (c t) := hG.contDiffAt (hΩ.mem_nhds (hcΩ t ht))
    have hev1 : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 c s := hct.eventually (by simp)
    have hev2 : ∀ᶠ s in 𝓝 t, c s ∈ Ω :=
      hct.continuousAt.preimage_mem_nhds (hΩ.mem_nhds (hcΩ t ht))
    have hD : ∀ s, ContDiffAt ℝ 2 c s → c s ∈ Ω →
        HasDerivAt (G ∘ c) (fderiv ℝ G (c s) (deriv c s)) s := by
      intro s hs hsΩ
      have hGs : DifferentiableAt ℝ G (c s) :=
        (hG.contDiffAt (hΩ.mem_nhds hsΩ)).differentiableAt (by norm_num)
      exact hGs.hasFDerivAt.comp_hasDerivAt s
        (hs.differentiableAt (by norm_num)).hasDerivAt
    refine ⟨hD t hct (hcΩ t ht), ?_⟩
    have heq : deriv (G ∘ c) =ᶠ[𝓝 t] fun s => fderiv ℝ G (c s) (deriv c s) := by
      filter_upwards [hev1, hev2] with s hs hsΩ
      exact (hD s hs hsΩ).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have hdG : DifferentiableAt ℝ (fderiv ℝ G) (c t) :=
      (hGt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hA : HasDerivAt (fun s => fderiv ℝ G (c s))
        (fderiv ℝ (fderiv ℝ G) (c t) (deriv c t)) t :=
      hdG.hasFDerivAt.comp_hasDerivAt t (hct.differentiableAt (by norm_num)).hasDerivAt
    have hdc : DifferentiableAt ℝ (deriv c) t := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ c) t := hct.fderiv_right (by norm_num)
      have h2 : ContDiffAt ℝ 1 (fun s => fderiv ℝ c s 1) t := h1.clm_apply contDiffAt_const
      have h3 : (fun s => fderiv ℝ c s 1) = deriv c := by
        funext s; rfl
      rw [h3] at h2
      exact h2.differentiableAt (by norm_num)
    exact hA.clm_apply hdc.hasDerivAt
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ G) (c t) (deriv c t) (deriv c t) +
      fderiv ℝ G (c t) (deriv (deriv c) t) ≤ 0 := by
    intro t ht
    obtain ⟨hct, hgeo⟩ := hc t ht
    have hGt : ContDiffAt ℝ 2 G (c t) := hG.contDiffAt (hΩ.mem_nhds (hcΩ t ht))
    have hcc : deriv (deriv c) t = -chr g (c t) (deriv c t) (deriv c t) :=
      eq_neg_of_add_eq_zero_left hgeo
    rw [hcc, map_neg, ← sub_eq_add_neg, ← covHess_eq_fderiv g hGt]
    exact hH _ (hcΩ t ht) _
  have hsub : interior (Icc (0 : ℝ) 1) ⊆ Icc 0 1 := interior_subset
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) ?_ ?_ ?_ ?_
  · intro t ht
    exact (key t ht).1.continuousAt.continuousWithinAt
  · intro t ht
    exact (key t (hsub ht)).1.differentiableAt.differentiableWithinAt
  · intro t ht
    exact (key t (hsub ht)).2.differentiableAt.differentiableWithinAt
  · intro t ht
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      Function.id_comp]
    rw [(key t (hsub ht)).2.deriv]
    exact hval t (hsub ht)

theorem gIn_smul_smul (g : MetricField n) (x : E n) (a : ℝ) (v : E n) :
    gIn g x (a • v) (a • v) = a ^ 2 * gIn g x v v := by
  unfold gIn
  have h : (fun i => (a • v) i) = a • (fun i => v i) := by
    funext i; simp
  rw [h, D1.gInner_smul_left, D1.gInner_smul_right]
  ring

/-- **G3, generic form.** Rays of a normal ball from a point outside `W = {G < 0}` that enter `W`
stay in `W`, if `G` has nonpositive `g`-Hessian on `Ω`. -/
theorem rays_of_hess_nonpos {g : MetricField n} {Ω W : Set (E n)} (hΩ : IsOpen Ω)
    {G : E n → ℝ} (hG : ContDiffOn ℝ 2 G Ω)
    (hH : ∀ x ∈ Ω, ∀ w : E n, covHess g G x (fun i => w i) (fun i => w i) ≤ 0)
    (hW : ∀ x ∈ Ω, x ∈ W ↔ G x < 0) {y : E n} {ex : E n → E n} {ρ : ℝ}
    (hN : NormalBall g Ω y ex ρ) (hyΩ : y ∈ Ω) (hy : y ∉ W) {v : E n} (hv : gIn g y v v = 1)
    {τ₁ τ₂ : ℝ} (h1 : 0 < τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ < ρ) (hin : ex (τ₁ • v) ∈ W) :
    ex (τ₂ • v) ∈ W := by
  obtain ⟨-, hex0, -, hgeo, -, -⟩ := hN
  have hτ₂ : 0 < τ₂ := h1.trans_le h12
  have huB : gIn g y (τ₂ • v) (τ₂ • v) < ρ ^ 2 := by
    rw [gIn_smul_smul, hv, mul_one]
    exact pow_lt_pow_left₀ h2 hτ₂.le (by norm_num)
  obtain ⟨hgeod, hmem⟩ := hgeo (τ₂ • v) huB
  have hconc := concaveOn_comp_geod hΩ hG hH hgeod hmem
  set h := G ∘ fun t : ℝ => ex (t • τ₂ • v) with hh
  have h0 : 0 ≤ h 0 := by
    simp only [hh, Function.comp_apply, zero_smul, hex0]
    by_contra hneg
    exact hy ((hW y hyΩ).mpr (lt_of_not_ge hneg))
  set s := τ₁ / τ₂ with hs
  have hs0 : 0 < s := div_pos h1 hτ₂
  have hs1 : s ≤ 1 := (div_le_one hτ₂).mpr h12
  have hsv : s • τ₂ • v = τ₁ • v := by
    rw [smul_smul, hs, div_mul_cancel₀ _ hτ₂.ne']
  have hsneg : h s < 0 := by
    have hmemS := hmem s ⟨hs0.le, hs1⟩
    simp only [hh, Function.comp_apply, hsv] at hmemS ⊢
    exact (hW _ hmemS).mp hin
  have hc := hconc.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (sub_nonneg.mpr hs1) hs0.le (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
  have h1neg : h 1 < 0 := by
    by_contra hpos
    replace hpos := not_lt.mp hpos
    have : 0 ≤ (1 - s) * h 0 + s * h 1 := by positivity
    linarith
  have hmem1 := hmem 1 (by simp)
  simp only [hh, Function.comp_apply, one_smul] at h1neg hmem1
  exact (hW _ hmem1).mpr h1neg

end LocalCalderon.Thm21.Geom.Construct
