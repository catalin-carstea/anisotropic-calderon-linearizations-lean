module
public import Proof.LocalCalderon.ENodeDefs
import Mathlib


/-! # E5: Taylor remainder bounds on segments for jet interpolants -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 Set Filter
open scoped ContDiff Topology
variable {n : ℕ}

theorem seg_norm_le {y w z : E n} (hz : z ∈ segment ℝ y w) : ‖z - y‖ ≤ ‖w - y‖ := by
  rw [segment_eq_image'] at hz
  obtain ⟨τ, hτ, rfl⟩ := hz
  have : y + τ • (w - y) - y = τ • (w - y) := by abel
  rw [this, norm_smul, Real.norm_of_nonneg hτ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hτ.2

theorem segment_sub_of {Ω : Set (E n)} {y w : E n}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (w - y) ∈ Ω) : segment ℝ y w ⊆ Ω := by
  intro z hz
  rw [segment_eq_image'] at hz
  obtain ⟨τ, hτ, rfl⟩ := hz
  exact h τ hτ

/-- Sums of jet-family members: `C^N` bounds multiply by the `ℓ¹` norm of the coefficients. -/
theorem iter_sum_bound {Ω : Set (E n)} (hΩ : IsOpen Ω) {q : ℕ} {Vf : Fin q → E n → ℂ} {N : ℕ}
    {Cf : ℝ} (hV : ∀ k, ContDiffOn ℝ N (Vf k) Ω)
    (hb : ∀ k, ∀ x ∈ Ω, ∀ j ≤ N, ‖iteratedFDeriv ℝ j (Vf k) x‖ ≤ Cf) (coef : Fin q → ℂ)
    {x : E n} (hx : x ∈ Ω) {j : ℕ} (hj : j ≤ N) :
    iteratedFDeriv ℝ j (fun z => ∑ k, coef k * Vf k z) x =
        ∑ k, coef k • iteratedFDeriv ℝ j (Vf k) x ∧
      ‖iteratedFDeriv ℝ j (fun z => ∑ k, coef k * Vf k z) x‖ ≤ (∑ k, ‖coef k‖) * Cf := by
  have hcd : ∀ k, ContDiffAt ℝ j (Vf k) x := fun k =>
    ((hV k).contDiffAt (hΩ.mem_nhds hx)).of_le (by exact_mod_cast hj)
  have h1 : iteratedFDeriv ℝ j (fun z => ∑ k, coef k * Vf k z) x =
      ∑ k, coef k • iteratedFDeriv ℝ j (Vf k) x := by
    have hf : ∀ k ∈ (Finset.univ : Finset (Fin q)),
        ContDiffAt ℝ j (fun z => coef k * Vf k z) x := fun k _ =>
      contDiffAt_const.mul (hcd k)
    have := iteratedFDeriv_fun_sum_apply (𝕜 := ℝ) (u := Finset.univ) (n := j) (x := x)
      (f := fun k z => coef k * Vf k z) hf
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : (fun z => coef k * Vf k z) = fun z => coef k • Vf k z := rfl
    rw [e]
    exact iteratedFDeriv_const_smul_apply' (hcd k)
  refine ⟨h1, ?_⟩
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb k x hx j hj) (norm_nonneg _)

/-- Second order Taylor remainder: `g y = 0`, `dg y = 0`, `‖D²g‖ ≤ M` along the segment. -/
theorem taylor_two {Ω : Set (E n)} (hΩ : IsOpen Ω) {g : E n → ℂ} (hg : ContDiffOn ℝ 2 g Ω)
    {y w : E n} (hseg : segment ℝ y w ⊆ Ω) (hg0 : g y = 0) (hdg0 : fderiv ℝ g y = 0) {M : ℝ}
    (hM : ∀ z ∈ segment ℝ y w, ‖iteratedFDeriv ℝ 2 g z‖ ≤ M) :
    ‖fderiv ℝ g w‖ ≤ M * ‖w - y‖ ∧ ‖g w‖ ≤ M * ‖w - y‖ ^ 2 := by
  have hcd : ∀ z ∈ segment ℝ y w, ContDiffAt ℝ 2 g z := fun z hz =>
    hg.contDiffAt (hΩ.mem_nhds (hseg hz))
  have hdd : ∀ z ∈ segment ℝ y w, DifferentiableAt ℝ (fderiv ℝ g) z := fun z hz =>
    ((hcd z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hderiv : ∀ z ∈ segment ℝ y w, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M := by
    intro z hz
    have := hM z hz
    rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1), norm_iteratedFDeriv_one] at this
    exact this
  have hA : ∀ z ∈ segment ℝ y w, ‖fderiv ℝ g z‖ ≤ M * ‖z - y‖ := by
    intro z hz
    have hsub : segment ℝ y z ⊆ segment ℝ y w := (convex_segment y w).segment_subset
      (left_mem_segment ℝ y w) hz
    have := (convex_segment y z).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => hdd u (hsub hu)) (fun u hu => hderiv u (hsub hu))
      (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
    rw [hdg0, sub_zero] at this
    simpa [mul_comm, norm_sub_rev] using this
  refine ⟨by simpa using hA w (right_mem_segment ℝ y w), ?_⟩
  have hgd : ∀ z ∈ segment ℝ y w, DifferentiableAt ℝ g z := fun z hz =>
    (hcd z hz).differentiableAt (by norm_num)
  have := (convex_segment y w).norm_image_sub_le_of_norm_fderiv_le hgd
    (fun z hz => (hA z hz).trans (mul_le_mul_of_nonneg_left (seg_norm_le hz) ?_))
    (left_mem_segment ℝ y w) (right_mem_segment ℝ y w)
  · rw [hg0, sub_zero] at this
    nlinarith [this]
  · exact (norm_nonneg _).trans (hM y (left_mem_segment ℝ y w)) |>.trans' le_rfl

/-- Interpolation error `φ - Σ coef_k V_k` of a jet family. -/
def jetErr {q : ℕ} (Vf : Fin q → E n → ℂ) (coef : Fin q → ℂ) (φ : E n → ℂ) : E n → ℂ :=
  fun x => φ x - ∑ k, coef k * Vf k x

/-- Order one (`l = 1`): the error vanishes to second order. -/
theorem jetErr_one (C : Collar n) {Cf : ℝ} {q : ℕ} {Vf : Fin q → E n → ℂ}
    (hJ : C.JetFamily 1 Cf Vf) {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) {coef : Fin q → ℂ}
    {y w : E n} (hseg : segment ℝ y w ⊆ (C.Ω : Set (E n))) (hy : y ∈ (C.Ω : Set (E n)))
    (hv : ∑ k, coef k * Vf k y = φ y)
    (hd : fderiv ℝ (fun x => ∑ k, coef k * Vf k x) y = fderiv ℝ φ y) {Bφ : ℝ}
    (hB : ∀ z ∈ segment ℝ y w, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ Bφ) :
    ‖fderiv ℝ (jetErr Vf coef φ) w‖ ≤ (Bφ + (∑ k, ‖coef k‖) * Cf) * ‖w - y‖ ∧
      ‖jetErr Vf coef φ w‖ ≤ (Bφ + (∑ k, ‖coef k‖) * Cf) * ‖w - y‖ ^ 2 := by
  have hΩ := C.Ω.isOpen
  have hV : ∀ k, ContDiffOn ℝ ((1 + 1 : ℕ)) (Vf k) C.Ω := fun k => (hJ.1 k).1
  have hb : ∀ k, ∀ x ∈ (C.Ω : Set (E n)), ∀ j ≤ 1 + 1, ‖iteratedFDeriv ℝ j (Vf k) x‖ ≤ Cf :=
    fun k => (hJ.1 k).2
  have hsumcd : ∀ x ∈ (C.Ω : Set (E n)), ContDiffAt ℝ 2 (fun z => ∑ k, coef k * Vf k z) x := by
    intro x hx
    refine ContDiffAt.sum fun k _ => contDiffAt_const.mul ?_
    exact ((hV k).contDiffAt (hΩ.mem_nhds hx)).of_le (by norm_num)
  have hφc : ∀ j : ℕ, ContDiff ℝ j φ := fun j => hφ.of_le (by exact_mod_cast le_top)
  have hgcd : ContDiffOn ℝ 2 (jetErr Vf coef φ) C.Ω := by
    intro x hx
    exact ((by simpa using (hφc 2).contDiffAt : ContDiffAt ℝ 2 φ x).sub (hsumcd x hx)).contDiffWithinAt
  have hg0 : jetErr Vf coef φ y = 0 := by simp [jetErr, hv]
  have hdg0 : fderiv ℝ (jetErr Vf coef φ) y = 0 := by
    have h1 : DifferentiableAt ℝ φ y := (hφ.differentiable (by simp)) y
    have h2 : DifferentiableAt ℝ (fun z => ∑ k, coef k * Vf k z) y :=
      (hsumcd y hy).differentiableAt (by norm_num)
    have : jetErr Vf coef φ = fun z => φ z - ∑ k, coef k * Vf k z := rfl
    rw [this, fderiv_fun_sub h1 h2, hd, sub_self]
  refine taylor_two hΩ hgcd hseg hg0 hdg0 ?_
  intro z hz
  have hzΩ := hseg hz
  have hφ2 : ContDiffAt ℝ 2 φ z := by simpa using (hφc 2).contDiffAt
  have : iteratedFDeriv ℝ 2 (jetErr Vf coef φ) z =
      iteratedFDeriv ℝ 2 φ z - iteratedFDeriv ℝ 2 (fun z => ∑ k, coef k * Vf k z) z :=
    iteratedFDeriv_sub_apply hφ2 (hsumcd z hzΩ)
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  have := (iter_sum_bound hΩ hV hb coef hzΩ (j := 2) (by norm_num)).2
  linarith [hB z hz]

/-- Order zero (`l = 0`): the error vanishes at `y` and has bounded differential. -/
theorem jetErr_zero (C : Collar n) {Cf : ℝ} {q : ℕ} {Vf : Fin q → E n → ℂ}
    (hJ : C.JetFamily 0 Cf Vf) {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) {coef : Fin q → ℂ}
    {y w : E n} (hseg : segment ℝ y w ⊆ (C.Ω : Set (E n)))
    (hv : ∑ k, coef k * Vf k y = φ y) {Bφ : ℝ}
    (hB : ∀ z ∈ segment ℝ y w, ‖fderiv ℝ φ z‖ ≤ Bφ) :
    ‖fderiv ℝ (jetErr Vf coef φ) w‖ ≤ Bφ + (∑ k, ‖coef k‖) * Cf ∧
      ‖jetErr Vf coef φ w‖ ≤ (Bφ + (∑ k, ‖coef k‖) * Cf) * ‖w - y‖ := by
  have hΩ := C.Ω.isOpen
  have hV : ∀ k, ContDiffOn ℝ ((0 + 1 : ℕ)) (Vf k) C.Ω := fun k => (hJ.1 k).1
  have hb : ∀ k, ∀ x ∈ (C.Ω : Set (E n)), ∀ j ≤ 0 + 1, ‖iteratedFDeriv ℝ j (Vf k) x‖ ≤ Cf :=
    fun k => (hJ.1 k).2
  have hsumcd : ∀ x ∈ (C.Ω : Set (E n)), ContDiffAt ℝ 1 (fun z => ∑ k, coef k * Vf k z) x := by
    intro x hx
    refine ContDiffAt.sum fun k _ => contDiffAt_const.mul ?_
    exact ((hV k).contDiffAt (hΩ.mem_nhds hx))
  have hdiffs : ∀ z ∈ segment ℝ y w, DifferentiableAt ℝ (jetErr Vf coef φ) z := by
    intro z hz
    exact ((hφ.differentiable (by simp)) z).sub
      ((hsumcd z (hseg hz)).differentiableAt (by norm_num))
  have hbd : ∀ z ∈ segment ℝ y w, ‖fderiv ℝ (jetErr Vf coef φ) z‖ ≤
      Bφ + (∑ k, ‖coef k‖) * Cf := by
    intro z hz
    have hzΩ := hseg hz
    have h1 : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)) z
    have h2 := (hsumcd z hzΩ).differentiableAt (by norm_num)
    have : jetErr Vf coef φ = fun z => φ z - ∑ k, coef k * Vf k z := rfl
    rw [this, fderiv_fun_sub h1 h2]
    refine (norm_sub_le _ _).trans ?_
    have h3 := (iter_sum_bound hΩ hV hb coef hzΩ (j := 1) (by norm_num)).2
    rw [norm_iteratedFDeriv_one] at h3
    linarith [hB z hz]
  refine ⟨hbd w (right_mem_segment ℝ y w), ?_⟩
  have := (convex_segment y w).norm_image_sub_le_of_norm_fderiv_le hdiffs hbd
    (left_mem_segment ℝ y w) (right_mem_segment ℝ y w)
  have hg0 : jetErr Vf coef φ y = 0 := by simp [jetErr, hv]
  rw [hg0, sub_zero] at this
  simpa [norm_sub_rev] using this

end LocalCalderon.Thm21.Geom.E5
