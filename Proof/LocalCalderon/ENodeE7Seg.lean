module

public import Proof.LocalCalderon.ENodeE7Contact
import Proof.LocalCalderon.Thm21LeavesRadius
import Mathlib

/-! # E7: decay along the descending segment

From a point `y ∈ ½Y`, the segment in the direction `-∇ψ(y)` stays in `Y₀` for a length depending
only on `K`, and `t` decreases along it at a rate `≥ c₁/2`.  An admissible bound `J ≤ r_s^p`
then forces every quantity controlled together with its derivative by `J` to be
`≲ (s + w_s(t(y))) r_s(y)^p` at `y`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology Metric
open scoped ContDiff

variable {n : ℕ}

/-! ## A one-dimensional decay bound -/

theorem decay_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g g' : ℝ → G}
    {L A lam : ℝ} (hL : 0 ≤ L) (hlam : 0 < lam) (hA : 0 ≤ A)
    (hg : ∀ σ ∈ Icc 0 L, HasDerivAt g (g' σ) σ) (h0 : ‖g 0‖ ≤ A * Real.exp (-lam * L))
    (h1 : ∀ σ ∈ Icc 0 L, ‖g' σ‖ ≤ A * Real.exp (-lam * (L - σ))) :
    ‖g L‖ ≤ A * (Real.exp (-lam * L) + 1 / lam) := by
  set B : ℝ → ℝ := fun σ => A * Real.exp (-lam * L) +
    A / lam * (Real.exp (-lam * (L - σ)) - Real.exp (-lam * L)) with hBdef
  have hB' : ∀ σ, HasDerivAt B (A * Real.exp (-lam * (L - σ))) σ := by
    intro σ
    have h : HasDerivAt (fun σ : ℝ => -lam * (L - σ)) lam σ := by
      simpa using ((hasDerivAt_id σ).const_sub L).const_mul (-lam)
    have := ((h.exp.sub_const (Real.exp (-lam * L))).const_mul (A / lam)).const_add
      (A * Real.exp (-lam * L))
    convert this using 1
    field_simp
  have hc : ContinuousOn g (Icc 0 L) := fun σ hσ => (hg σ hσ).continuousAt.continuousWithinAt
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary hc
    (fun σ hσ => (hg σ (Ico_subset_Icc_self hσ)).hasDerivWithinAt) (B := B)
    (by simp only [hBdef, sub_zero, sub_self, mul_zero, add_zero]; exact h0) hB'
    (fun σ hσ => h1 σ (Ico_subset_Icc_self hσ)) (right_mem_Icc.2 hL)
  refine key.trans (le_of_eq_of_le rfl ?_)
  simp only [hBdef, sub_self, mul_zero, Real.exp_zero]
  have he : 0 ≤ Real.exp (-lam * L) := (Real.exp_pos _).le
  have : A / lam * (1 - Real.exp (-lam * L)) ≤ A / lam := by
    have : 0 ≤ A / lam := div_nonneg hA hlam.le
    nlinarith
  rw [mul_add, mul_one_div]; linarith

/-! ## Concavity of `log w_s` -/

theorem logSlope_anti {s : ℝ} (hs : 0 < s) : StrictAnti (RadiusAux.logSlope s) :=
  strictAnti_of_hasDerivAt_neg (fun t => RadiusAux.hasDerivAt_logSlope s t hs)
    (fun t => RadiusAux.logSlopeDerivative_neg s t hs)

theorem log_wS_le {s : ℝ} (hs : 0 < s) {u t : ℝ} (hut : u ≤ t) :
    Real.log (wS s u) ≤ Real.log (wS s t) - RadiusAux.logSlope s t * (t - u) := by
  have hd : ∀ x, HasDerivAt (fun x => Real.log (wS s x) - RadiusAux.logSlope s t * x)
      (RadiusAux.logSlope s x - RadiusAux.logSlope s t) x := fun x => by
    have h := (RadiusAux.hasDerivAt_log_wS s x hs).fun_sub
      ((hasDerivAt_id x).const_mul (RadiusAux.logSlope s t))
    simpa using h
  have hmono : MonotoneOn (fun x => Real.log (wS s x) - RadiusAux.logSlope s t * x) (Iic t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic t)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hd x).deriv]
    rw [interior_Iic] at hx
    exact sub_nonneg.2 ((logSlope_anti hs).antitone hx.le)
  have := hmono hut (le_refl t : t ∈ Iic t) hut
  simp only at this
  linarith

/-- `w_s(u)^{mp} ≤ w_s(t)^{mp} e^{-mp L (t - u)}` for `u ≤ t`, `L = ∂_t log w_s(t)`. -/
theorem wS_rpow_decay {s : ℝ} (hs : 0 < s) (m : ℕ) {p : ℝ} (hp : 0 ≤ p) {u t : ℝ}
    (hut : u ≤ t) :
    (wS s u ^ m) ^ p ≤ (wS s t ^ m) ^ p * Real.exp (-(m * p * RadiusAux.logSlope s t) * (t - u)) := by
  have hu := RadiusAux.wS_pos s u hs
  have ht := RadiusAux.wS_pos s t hs
  rw [Real.rpow_def_of_pos (pow_pos hu m), Real.rpow_def_of_pos (pow_pos ht m), ← Real.exp_add,
    Real.exp_le_exp, Real.log_pow, Real.log_pow]
  have := log_wS_le hs hut
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have : (m : ℝ) * Real.log (wS s u) ≤ m * (Real.log (wS s t) - RadiusAux.logSlope s t * (t - u)) :=
    mul_le_mul_of_nonneg_left this hm
  nlinarith [mul_le_mul_of_nonneg_right this hp]

/-! ## The gradient of `ψ` is bounded below -/

/-- `c₁ = 1 / max(1, K₀ e^{2K₀²})`. -/
def c1 (K : ℕ → ℝ) : ℝ := 1 / max 1 (K 0 * Real.exp (2 * K 0 ^ 2))

theorem c1_pos (K : ℕ → ℝ) : 0 < c1 K :=
  one_div_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))

theorem grad_lower (C : Collar n) {K : ℕ → ℝ} (hB : C.Bounded K) {y : E n} (hy : y ∈ C.Ωc) :
    c1 K ≤ ‖fderiv ℝ C.ψ y‖ := by
  have hyΩ : y ∈ C.Ω := C.Ωc_sub hy
  have hyK : ‖y‖ < K 0 := by simpa using hB.2.2.2.2.2.1 hyΩ
  set c := Real.exp (-2 * (C.ε * y C.vert)) with hc
  set M : Matrix (Fin n) (Fin n) ℝ := c • C.gm 0 y with hM
  have hA := C.gm_posDef 0 y hyΩ
  have hdet : IsUnit M.det := by
    rw [hM, Matrix.det_smul]
    exact (mul_pos (pow_pos (Real.exp_pos _) _) hA.det_pos).ne'.isUnit
  set dψ : Fin n → ℝ := fun l => d1 C.ψ l y with hdψ
  set u : Fin n → ℝ := Matrix.mulVec M⁻¹ dψ with hu
  have heik := C.eikonal y hy
  have hgv : gradVec (fun z => Real.exp (-2 * (C.ε * z C.vert)) • C.gm 0 z) C.ψ y = u := by
    funext k; rfl
  rw [hgv] at heik
  have hMu : Matrix.mulVec M u = dψ := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hG1 : gInner (fun z => Real.exp (-2 * (C.ε * z C.vert)) • C.gm 0 z) y u u =
      ∑ i, u i * dψ i := by
    rw [← hMu]
    unfold gInner
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hM]; ring
  have hG2 : gInner (fun z => Real.exp (-2 * (C.ε * z C.vert)) • C.gm 0 z) y u u =
      c * gInner (C.gm 0) y u u := by
    unfold gInner
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  set w : E n := ∑ i, u i • axis i with hwdef
  have hw : ∀ i, w i = u i := by
    intro i
    simp [hwdef, axis, Pi.single_apply]
  have hfw : fderiv ℝ C.ψ y w = ∑ i, u i * dψ i := by
    simp only [hwdef, map_sum, map_smul, smul_eq_mul, hdψ, d1]
  have hell := hB.2.1 0 y hyΩ w
  have hgw : gIn (C.gm 0) y w w = gInner (C.gm 0) y u u := by
    unfold gIn; congr 1 <;> funext i <;> exact hw i
  rw [hgw] at hell
  have hcpos : 0 < c := Real.exp_pos _
  have hεK : C.ε ≤ K 0 := hB.2.2.2.2.2.2.1
  have hK0 : 0 < K 0 := lt_of_le_of_lt (norm_nonneg y) hyK
  have hyv : |y C.vert| ≤ ‖y‖ := by
    have := PiLp.norm_apply_le y C.vert
    simpa [Real.norm_eq_abs] using this
  have hεy : C.ε * y C.vert ≤ K 0 * K 0 :=
    calc C.ε * y C.vert ≤ C.ε * |y C.vert| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) C.ε_pos.le
      _ ≤ K 0 * K 0 := mul_le_mul hεK (hyv.trans hyK.le) (abs_nonneg _) hK0.le
  set P := K 0 * Real.exp (2 * K 0 ^ 2) with hP
  have hG : gInner (C.gm 0) y u u = 1 / c := by
    rw [hG2] at heik; field_simp; linarith
  have hic : 1 / c ≤ Real.exp (2 * K 0 ^ 2) := by
    rw [hc, one_div, ← Real.exp_neg, Real.exp_le_exp]; nlinarith
  have hw2 : ‖w‖ ^ 2 ≤ P := by
    have h1 : (K 0)⁻¹ * ‖w‖ ^ 2 ≤ Real.exp (2 * K 0 ^ 2) := (hG ▸ hell).trans hic
    have := mul_le_mul_of_nonneg_left h1 hK0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hK0.ne', one_mul] at this
  have hwM : ‖w‖ ≤ max 1 P := by
    by_cases h : ‖w‖ ≤ 1
    · exact h.trans (le_max_left _ _)
    · push Not at h
      exact (le_trans (by nlinarith) hw2).trans (le_max_right _ _)
  have h1 : (1 : ℝ) ≤ ‖fderiv ℝ C.ψ y‖ * max 1 P := by
    have e : (1 : ℝ) = fderiv ℝ C.ψ y w := by rw [hfw, ← hG1, heik]
    calc (1 : ℝ) = fderiv ℝ C.ψ y w := e
      _ ≤ ‖fderiv ℝ C.ψ y w‖ := le_abs_self _
      _ ≤ ‖fderiv ℝ C.ψ y‖ * ‖w‖ := (fderiv ℝ C.ψ y).le_opNorm w
      _ ≤ ‖fderiv ℝ C.ψ y‖ * max 1 P := mul_le_mul_of_nonneg_left hwM (norm_nonneg _)
  have hMpos : 0 < max 1 P := lt_of_lt_of_le one_pos (le_max_left _ _)
  unfold c1
  rw [div_le_iff₀ hMpos]; exact h1

/-! ## The segment -/

/-- Length of the descending segment. -/
def Lseg (K : ℕ → ℝ) : ℝ := min ((K 0)⁻¹ / 2) (c1 K / (2 * max (K 2) 1))

/-- The constant of `seg_bound`. -/
def Cseg (K : ℕ → ℝ) (m : ℕ) (p : ℝ) : ℝ := 2 / (m * p * c1 K) * (1 + 1 / Lseg K)

theorem Y₀_sub_Y (C : Collar n) : C.Y₀ ⊆ C.Y := fun _ hx =>
  interior_subset (C.Y₀_sub (subset_closure hx))

theorem Y_sub_Ωc (C : Collar n) : C.Y ⊆ C.Ωc := fun x hx => by
  rw [C.Y_def] at hx; exact hx.1

theorem Yh_sub_Y (C : Collar n) : C.Yh ⊆ C.Y := fun _ hx => Y₀_sub_Y C (C.Yh_sub hx)

theorem exists_descent (ℓ : E n →L[ℝ] ℝ) : ∃ v : E n, ‖v‖ ≤ 1 ∧ ℓ v = -‖ℓ‖ := by
  by_cases h0 : ℓ = 0
  · exact ⟨0, by simp, by simp [h0]⟩
  set w := (InnerProductSpace.toDual ℝ (E n)).symm ℓ with hw
  have hwn : ‖w‖ = ‖ℓ‖ := by rw [hw, LinearIsometryEquiv.norm_map]
  have hwp : 0 < ‖w‖ := by
    rw [hwn]; exact norm_pos_iff.2 h0
  refine ⟨-(‖w‖⁻¹) • w, ?_, ?_⟩
  · rw [norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ hwp.ne']
  · rw [← InnerProductSpace.toDual_symm_apply, ← hw, inner_smul_right, real_inner_self_eq_norm_sq,
      ← hwn]
    field_simp

theorem seg_bound (C : Collar n) {K : ℕ → ℝ} (hB : C.Bounded K)
    (hmarg : ∀ y ∈ C.Yh, ball y (K 0)⁻¹ ⊆ C.Y₀) {m : ℕ} (hm : 1 ≤ m) {s p : ℝ} (hs : 0 < s)
    (hp : 0 < p) {J : E n → ℝ} (hadm : ∀ z ∈ C.Y, J z ≤ C.r m s z ^ p) {y : E n}
    (hy : y ∈ C.Yh) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E n → G}
    (hfd : ∀ z ∈ C.Y, DifferentiableAt ℝ f z) (hf0 : ∀ z ∈ C.Y, ‖f z‖ ≤ J z)
    (hf1 : ∀ z ∈ C.Y, ‖fderiv ℝ f z‖ ≤ J z) :
    ‖f y‖ ≤ Cseg K m p * (s + wS s (C.ψ y - C.t₀)) * C.r m s y ^ p := by
  have hyY : y ∈ C.Y := Yh_sub_Y C hy
  have hyΩ : y ∈ C.Ω := C.Ωc_sub (Y_sub_Ωc C hyY)
  have hK0 : 0 < K 0 := lt_of_le_of_lt (norm_nonneg y) (by simpa using hB.2.2.2.2.2.1 hyΩ)
  set ρ := (K 0)⁻¹ with hρ
  have hρp : 0 < ρ := inv_pos.2 hK0
  have hball : ball y ρ ⊆ C.Y := (hmarg y hy).trans (Y₀_sub_Y C)
  have hc1 := c1_pos K
  set K2 := max (K 2) 1 with hK2
  have hK2p : 0 < K2 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set L := Lseg K with hL
  have hLp : 0 < L := lt_min (by positivity) (by positivity)
  have hLρ : L ≤ ρ / 2 := min_le_left _ _
  have hLK : K2 * L ≤ c1 K / 2 := by
    have : L ≤ c1 K / (2 * K2) := min_le_right _ _
    calc K2 * L ≤ K2 * (c1 K / (2 * K2)) := mul_le_mul_of_nonneg_left this hK2p.le
      _ = c1 K / 2 := by field_simp
  set ℓ := fderiv ℝ C.ψ y with hℓ
  have hℓl : c1 K ≤ ‖ℓ‖ := grad_lower C hB (Y_sub_Ωc C hyY)
  obtain ⟨v, hv1, hℓv⟩ := exists_descent ℓ
  -- points of the segment
  set z : ℝ → E n := fun τ => y + τ • v with hz
  have hzb : ∀ τ ∈ Icc 0 L, z τ ∈ ball y ρ := by
    intro τ hτ
    rw [mem_ball, dist_eq_norm, hz]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    calc τ * ‖v‖ ≤ L * 1 := mul_le_mul hτ.2 hv1 (norm_nonneg _) hLp.le
      _ < ρ := by linarith
  have hψs : ∀ x ∈ C.Y, ContDiffAt ℝ ∞ C.ψ x := fun x hx =>
    C.ψ_smooth.contDiffAt (C.Ωc.isOpen.mem_nhds (Y_sub_Ωc C hx))
  -- `dψ` is `K₂`-Lipschitz on the ball
  have hψd : ∀ x ∈ ball y ρ, ‖fderiv ℝ C.ψ x - ℓ‖ ≤ K2 * ‖x - y‖ := by
    intro x hx
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ C.ψ) (fun x hx => ?_)
      (fun x hx => ?_) (convex_ball y ρ) (mem_ball_self hρp) hx
    · exact ((hψs x (hball hx)).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
      exact (hB.2.2.1 2 x (Y_sub_Ωc C (hball hx))).trans (le_max_left _ _)
  -- `ψ` decreases at rate `c₁/2`
  have hzd : ∀ τ, HasDerivAt z v τ := fun τ => by
    have := ((hasDerivAt_id τ).smul_const v).const_add y
    convert this using 1 <;> first | rfl | simp
  have hψdec : ∀ τ ∈ Icc 0 L, C.ψ (z τ) ≤ C.ψ y - c1 K / 2 * τ := by
    have hd : ∀ τ ∈ Icc 0 L, HasDerivAt (fun τ => C.ψ (z τ) + c1 K / 2 * τ)
        (fderiv ℝ C.ψ (z τ) v + c1 K / 2) τ := fun τ hτ => by
      have h1 := ((hψs _ (hball (hzb τ hτ))).differentiableAt (by simp)).hasFDerivAt
      have := (h1.comp_hasDerivAt τ (hzd τ)).add ((hasDerivAt_id τ).const_mul (c1 K / 2))
      convert this using 1 <;> first | rfl | simp
    have hneg : ∀ τ ∈ Icc 0 L, fderiv ℝ C.ψ (z τ) v + c1 K / 2 ≤ 0 := by
      intro τ hτ
      have e : fderiv ℝ C.ψ (z τ) v = ℓ v + (fderiv ℝ C.ψ (z τ) - ℓ) v := by simp
      have hb : (fderiv ℝ C.ψ (z τ) - ℓ) v ≤ K2 * L := by
        calc (fderiv ℝ C.ψ (z τ) - ℓ) v ≤ ‖(fderiv ℝ C.ψ (z τ) - ℓ) v‖ := le_abs_self _
          _ ≤ ‖fderiv ℝ C.ψ (z τ) - ℓ‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K2 * ‖z τ - y‖) * 1 :=
            mul_le_mul (hψd _ (hzb τ hτ)) hv1 (norm_nonneg _) (by positivity)
          _ ≤ K2 * L := by
            rw [mul_one]
            refine mul_le_mul_of_nonneg_left ?_ hK2p.le
            simp only [hz, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
            nlinarith [norm_nonneg v, hτ.2]
      rw [e, hℓv]; linarith
    have hanti : AntitoneOn (fun τ => C.ψ (z τ) + c1 K / 2 * τ) (Icc 0 L) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L)
        (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ => (hd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
        fun τ hτ => ?_
      rw [(hd τ (interior_subset hτ)).deriv]
      exact hneg τ (interior_subset hτ)
    intro τ hτ
    have := hanti (left_mem_Icc.2 hLp.le) hτ hτ.1
    simp only [hz, zero_smul, add_zero, mul_zero] at this
    simp only [hz]; linarith
  -- decay of `r^p`
  set ts := C.ψ y - C.t₀ with hts
  set Ls := RadiusAux.logSlope s ts with hLs
  have hLsp : 0 < Ls := RadiusAux.logSlope_pos s ts hs
  set lam := m * p * Ls * (c1 K / 2) with hlam
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlamp : 0 < lam := by positivity
  set A := C.r m s y ^ p with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by
    rw [r_eq_wS C m hs.ne']; exact pow_nonneg (RadiusAux.wS_pos s _ hs).le _) _
  have hdec : ∀ τ ∈ Icc 0 L, C.r m s (z τ) ^ p ≤ A * Real.exp (-lam * τ) := by
    intro τ hτ
    rw [hA, r_eq_wS C m hs.ne', r_eq_wS C m hs.ne']
    have hu : C.ψ (z τ) - C.t₀ ≤ ts - c1 K / 2 * τ := by
      have := hψdec τ hτ; rw [hts]; linarith
    have h1 : (wS s (C.ψ (z τ) - C.t₀) ^ m) ^ p ≤ (wS s (ts - c1 K / 2 * τ) ^ m) ^ p :=
      Real.rpow_le_rpow (pow_nonneg (RadiusAux.wS_pos s _ hs).le _)
        (pow_le_pow_left₀ (RadiusAux.wS_pos s _ hs).le
          ((RadiusAux.strictMono_wS s hs).monotone hu) _) hp.le
    refine h1.trans ((wS_rpow_decay hs m hp.le (by nlinarith [hτ.1] :
      ts - c1 K / 2 * τ ≤ ts)).trans (le_of_eq ?_))
    congr 2; rw [hlam, hLs]; ring
  -- the one-dimensional bound along the reversed segment
  set g : ℝ → G := fun σ => f (z (L - σ)) with hg
  set g' : ℝ → G := fun σ => -(fderiv ℝ f (z (L - σ)) v) with hg'
  have hmemL : ∀ σ ∈ Icc 0 L, L - σ ∈ Icc 0 L := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hgd : ∀ σ ∈ Icc 0 L, HasDerivAt g (g' σ) σ := by
    intro σ hσ
    have h1 := (hfd _ (hball (hzb _ (hmemL σ hσ)))).hasFDerivAt
    have h2 : HasDerivAt (fun σ => z (L - σ)) (-v) σ := by
      have := (((hasDerivAt_id σ).const_sub L).smul_const v).const_add y
      convert this using 1 <;> first | rfl | simp
    have := h1.comp_hasDerivAt σ h2
    convert this using 1 <;> first | rfl | simp [hg']
  have hbd := decay_bound hLp.le hlamp hA0 hgd (by
      simp only [hg, sub_zero]
      calc ‖f (z L)‖ ≤ J (z L) := hf0 _ (hball (hzb L (right_mem_Icc.2 hLp.le)))
        _ ≤ C.r m s (z L) ^ p := hadm _ (hball (hzb L (right_mem_Icc.2 hLp.le)))
        _ ≤ A * Real.exp (-lam * L) := hdec L (right_mem_Icc.2 hLp.le))
    (fun σ hσ => by
      have hz' := hball (hzb _ (hmemL σ hσ))
      calc ‖g' σ‖ = ‖fderiv ℝ f (z (L - σ)) v‖ := norm_neg _
        _ ≤ ‖fderiv ℝ f (z (L - σ))‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ J (z (L - σ)) * 1 := mul_le_mul (hf1 _ hz') hv1 (norm_nonneg _)
            ((norm_nonneg _).trans (hf1 _ hz'))
        _ ≤ C.r m s (z (L - σ)) ^ p := by rw [mul_one]; exact hadm _ hz'
        _ ≤ A * Real.exp (-lam * (L - σ)) := hdec _ (hmemL σ hσ))
  have hgL : g L = f y := by simp [hg, hz]
  rw [hgL] at hbd
  -- the scalar estimate
  have hexp : Real.exp (-lam * L) ≤ 1 / (lam * L) := by
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (lam * L)])
  have hLs1 : 1 / Ls ≤ s + wS s ts := by
    have := RadiusAux.one_lt_logSlope_mul_delta_add_wS s ts hs
    rw [div_le_iff₀ hLsp]; linarith
  have hfin : Real.exp (-lam * L) + 1 / lam ≤ Cseg K m p * (s + wS s ts) := by
    have e : 1 / (lam * L) + 1 / lam = 2 / (m * p * c1 K) * (1 + 1 / L) * (1 / Ls) := by
      rw [hlam]; field_simp; ring
    calc Real.exp (-lam * L) + 1 / lam ≤ 1 / (lam * L) + 1 / lam := by linarith
      _ = 2 / (m * p * c1 K) * (1 + 1 / L) * (1 / Ls) := e
      _ ≤ 2 / (m * p * c1 K) * (1 + 1 / L) * (s + wS s ts) :=
          mul_le_mul_of_nonneg_left hLs1 (by positivity)
  calc ‖f y‖ ≤ A * (Real.exp (-lam * L) + 1 / lam) := hbd
    _ ≤ A * (Cseg K m p * (s + wS s ts)) := mul_le_mul_of_nonneg_left hfin hA0
    _ = _ := by ring

end LocalCalderon.Thm21.Geom.E7
