module

public import Proof.LocalCalderon.CollarD4XRad
import Proof.LocalCalderon.CollarD1Elem
import Proof.LocalCalderon.CollarD1Rays
public import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarBG
import Mathlib

/-! # The `g`-rays `τ ↦ exp_y(τu)` of the collar

Smoothness, the geodesic equation, distance from the centre and uniform bounds on the first
two derivatives (via conservation of speed). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4X
open Set Filter Topology
open scoped ContDiff ENNReal
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
variable {n : ℕ}

theorem continuous_gIn_self (g : MetricField n) (x : E n) :
    Continuous (fun v : E n => gIn g x v v) := by
  unfold gIn gInner
  fun_prop

theorem chr_smul (G : MetricField n) (x v : E n) (T : ℝ) :
    chr G x (T • v) (T • v) = (T * T) • chr G x v v := by
  unfold chr
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  congr 1
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem collar_g_transpose (C : Collar n) {z : E n} (hz : z ∈ C.Ω) :
    (C.g z).transpose = C.g z := by
  have h := (C.gm_posDef 0 z hz).isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  simp only [Collar.g, Collar.gam, Matrix.transpose_smul, h]

section collar
variable (C : Collar n) {y u : E n}

/-- The ray. -/
def ray (C : Collar n) (y u : E n) : ℝ → E n := fun t => C.ex y (t • u)

theorem normal_of (hy : y ∈ C.Y) : NormalBall C.g C.Ω y (C.ex y) (2 * C.R) := C.normal y hy

theorem gIn_ray (hu : gIn C.g y u u = 1) (t : ℝ) : gIn C.g y (t • u) (t • u) = t ^ 2 := by
  rw [Construct.gIn_smul_smul, hu, mul_one]

theorem ray_mem (hu : gIn C.g y u u = 1) {t : ℝ} (ht : |t| < 2 * C.R) :
    t • u ∈ {v : E n | gIn C.g y v v < (2 * C.R) ^ 2} := by
  show gIn C.g y (t • u) (t • u) < (2 * C.R) ^ 2
  rw [gIn_ray C hu, ← sq_abs]
  exact pow_lt_pow_left₀ ht (abs_nonneg _) (by norm_num)

theorem ray_contDiffAt (hy : y ∈ C.Y) (hu : gIn C.g y u u = 1) {t : ℝ} (ht : |t| < 2 * C.R) :
    ContDiffAt ℝ ∞ (ray C y u) t := by
  obtain ⟨hsm, -⟩ := normal_of C hy
  have hopen : IsOpen {v : E n | gIn C.g y v v < (2 * C.R) ^ 2} :=
    isOpen_lt (continuous_gIn_self _ _) continuous_const
  exact ContDiffAt.comp (g := C.ex y) (f := fun t : ℝ => t • u) t
    (hsm.contDiffAt (hopen.mem_nhds (ray_mem C hu ht))) (contDiff_id.smul contDiff_const).contDiffAt

theorem ray_zero (hy : y ∈ C.Y) : ray C y u 0 = y := by
  obtain ⟨-, h0, -⟩ := normal_of C hy
  simp [ray, h0]

theorem ray_mem_Ω (hy : y ∈ C.Y) (hu : gIn C.g y u u = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < 2 * C.R) : ray C y u t ∈ C.Ω := by
  obtain ⟨-, -, -, hgeo, -⟩ := normal_of C hy
  have hB := ray_mem C hu (t := t) (by rwa [abs_of_nonneg ht0])
  have := (hgeo _ hB).2 1 ⟨zero_le_one, le_rfl⟩
  simpa [ray] using this

theorem ray_cedist (hy : y ∈ C.Y) (hu : gIn C.g y u u = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < 2 * C.R) : cedist C.g C.Ω y (ray C y u t) = ENNReal.ofReal t := by
  obtain ⟨-, -, -, -, hdist, -⟩ := normal_of C hy
  have hB := ray_mem C hu (t := t) (by rwa [abs_of_nonneg ht0])
  rw [ray, hdist _ hB, gNorm, gIn_ray C hu, Real.sqrt_sq ht0]

theorem ray_ne (hy : y ∈ C.Y) (hu : gIn C.g y u u = 1) {t : ℝ} (ht0 : 0 < t)
    (ht : t < 2 * C.R) : ray C y u t ≠ y := by
  obtain ⟨-, h0, hinj, -⟩ := normal_of C hy
  intro h
  have hB := ray_mem C hu (t := t) (by rwa [abs_of_pos ht0])
  have hB0 : (0 : E n) ∈ {v : E n | gIn C.g y v v < (2 * C.R) ^ 2} := by
    have := ray_mem C hu (t := 0) (by simpa using lt_of_lt_of_le ht0 ht.le)
    simpa using this
  have := hinj hB hB0 (by rw [h0]; exact h)
  rcases smul_eq_zero.mp this with h1 | h1
  · exact ht0.ne' h1
  · rw [h1] at hu
    simp [gIn, gInner] at hu

theorem ray_geod (hy : y ∈ C.Y) (hu : gIn C.g y u u = 1) {T : ℝ} (hT0 : 0 < T)
    (hT : T < 2 * C.R) {t : ℝ} (ht : t ∈ Icc 0 T) :
    deriv (deriv (ray C y u)) t +
      chr C.g (ray C y u t) (deriv (ray C y u) t) (deriv (ray C y u) t) = 0 := by
  obtain ⟨-, -, -, hgeo, -⟩ := normal_of C hy
  set c := ray C y u with hc
  have hB := ray_mem C hu (t := T) (by rwa [abs_of_pos hT0])
  have hs : t / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hT0.le, (div_le_one hT0).mpr ht.2⟩
  have hG := ((hgeo _ hB).1 (t / T) hs).2
  have hcT : (fun s : ℝ => C.ex y (s • T • u)) = fun s => c (T * s) := by
    funext s; simp only [hc, ray, smul_smul, mul_comm]
  rw [hcT] at hG
  have hTt : T * (t / T) = t := mul_div_cancel₀ t hT0.ne'
  have htR : |t| < 2 * C.R := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
  have hcd := ray_contDiffAt C hy hu htR
  have hdd : DifferentiableAt ℝ (deriv c) t :=
    ((hcd.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hd1 : deriv (fun s => c (T * s)) = fun s => T • deriv c (T * s) :=
    funext fun s => deriv_comp_mul_left T c s
  have hd2 : deriv (fun s => T • deriv c (T * s)) (t / T) =
      T • (T • deriv (deriv c) t) := by
    have hdiff : DifferentiableAt ℝ (fun s => deriv c (T * s)) (t / T) := by
      have : DifferentiableAt ℝ (deriv c) (T * (t / T)) := by rwa [hTt]
      exact this.comp (t / T) ((differentiableAt_id.const_mul T))
    have h3 : deriv (fun s => T • deriv c (T * s)) (t / T) =
        T • deriv (fun s => deriv c (T * s)) (t / T) := (hdiff.hasDerivAt.const_smul T).deriv
    rw [h3, deriv_comp_mul_left, hTt]
  beta_reduce at hG
  rw [hd1, hd2, hTt, chr_smul, smul_smul, ← smul_add] at hG
  rcases smul_eq_zero.mp hG with h | h
  · exact absurd h (mul_ne_zero hT0.ne' hT0.ne')
  · rwa [hTt] at h

theorem ray_speed_const {K : ℕ → ℝ} (hB : C.Bounded K) (hy : y ∈ C.Y)
    (hu : gIn C.g y u u = 1) {T : ℝ} (hT0 : 0 < T) (hT : T < 2 * C.R) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    gIn C.g (ray C y u t) (deriv (ray C y u) t) (deriv (ray C y u) t) =
      gIn C.g y (deriv (ray C y u) 0) (deriv (ray C y u) 0) := by
  set c := ray C y u with hc
  let f : ℝ → ℝ := fun s => gIn C.g (c s) (deriv c s) (deriv c s)
  have hf : ∀ s ∈ Icc 0 T, HasDerivAt f 0 s := by
    intro s hs
    have hsR : s < 2 * C.R := by linarith [hs.2]
    have hx := ray_mem_Ω C hy hu hs.1 hsR
    have hJ := cc_collar_jet C hB hx 0
    refine speed_hasDerivAt C.g (fun a b => (hJ.1 a b).differentiableAt (by norm_num)) hJ.2.1
      ?_ ?_ (ray_geod C hy hu hT0 hT hs)
    · filter_upwards [C.Ω.isOpen.mem_nhds hx] with z hz using collar_g_transpose C hz
    · exact (ray_contDiffAt C hy hu (by rw [abs_of_nonneg hs.1]; exact hsR)).of_le (by simp)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := fun _ => 0)
    (a := 0) (b := T) (C := 0) (fun s hs => (hf s hs).hasDerivWithinAt)
    (fun s _ => by simp) t ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  change f t = _
  rw [h]
  simp only [f, hc, ray_zero C hy]

theorem ray_dist_le {K : ℕ → ℝ} (hB : C.Bounded K) (hy : y ∈ C.Y)
    (hu : gIn C.g y u u = 1) {t : ℝ} (ht0 : 0 < t) (ht : t < 2 * C.R) :
    ‖ray C y u t - y‖ ≤ 2 * Real.sqrt (ccΛ K) * t := by
  have hΛ : 0 < ccΛ K := cc_Λ_pos C hB (C.Ωc_sub ((C.Y_def ▸ hy).1))
  have hell : ∀ x ∈ (C.Ω : Set (E n)), ∀ v : E n, (ccΛ K)⁻¹ * ‖v‖ ^ 2 ≤ gIn C.g x v v :=
    fun x hx v => cc_g_coercive C hB hx 0 v
  have hlt : cedist C.g C.Ω y (ray C y u t) < ENNReal.ofReal (2 * t) := by
    rw [ray_cedist C hy hu ht0.le ht]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have h := Construct.cedist_lt_dist (inv_pos.mpr hΛ) (BG.g_entries_continuousOn C) hell hlt
  rw [dist_comm, dist_eq_norm, Real.sqrt_inv, div_inv_eq_mul] at h
  linarith

theorem ray_deriv0_le {K : ℕ → ℝ} (hB : C.Bounded K) (hy : y ∈ C.Y)
    (hu : gIn C.g y u u = 1) :
    ‖deriv (ray C y u) 0‖ ≤ 2 * Real.sqrt (ccΛ K) := by
  have hR : 0 < 2 * C.R := by linarith [C.R_pos]
  have hd : HasDerivAt (ray C y u) (deriv (ray C y u) 0) 0 :=
    ((ray_contDiffAt C hy hu (by simpa using hR)).differentiableAt (by simp)).hasDerivAt
  have hlim := hd.tendsto_slope_zero_right.norm
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  rw [zero_add, ray_zero C hy, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht.1]
  have := ray_dist_le C hB hy hu ht.1 ht.2
  rw [inv_mul_le_iff₀ ht.1]
  linarith

/-- The uniform speed bound. -/
def rayV (n : ℕ) (K : ℕ → ℝ) : ℝ := 2 * Real.sqrt (D4Local.Lg n K) * ccΛ K

/-- The uniform acceleration bound. -/
def rayA (n : ℕ) (K : ℕ → ℝ) : ℝ := n * (n * (n * ccΓB n (ccBK K))) * rayV n K * rayV n K

theorem ray_bounds {K : ℕ → ℝ} (hB : C.Bounded K) (hy : y ∈ C.Y)
    (hu : gIn C.g y u u = 1) {T : ℝ} (hT0 : 0 < T) (hT : T < 2 * C.R) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasDerivAt (ray C y u) (deriv (ray C y u) t) t ∧
      HasDerivAt (deriv (ray C y u)) (deriv (deriv (ray C y u)) t) t ∧
      ‖deriv (ray C y u) t‖ ≤ rayV n K ∧ ‖deriv (deriv (ray C y u)) t‖ ≤ rayA n K := by
  set c := ray C y u with hc
  have htR : t < 2 * C.R := by linarith [ht.2]
  have hcd := ray_contDiffAt C hy hu (by rw [abs_of_nonneg ht.1]; exact htR)
  have hx := ray_mem_Ω C hy hu ht.1 htR
  have hyΩ : y ∈ C.Ω := C.Ωc_sub ((C.Y_def ▸ hy).1)
  have hΛ : 0 < ccΛ K := cc_Λ_pos C hB hyΩ
  have hd2 : DifferentiableAt ℝ (deriv c) t :=
    ((hcd.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hV : ‖deriv c t‖ ≤ rayV n K := by
    have h1 := cc_g_coercive C hB hx 0 (deriv c t)
    have h2 : gIn C.g (c t) (deriv c t) (deriv c t) = _ := ray_speed_const C hB hy hu hT0 hT ht
    have h3 := D4Local.g_upper C hB hyΩ (deriv c 0)
    have h4 := ray_deriv0_le C hB hy hu
    have h5 : ‖deriv c 0‖ ^ 2 ≤ 4 * ccΛ K := by
      have := pow_le_pow_left₀ (norm_nonneg _) h4 2
      rw [mul_pow, Real.sq_sqrt hΛ.le] at this
      linarith
    have hL : 0 ≤ D4Local.Lg n K := by linarith [D4Local.one_le_Lg' (n := n) K]
    have h6 : ‖deriv c t‖ ^ 2 ≤ (rayV n K) ^ 2 := by
      have e : (rayV n K) ^ 2 = 4 * D4Local.Lg n K * ccΛ K ^ 2 := by
        unfold rayV; rw [mul_pow, mul_pow, Real.sq_sqrt hL]; ring
      rw [e]
      have h7 : (ccΛ K)⁻¹ * ‖deriv c t‖ ^ 2 ≤ D4Local.Lg n K * (4 * ccΛ K) := by
        have : (ccΛ K)⁻¹ * ‖deriv c t‖ ^ 2 ≤ gIn C.g (c t) (deriv c t) (deriv c t) := h1
        rw [h2] at this
        exact this.trans (h3.trans (mul_le_mul_of_nonneg_left h5 hL))
      rw [inv_mul_le_iff₀ hΛ] at h7
      nlinarith
    have hV0 : 0 ≤ rayV n K := by unfold rayV; positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hV0 (by norm_num)).mp h6
  refine ⟨(hcd.differentiableAt (by simp)).hasDerivAt, hd2.hasDerivAt, hV, ?_⟩
  have hgeo := ray_geod C hy hu hT0 hT ht
  rw [eq_neg_of_add_eq_zero_left hgeo, norm_neg]
  have hΓ : ∀ k i j, |christoffel C.g (c t) k i j| ≤ ccΓB n (ccBK K) :=
    cc_christoffel_bound (cc_collar_jet C hB hx 0)
  refine (chr_norm_le C.g (c t) _ _ hΓ).trans ?_
  have hΓ0 : 0 ≤ (n : ℝ) * (n * (n * ccΓB n (ccBK K))) := by
    have : 0 ≤ ccBK K := by
      unfold ccBK ccP ccQ ccΛ ccE0
      have := D1.cc_K0_pos C hB hyΩ
      positivity
    unfold ccΓB; positivity
  have hV0 : 0 ≤ rayV n K := by unfold rayV; positivity
  unfold rayA
  have := mul_le_mul hV hV (norm_nonneg _) hV0
  calc _ = (n : ℝ) * (n * (n * ccΓB n (ccBK K))) * (‖deriv c t‖ * ‖deriv c t‖) := by ring
    _ ≤ (n : ℝ) * (n * (n * ccΓB n (ccBK K))) * (rayV n K * rayV n K) :=
        mul_le_mul_of_nonneg_left this hΓ0
    _ = _ := by ring

end collar

end LocalCalderon.Thm21.Geom.D4X
