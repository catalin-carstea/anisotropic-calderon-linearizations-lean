module

public import Proof.LocalCalderon.CollarF1PerturbationTensor
import Proof.LocalCalderon.CollarD4J
import Proof.LocalCalderon.CollarD4XRad
import Proof.LocalCalderon.CollarBGUChristoffel
import Proof.LocalCalderon.CollarD4XExp
import Proof.LocalCalderon.CollarD4XTrace
import Proof.LocalCalderon.CollarD5Dual
import Proof.LocalCalderon.CollarCurvJet
import Proof.LocalCalderon.CollarD5Perturb
import Proof.LocalCalderon.CollarD5LocalProp
import Proof.LocalCalderon.CollarCurvMetricEnt
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CollarF1Scale
import Proof.LocalCalderon.CollarD5Tangent
import Proof.LocalCalderon.LemCubicCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set Filter D4X D4Local TauCeti
open scoped ContDiff Topology Matrix
variable {n : ℕ}

private theorem euclidean_norm_le_of_entries {v : E n} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i, |v i| ≤ D) : ‖v‖ ≤ Real.sqrt n * D := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hD, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin n, D ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = _ := by simp

private theorem h_posDef_at (C : Collar n) {m : ℕ} {s : ℝ} {x : E n} (hs : 0 < s)
    (hx : x ∈ C.Ω) (j : Fin 2) : (C.h m s j x).PosDef := by
  have hr := BG.Collar_r_pos C (m := m) hs x
  unfold Collar.h
  exact (D1.cc_gam_posDef C j hx).smul (by positivity)

private theorem rescale_upper_ell {h k : MetricField n} {x y : E n} {a b Λ : ℝ}
    (hr : IsRescale h k y a b)
    (hell : ∀ v : E n, gIn k (aff y b x) v v ≤ Λ * ‖v‖ ^ 2) (v : E n) :
    gIn h x v v ≤ (a ^ 2)⁻¹ * Λ * ‖v‖ ^ 2 := by
  have he : gIn h x v v = (a ^ 2)⁻¹ * gIn k (aff y b x) v v := gInner_rescale hr x _ _
  rw [he, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hell v) (by positivity)

/-- Both actual tangential directions and their perturbations are uniformly
controlled in the Euclidean coordinates on the product. -/
theorem tangential_direction_perturbation (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ A > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n,
    C.Bounded K → C.MetricBound C₀ m s → ∀ p ∈ C.Near m s,
    let h := C.h m s 0
    let g := C.h m s 1
    let l := C.ell m s
    let r := C.r m s p.2
    1 ≤ l p → ∀ u : P n → ℝ,
    let U := WithLp.toLp 2 (dxGrad h u p)
    let V := WithLp.toLp 2 (dyGrad h u p)
    let En := gIn h p.1 U U + gIn h p.2 V V
    ‖tangentialDirection h g l u p - (U, -V)‖ ≤ A * r ^ 3 * Real.sqrt En ∧
    ‖(U, -V)‖ ≤ A * r * Real.sqrt En ∧
    ‖tangentialDirection h g l u p‖ ≤ 2 * A * r * Real.sqrt En := by
  obtain ⟨A, hA, mA, HA⟩ := tangentialAlpha_collar_jets (n := n) K C₀
  obtain ⟨Λ, B, ρ, CJ, mP, hΛ, hρ, hρ4, HP⟩ := D4X.near_pack (n := n) K
  obtain ⟨mR, HR⟩ := radius_small_at_Y (n := n) (δ := 1) (by norm_num)
  let D := Real.sqrt Λ * (1 + A + Real.sqrt n * n * |C₀|)
  have hD : 0 < D := by positivity
  refine ⟨D, hD, mA + mP + mR, ?_⟩
  intro m hm s hs C hC hM p hp
  dsimp only
  intro hL u
  set h := C.h m s 0
  set g := C.h m s 1
  set l := C.ell m s
  set r := C.r m s p.2
  set U := WithLp.toLp 2 (dxGrad h u p)
  set V := WithLp.toLp 2 (dyGrad h u p)
  set P := gIn h p.1 U U
  set Q := gIn h p.2 V V
  set En := P + Q
  have hr : 0 < r := BG.Collar_r_pos C hs.1 p.2
  have hr1 : r ≤ 1 := (HR m (by omega) s hs C p.2 hp.1).le
  have hα := (HA m (by omega) s hs C hC hM p hp hL).1
  change |tangentialAlpha g l p - 1| ≤ A * r ^ 2 at hα
  obtain ⟨_, G, hξρ, _, _, _, _⟩ := HP m (by omega) s hs C hC p hp
  set b := bS K C m s p.2
  set ξ := aff p.2 b p.1
  have hξ : ξ ∈ _root_.Metric.ball (0 : E n) 1 :=
    by
      rw [_root_.Metric.mem_ball, dist_zero_right]
      exact hξρ.trans_le (hρ4.trans (by norm_num))
  have h0 : 0 ∈ _root_.Metric.ball (0 : E n) 1 := _root_.Metric.mem_ball_self one_pos
  have h0' : aff p.2 b p.2 ∈ _root_.Metric.ball (0 : E n) 1 := by rwa [aff_self]
  have hres := isRescale_kS K C m s p.2 G.a_pos.ne' G.b_pos.ne'
  have hU2 : ‖U‖ ^ 2 ≤ r ^ 2 * Λ * P :=
    D4X.norm_sq_le_gIn hr hΛ hres (fun w => (G.ell ξ hξ w).1) U
  have hV2 : ‖V‖ ^ 2 ≤ r ^ 2 * Λ * Q :=
    D4X.norm_sq_le_gIn hr hΛ hres (fun w => (G.ell _ h0' w).1) V
  have hP : 0 ≤ P := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hU2) (by positivity)
  have hQ : 0 ≤ Q := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hV2) (by positivity)
  have hU : ‖U‖ ≤ r * Real.sqrt Λ * Real.sqrt En :=
    (D4X.norm_le_gNorm hr hΛ hU2).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right hQ)) (by positivity))
  have hV : ‖V‖ ≤ r * Real.sqrt Λ * Real.sqrt En :=
    (D4X.norm_le_gNorm hr hΛ hV2).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_left hP)) (by positivity))
  have hy := hp.1
  rw [C.Y_def] at hy
  have hyP := h_posDef_at C (m := m) hs.1 (C.Ωc_sub hy.1) 0
  have hdu (i : Fin n) : |d1 (fun y => u (p.1,y)) i p.2| ≤
      r⁻¹ * Real.sqrt Λ * Real.sqrt En := by
    have H := BG.sq_fderiv_le h (fun y => u (p.1,y)) p.2 hyP (axis i)
    change (d1 (fun y => u (p.1,y)) i p.2) ^ 2 ≤ Q * gIn h p.2 (axis i) (axis i) at H
    have Hb := rescale_upper_ell hres (fun v => (G.ell _ h0' v).2) (axis i)
    rw [cubic_norm_axis, one_pow, mul_one] at Hb
    have H₂ : (d1 (fun y => u (p.1,y)) i p.2) ^ 2 ≤ Q * ((r ^ 2)⁻¹ * Λ) :=
      H.trans (mul_le_mul_of_nonneg_left Hb hQ)
    have H₃ := Real.sqrt_le_sqrt H₂
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hQ, Real.sqrt_mul (by positivity), Real.sqrt_inv,
      Real.sqrt_sq hr.le] at H₃
    calc
      _ ≤ Real.sqrt Q * (r⁻¹ * Real.sqrt Λ) := H₃
      _ ≤ _ := by
        rw [mul_comm (Real.sqrt Q)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_left hP)) (by positivity)
  have hinv (i j : Fin n) : |((g p.2)⁻¹ - (h p.2)⁻¹) i j| ≤ |C₀| * r ^ 4 := by
    have hΔ (i j : Fin n) := (hM p.2 hp.1 i j).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg r))
    convert D1.cc_D_entry C hC hs.1 hy.1 hΔ i j using 1
    ring
  set W := WithLp.toLp 2 (dyGrad g u p) - V
  have hW (i : Fin n) : |W i| ≤ n * (|C₀| * r ^ 4 * (r⁻¹ * Real.sqrt Λ * Real.sqrt En)) := by
    change |dyGrad g u p i - dyGrad h u p i| ≤ _
    unfold dyGrad gradVec
    rw [← Finset.sum_sub_distrib]
    refine D1.cc_abs_sum_le fun j => ?_
    rw [← sub_mul, ← Matrix.sub_apply, abs_mul]
    exact mul_le_mul (hinv i j) (hdu j) (abs_nonneg _) (by positivity)
  have hWnorm : ‖W‖ ≤ Real.sqrt n * (n * (|C₀| * r ^ 4 * (r⁻¹ * Real.sqrt Λ * Real.sqrt En))) :=
    euclidean_norm_le_of_entries (by positivity) hW
  have hD₁ : Real.sqrt Λ ≤ D := by
    dsimp [D]
    apply le_mul_of_one_le_right (by positivity)
    exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))
  have hD₂ : A * Real.sqrt Λ ≤ D := by
    calc
      _ = Real.sqrt Λ * A := mul_comm _ _
      _ ≤ _ := by
        dsimp [D]
        gcongr
        linarith [show 0 ≤ Real.sqrt n * ↑n * |C₀| by positivity]
  have hD₃ : Real.sqrt n * n * |C₀| * Real.sqrt Λ ≤ D := by
    dsimp [D]
    rw [mul_comm (Real.sqrt n * n * |C₀|)]
    gcongr
    linarith
  have hpert : ‖tangentialDirection h g l u p - (U,-V)‖ ≤ D * r ^ 3 * Real.sqrt En := by
    rw [Prod.norm_mk]
    apply max_le
    · change ‖tangentialAlpha g l p • U - U‖ ≤ _
      rw [← show (tangentialAlpha g l p - 1) • U = tangentialAlpha g l p • U - U by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (A * r ^ 2) * (r * Real.sqrt Λ * Real.sqrt En) :=
          mul_le_mul hα hU (norm_nonneg _) (by positivity)
        _ = (A * Real.sqrt Λ) * r ^ 3 * Real.sqrt En := by ring
        _ ≤ _ := by gcongr
    · change ‖-WithLp.toLp 2 (dyGrad g u p) - -V‖ ≤ _
      rw [neg_sub_neg, norm_sub_rev]
      calc
        _ ≤ _ := hWnorm
        _ = (Real.sqrt n * n * |C₀| * Real.sqrt Λ) * r ^ 3 * Real.sqrt En := by field_simp
        _ ≤ _ := by gcongr
  have heq : ‖((U,-V) : Thm21.P n)‖ ≤ D * r * Real.sqrt En := by
    rw [Prod.norm_mk, norm_neg]
    apply (max_le hU hV).trans
    rw [mul_comm r]
    gcongr
  refine ⟨hpert, heq, ?_⟩
  calc
    _ ≤ ‖tangentialDirection h g l u p - (U,-V)‖ + ‖((U,-V) : Thm21.P n)‖ := norm_le_norm_sub_add _ _
    _ ≤ D * r ^ 3 * Real.sqrt En + D * r * Real.sqrt En := add_le_add hpert heq
    _ ≤ D * r * Real.sqrt En + D * r * Real.sqrt En := by
      gcongr
      nlinarith [mul_nonneg hr.le (show 0 ≤ 1 - r ^ 2 by nlinarith)]
    _ = _ := by ring


/-- The flux paired with the distance differential differs from the
equal-metric longitudinal component by a uniformly small weighted error. -/
theorem transport_direction_error (K : ℕ → ℝ) (C₀ ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n,
    C.Bounded K → C.MetricBound C₀ m s → ∀ p ∈ C.Near m s,
    let h := C.h m s 0
    let g := C.h m s 1
    let l := C.ell m s
    let r := C.r m s p.2
    let η₂ := l p ^ 2 * r ^ 2 * C.β m s p.2
    1 ≤ l p → ∀ u : P n → ℝ,
    let U := WithLp.toLp 2 (dxGrad h u p)
    let V := WithLp.toLp 2 (dyGrad h u p)
    let En := gIn h p.1 U U + gIn h p.2 V V
    (fderiv ℝ l p (tangentialDirection h g l u p) - fderiv ℝ l p (U,-V)) ^ 2 ≤ ε * η₂ * En := by
  obtain ⟨D, hD, mD, HD⟩ := tangential_direction_perturbation (n := n) K C₀
  obtain ⟨A, mA, HA⟩ := ell_coordinate_jets (n := n) K
  obtain ⟨mS, HS⟩ := energy_scales_small (n := n) K 1 (by norm_num)
  let B := 1 + |A| * D
  have hB : 0 < B := by positivity
  obtain ⟨mR, HR⟩ := radius_small_at_Y (n := n) (δ := Real.sqrt (ε / B ^ 2)) (by positivity)
  obtain ⟨a, mN, HN⟩ := D4X.ends (n := n) K
  refine ⟨mD + mA + mS + mR + mN, ?_⟩
  intro m hm s hs C hC hM p hp
  dsimp only
  intro hL u
  set h := C.h m s 0
  set g := C.h m s 1
  set l := C.ell m s
  set L := l p
  set r := C.r m s p.2
  set β := C.β m s p.2
  set U := WithLp.toLp 2 (dxGrad h u p)
  set V := WithLp.toLp 2 (dyGrad h u p)
  set Z := tangentialDirection h g l u p
  set Z₀ : P n := (U,-V)
  set En := gIn h p.1 U U + gIn h p.2 V V
  have hr : 0 < r := BG.Collar_r_pos C hs.1 p.2
  have hβ : 1 ≤ β := (HS m (by omega) s hs C hC p hp).1
  have hδ : r ≤ Real.sqrt (ε / B ^ 2) := (HR m (by omega) s hs C p.2 hp.1).le
  have hnorm : ‖Z - Z₀‖ ≤ D * r ^ 3 * Real.sqrt En := (HD m (by omega) s hs C hC hM p hp hL u).1
  have hfirst : |fderiv ℝ l p (Z-Z₀)| ≤ A * r⁻¹ * ‖Z-Z₀‖ :=
    (HA m (by omega) s hs C hC p hp 0 (Z-Z₀)).1
  have hvalue : |fderiv ℝ l p (Z-Z₀)| ≤ B * r ^ 2 * Real.sqrt En := calc
    _ ≤ |A| * r⁻¹ * ‖Z-Z₀‖ := hfirst.trans (by gcongr; exact le_abs_self _)
    _ ≤ |A| * r⁻¹ * (D * r ^ 3 * Real.sqrt En) := by gcongr
    _ = (|A| * D) * r ^ 2 * Real.sqrt En := by field_simp
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one
  have hn := (HN m (by omega) s hs C hC p hp).1
  have hE : 0 ≤ En := add_nonneg (hn U).1 (hn V).2
  have hr2 : r ^ 2 ≤ ε / B ^ 2 :=
    (pow_le_pow_left₀ hr.le hδ 2).trans_eq (Real.sq_sqrt (by positivity))
  change (fderiv ℝ l p Z - fderiv ℝ l p Z₀) ^ 2 ≤ ε * (L ^ 2 * r ^ 2 * β) * En
  rw [← map_sub, ← sq_abs (fderiv ℝ l p (Z-Z₀))]
  calc
    _ ≤ (B * r ^ 2 * Real.sqrt En) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hvalue 2
    _ = (B ^ 2 * r ^ 2) * r ^ 2 * En := by rw [mul_pow, Real.sq_sqrt hE]; ring
    _ ≤ ε * r ^ 2 * En := by gcongr; exact (le_div_iff₀' (by positivity)).mp hr2
    _ ≤ _ := by
      have hL2 : 1 ≤ L ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hL 2
      have hη : r ^ 2 ≤ L ^ 2 * r ^ 2 * β := calc
        _ = 1 * r ^ 2 * 1 := by ring
        _ ≤ _ := by gcongr
      gcongr


private theorem abs_component_le_norm (v : E n) (i : Fin n) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private theorem chr_sub_metric_le (h g : MetricField n) (x U V : E n) {D : ℝ}
    (hD : 0 ≤ D)
    (hΓ : ∀ k i j, |christoffel g x k i j - christoffel h x k i j| ≤ D) :
    ‖chr g x U V - chr h x U V‖ ≤ Real.sqrt n * (n * (n * (D * ‖U‖ * ‖V‖))) := by
  apply euclidean_norm_le_of_entries (by positivity)
  intro k
  simp only [PiLp.sub_apply, D1.cc_chr_apply]
  rw [← Finset.sum_sub_distrib]
  apply D1.cc_abs_sum_le
  intro i
  rw [← Finset.sum_sub_distrib]
  apply D1.cc_abs_sum_le
  intro j
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul]
  exact mul_le_mul
    (mul_le_mul (hΓ k i j) (abs_component_le_norm U i) (abs_nonneg _) hD)
    (abs_component_le_norm V j) (abs_nonneg _) (by positivity)

private def prodConnection (h g : MetricField n) (p u v : P n) : P n :=
  (chr h p.1 u.1 v.1, chr g p.2 u.2 v.2)

private theorem prodConnection_add_left (h g : MetricField n) (p a b c : P n) :
    prodConnection h g p (a + b) c = prodConnection h g p a c + prodConnection h g p b c := by
  simp [prodConnection, D1.cc_chr_add_left]

private theorem prodConnection_add_right (h g : MetricField n) (p a b c : P n) :
    prodConnection h g p a (b + c) = prodConnection h g p a b + prodConnection h g p a c := by
  simp [prodConnection, D1.cc_chr_add_right]

private theorem prodConnection_delta (h g : MetricField n) (p a b : P n) :
    prodConnection h g p a a - prodConnection h g p b b =
      prodConnection h g p (a - b) a + prodConnection h g p b (a - b) := by
  have h1 := prodConnection_add_left h g p (a - b) b a
  have h2 := prodConnection_add_right h g p b (a - b) b
  rw [sub_add_cancel] at h1 h2
  rw [h1, h2]
  abel

private theorem prodConnection_le {h g : MetricField n} {p : P n} {D : ℝ} (hD : 0 ≤ D)
    (hΓ₁ : ∀ k i j, |christoffel h p.1 k i j| ≤ D)
    (hΓ₂ : ∀ k i j, |christoffel g p.2 k i j| ≤ D) (a b : P n) :
    ‖prodConnection h g p a b‖ ≤ n ^ 3 * D * ‖a‖ * ‖b‖ := by
  simp only [prodConnection, Prod.norm_mk]
  apply max_le
  · calc
      _ ≤ n * (n * (n * D)) * ‖a.1‖ * ‖b.1‖ := D4X.chr_norm_le h p.1 a.1 b.1 hΓ₁
      _ = n ^ 3 * D * ‖a.1‖ * ‖b.1‖ := by ring
      _ ≤ n ^ 3 * D * max ‖a.1‖ ‖a.2‖ * max ‖b.1‖ ‖b.2‖ := by gcongr <;> exact le_max_left _ _
  · calc
      _ ≤ n * (n * (n * D)) * ‖a.2‖ * ‖b.2‖ := D4X.chr_norm_le g p.2 a.2 b.2 hΓ₂
      _ = n ^ 3 * D * ‖a.2‖ * ‖b.2‖ := by ring
      _ ≤ n ^ 3 * D * max ‖a.1‖ ‖a.2‖ * max ‖b.1‖ ‖b.2‖ := by gcongr <;> exact le_max_right _ _

private theorem prodConnection_metric_delta_le {h g : MetricField n} {p : P n} {D : ℝ}
    (hD : 0 ≤ D) (hΓ : ∀ k i j, |christoffel g p.2 k i j - christoffel h p.2 k i j| ≤ D)
    (a : P n) : ‖prodConnection h g p a a - prodConnection h h p a a‖ ≤
      (Real.sqrt n * n ^ 2) * D * ‖a‖ ^ 2 := by
  change ‖((chr h p.1 a.1 a.1 - chr h p.1 a.1 a.1,
    chr g p.2 a.2 a.2 - chr h p.2 a.2 a.2) : P n)‖ ≤ _
  rw [sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  calc
    _ ≤ Real.sqrt n * (n * (n * (D * ‖a.2‖ * ‖a.2‖))) := chr_sub_metric_le h g p.2 a.2 a.2 hD hΓ
    _ = (Real.sqrt n * n ^ 2) * D * ‖a.2‖ ^ 2 := by ring
    _ ≤ _ := by gcongr; exact norm_snd_le a

/-- The two contributions to the Hessian perturbation, a change of connection
on the right and a change of both flux vectors. -/
private theorem prodHess_perturb_bound {h g : MetricField n} {p : P n} {l : P n → ℝ}
    (hl : ContDiffAt ℝ 2 l p) {F J D G : ℝ}
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hF₀ : 0 ≤ F)
    (hF : ∀ w, |fderiv ℝ l p w| ≤ F * ‖w‖)
    (hJ : ∀ v w, |fderiv ℝ (fun q => fderiv ℝ l q w) p v| ≤ J * ‖v‖ * ‖w‖)
    (hΓ₁ : ∀ k i j, |christoffel h p.1 k i j| ≤ G)
    (hΓ₂ : ∀ k i j, |christoffel h p.2 k i j| ≤ G)
    (hΓ : ∀ k i j, |christoffel g p.2 k i j - christoffel h p.2 k i j| ≤ D)
    (z z₀ : P n) :
    |prodHess h g l p z.1 z.2 - prodHess h h l p z₀.1 z₀.2| ≤
      (J + F * n ^ 3 * G) * ‖z - z₀‖ * (‖z‖ + ‖z₀‖) +
      F * (Real.sqrt n * n ^ 2) * D * ‖z‖ ^ 2 := by
  let M := fderiv ℝ (fderiv ℝ l) p
  have hM (v w : P n) : fderiv ℝ (fun q => fderiv ℝ l q w) p v = M v w := by
    have H := (hl.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    simpa [M] using congrArg (fun f : P n →L[ℝ] ℝ => f v)
      ((H.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv)
  have hMdelta : M z z - M z₀ z₀ = M (z-z₀) z + M z₀ (z-z₀) := by
    simp only [map_sub]
    change M z z - M z₀ z₀ = (M z z - M z₀ z) + (M z₀ z - M z₀ z₀)
    ring
  have hCdelta :
      prodConnection h g p z z - prodConnection h h p z₀ z₀ =
      (prodConnection h g p z z - prodConnection h h p z z) +
        prodConnection h h p (z - z₀) z + prodConnection h h p z₀ (z - z₀) := by
    have H := prodConnection_delta h h p z z₀
    rw [add_assoc, ← H]
    abel
  let c := prodConnection h g p z z - prodConnection h h p z z
  let b := prodConnection h h p (z-z₀) z
  let e := prodConnection h h p z₀ (z-z₀)
  have hconnect :
      fderiv ℝ l p (prodConnection h g p z z) - fderiv ℝ l p (prodConnection h h p z₀ z₀) =
        fderiv ℝ l p c + fderiv ℝ l p b + fderiv ℝ l p e := by
    rw [← map_sub, hCdelta, map_add, map_add]
  have h1 := hJ (z - z₀) z
  have h2 := hJ z₀ (z - z₀)
  rw [hM] at h1 h2
  have h3 := (hF c).trans (mul_le_mul_of_nonneg_left (prodConnection_metric_delta_le hD hΓ z) hF₀)
  have h4 := (hF b).trans (mul_le_mul_of_nonneg_left (prodConnection_le hG hΓ₁ hΓ₂ (z-z₀) z) hF₀)
  have h5 := (hF e).trans (mul_le_mul_of_nonneg_left (prodConnection_le hG hΓ₁ hΓ₂ z₀ (z-z₀)) hF₀)
  unfold prodHess
  rw [hM, hM]
  change |M z z - fderiv ℝ l p (prodConnection h g p z z) -
    (M z₀ z₀ - fderiv ℝ l p (prodConnection h h p z₀ z₀))| ≤ _
  rw [show M z z - fderiv ℝ l p (prodConnection h g p z z) -
      (M z₀ z₀ - fderiv ℝ l p (prodConnection h h p z₀ z₀)) =
      (M z z - M z₀ z₀) -
       (fderiv ℝ l p (prodConnection h g p z z) - fderiv ℝ l p (prodConnection h h p z₀ z₀)) by ring,
    hMdelta, hconnect]
  calc
    _ ≤ (|M (z-z₀) z| + |M z₀ (z-z₀)|) +
      (|fderiv ℝ l p c| + |fderiv ℝ l p b| + |fderiv ℝ l p e|) :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _)
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
    _ ≤ (J * ‖z-z₀‖ * ‖z‖ + J * ‖z₀‖ * ‖z-z₀‖) +
      (F * ((Real.sqrt n * n ^ 2) * D * ‖z‖ ^ 2) +
        F * (n ^ 3 * G * ‖z-z₀‖ * ‖z‖) + F * (n ^ 3 * G * ‖z₀‖ * ‖z-z₀‖)) :=
        add_le_add (add_le_add h1 h2) (add_le_add (add_le_add h3 h4) h5)
    _ = _ := by ring


/-- The actual unequal-metric product Hessian differs from its equal-metric
index term by order r² times the gradient energy. -/
theorem tangential_hessian_error (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ M ≥ (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n,
    C.Bounded K → C.MetricBound C₀ m s → ∀ p ∈ C.Near m s,
    let h := C.h m s 0
    let g := C.h m s 1
    let l := C.ell m s
    let L := l p
    let r := C.r m s p.2
    1 ≤ L → ∀ u : P n → ℝ,
    let U := WithLp.toLp 2 (dxGrad h u p)
    let V := WithLp.toLp 2 (dyGrad h u p)
    let En := gIn h p.1 U U + gIn h p.2 V V
    let Z := tangentialDirection h g l u p
    |L * prodHess h g l p Z.1 Z.2 - L * prodHess h h l p U (-V)| ≤ M * r ^ 2 * En := by
  obtain ⟨A, mA, HA⟩ := ell_coordinate_jets (n := n) K
  obtain ⟨D, hD, mD, HD⟩ := tangential_direction_perturbation (n := n) K C₀
  obtain ⟨Dc, hDc, HDc⟩ := second_connection_entries (n := n) K C₀
  obtain ⟨Λ, B, ρ, CJ, mp, hΛ, _, hρ4, HP⟩ := D4X.near_pack (n := n) K
  obtain ⟨mF, HF⟩ := ell_smooth_germ (n := n) K
  obtain ⟨mS, HS⟩ := energy_scales_small (n := n) K 1 (by norm_num)
  obtain ⟨a, mN, HN⟩ := D4X.ends (n := n) K
  let Gc := Real.sqrt (Lg n K) * |D1.ccΓB n (BG.jetConstant Λ B)|
  have hGc : 0 ≤ Gc := by positivity
  let M₁ : ℝ := 3 * D ^ 2 * |A| * (1 + n ^ 3 * Gc)
  let M₂ : ℝ := 8 * D ^ 2 * |A| * (Real.sqrt n * n ^ 2) * Dc
  refine ⟨M₁ + M₂, by positivity, 2 + mA + mD + mp + mF + mS + mN, ?_⟩
  intro m hm s hs C hC hM p hp
  dsimp only
  intro hL u
  set h := C.h m s 0
  set g := C.h m s 1
  set l := C.ell m s
  set L := l p
  set r := C.r m s p.2
  set β := C.β m s p.2
  set U := WithLp.toLp 2 (dxGrad h u p)
  set V := WithLp.toLp 2 (dyGrad h u p)
  set Z := tangentialDirection h g l u p
  set Z₀ : P n := (U,-V)
  set En := gIn h p.1 U U + gIn h p.2 V V
  have hr : 0 < r := BG.Collar_r_pos C hs.1 p.2
  have hLp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨hβ, -, hscale⟩ := HS m (by omega) s hs C hC p hp
  change 1 ≤ β at hβ
  change L * r * β ^ 2 ≤ 1 at hscale
  have hβ₀ := zero_le_one.trans hβ
  have hβ2 : β ≤ β ^ 2 := by nlinarith [mul_nonneg hβ₀ (sub_nonneg.mpr hβ)]
  have hscl : L * r * β ≤ 1 := (mul_le_mul_of_nonneg_left hβ2 (by positivity)).trans hscale
  obtain ⟨f, hf, hfeq⟩ := HF m (by omega) s hs C hC p hp
  have hl : ContDiffAt ℝ 2 l p :=
    (hf.contDiffAt.of_le (by simp)).congr_of_eventuallyEq hfeq.symm
  have hxy := (HN m (by omega) s hs C hC p hp).1
  have hEn : 0 ≤ En := add_nonneg (hxy U).1 (hxy V).2
  obtain ⟨hzδ, hz₀, hz⟩ := HD m (by omega) s hs C hC hM p hp hL u
  have hF (w : P n) : |fderiv ℝ l p w| ≤ |A| * r⁻¹ * ‖w‖ :=
    (HA m (by omega) s hs C hC p hp 0 w).1.trans (by gcongr; exact le_abs_self _)
  have hJ (v w : P n) : |fderiv ℝ (fun q => fderiv ℝ l q w) p v| ≤
      |A| * (L * r ^ 2)⁻¹ * ‖v‖ * ‖w‖ :=
    (HA m (by omega) s hs C hC p hp v w).2.trans (by gcongr; exact le_abs_self _)
  obtain ⟨_, G, hξρ, _, _, _, _⟩ := HP m (by omega) s hs C hC p hp
  set b := bS K C m s p.2
  let k := kS K C m s p.2
  have hres := isRescale_kS K C m s p.2 G.a_pos.ne' G.b_pos.ne'
  have hΓ (x : E n) (hx : aff p.2 b x ∈ _root_.Metric.ball (0 : E n) 1) (i j v : Fin n) :
      |christoffel h x i j v| ≤ Gc * β := by
    have hkd (i j : Fin n) : DifferentiableAt ℝ (fun y => k y i j) (aff p.2 b x) :=
      ((G.smooth i j).contDiffAt (_root_.Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    rw [christoffel_rescale G.a_pos.ne' hres hkd, abs_mul, abs_of_pos G.b_pos]
    have Hb := (BG.christoffel_bounds Λ B hΛ k G.smooth G.symm
      (fun y hy v => (G.ell y hy v).1) G.jets hx i j v i).1
    calc
      _ ≤ b * |D1.ccΓB n (BG.jetConstant Λ B)| :=
        mul_le_mul_of_nonneg_left (Hb.trans (le_abs_self _)) G.b_pos.le
      _ = _ := by unfold Gc b bS; ring
  have hx : aff p.2 b p.1 ∈ _root_.Metric.ball (0 : E n) 1 := by
    rw [_root_.Metric.mem_ball, dist_zero_right]
    exact hξρ.trans_le (hρ4.trans (by norm_num))
  have hy : aff p.2 b p.2 ∈ _root_.Metric.ball (0 : E n) 1 := by
    rw [aff_self]; exact _root_.Metric.mem_ball_self one_pos
  have hdiff : ∀ i j v, |christoffel g p.2 i j v - christoffel h p.2 i j v| ≤
      Dc * r ^ 2 * (1+β) := HDc m (by omega) s hs C hC hM p.2 hp.1
  have hest := prodHess_perturb_bound hl (by positivity) (mul_nonneg hGc hβ₀)
    (by positivity) hF hJ (hΓ p.1 hx) (hΓ p.2 hy) hdiff Z Z₀
  have hcoef : |A| * (L * r ^ 2)⁻¹ + |A| * r⁻¹ * n ^ 3 * (Gc * β) ≤
      |A| * (L * r ^ 2)⁻¹ * (1 + n ^ 3 * Gc) := by
    calc
      _ = |A| * (L * r ^ 2)⁻¹ *
        (1 + n ^ 3 * Gc * (L * r * β)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_of_le_one_right (show 0 ≤ (n : ℝ) ^ 3 * Gc by positivity) hscl) 1) (by positivity)
  have H₁ : L * ((|A| * (L * r ^ 2)⁻¹ + |A| * r⁻¹ * n ^ 3 * (Gc * β)) *
      ‖Z-Z₀‖ * (‖Z‖ + ‖Z₀‖)) ≤ M₁ * r ^ 2 * En := calc
    _ ≤ L * ((|A| * (L * r ^ 2)⁻¹ * (1 + n ^ 3 * Gc)) *
      (D * r ^ 3 * Real.sqrt En) * ((2 * D * r * Real.sqrt En) + (D * r * Real.sqrt En))) := by
        gcongr
    _ = _ := by
      unfold M₁
      field_simp
      ring_nf
      rw [Real.sq_sqrt hEn]
  have H₂ : L * ((|A| * r⁻¹) * (Real.sqrt n * n ^ 2) * (Dc * r ^ 2 * (1+β)) * ‖Z‖ ^ 2)
      ≤ M₂ * r ^ 2 * En := calc
    _ ≤ L * ((|A| * r⁻¹) * (Real.sqrt n * n ^ 2) * (Dc * r ^ 2 * (2*β)) *
      (2 * D * r * Real.sqrt En) ^ 2) := by
        gcongr
        linarith
    _ = M₂ * (L * r * β) * r ^ 2 * En := by
      unfold M₂
      rw [mul_pow, Real.sq_sqrt hEn]
      field_simp
      ring
    _ ≤ _ := by
      gcongr
      exact (mul_le_of_le_one_right (by positivity) hscl)
  change |L * prodHess h g l p Z.1 Z.2 - L * prodHess h h l p Z₀.1 Z₀.2| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos hLp]
  exact (mul_le_mul_of_nonneg_left hest hLp.le).trans (by
    convert add_le_add H₁ H₂ using 1 <;> ring)


private theorem lap_metric_perturbation_bound {h g : MetricField n} {x : E n} {f : E n → ℝ}
    {D I H C F : ℝ}
    (hD : ∀ i j, |((g x)⁻¹ - (h x)⁻¹) i j| ≤ D)
    (hI : ∀ i j, |(g x)⁻¹ i j| ≤ I)
    (hH : ∀ i j, |hessMat h f x i j| ≤ H)
    (hC : ∀ k i j, |christoffel g x k i j - christoffel h x k i j| ≤ C)
    (hF : ∀ k, |d1 f k x| ≤ F) :
    |lap g f x - lap h f x| ≤ (n : ℝ) ^ 2 * (D * H + I * (n * (C * F))) := by
  have hHdiff (i j : Fin n) : |hessMat g f x i j - hessMat h f x i j| ≤ n * (C * F) := by
    have he : hessMat g f x i j - hessMat h f x i j =
        -(∑ k, (christoffel g x k i j - christoffel h x k i j) * d1 f k x) := by
      unfold hessMat
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [he, abs_neg]
    exact D1.cc_abs_sum_le fun k => D1.cc_abs_mul_le (hC k i j) (hF k)
  rw [lap_eq, lap_eq, ← Finset.sum_sub_distrib]
  calc
    _ ≤ n * (n * (D * H + I * (n * (C * F)))) := by
      apply D1.cc_abs_sum_le
      intro i
      rw [← Finset.sum_sub_distrib]
      apply D1.cc_abs_sum_le
      intro j
      have he : (g x)⁻¹ i j * hessMat g f x i j - (h x)⁻¹ i j * hessMat h f x i j =
          ((g x)⁻¹ - (h x)⁻¹) i j * hessMat h f x i j +
            (g x)⁻¹ i j * (hessMat g f x i j - hessMat h f x i j) := by
        rw [Matrix.sub_apply]; ring
      rw [he]
      exact (abs_add_le _ _).trans
        (add_le_add (D1.cc_abs_mul_le (hD i j) (hH i j)) (D1.cc_abs_mul_le (hI i j) (hHdiff i j)))
    _ = _ := by ring

private theorem d2_right_slice {l : P n → ℝ} {p : P n} (hl : ContDiffAt ℝ 2 l p)
    (i j : Fin n) :
    d2 (fun y => l (p.1,y)) i j p.2 = fderiv ℝ (fun q => PG.ry l q j) p (ey i) := by
  let R : P n → ℝ := fun q => PG.ry l q j
  have hR : DifferentiableAt ℝ R p :=
    ((hl.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hy : Continuous (fun y : E n => (p.1,y)) := by fun_prop
  have he : (fun y => fderiv ℝ (fun z => l (p.1,z)) y (axis j)) =ᶠ[𝓝 p.2]
      fun y => R (p.1,y) := by
    filter_upwards [hy.continuousAt.eventually (hl.eventually (by norm_num))] with y hy
    exact (ry_fderiv_slice (hy.differentiableAt (by norm_num)) j).symm
  unfold d2
  rw [he.fderiv_eq]
  exact congrArg (fun f : E n →L[ℝ] ℝ => f (axis i))
    ((hR.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv)

/-- The right Laplacian of the distance changes by at most order r²/ℓ when
the second product metric is switched. -/
theorem right_laplace_distance_error (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ M ≥ (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n,
    C.Bounded K → C.MetricBound C₀ m s → ∀ p ∈ C.Near m s,
    let h := C.h m s 0
    let g := C.h m s 1
    let l := C.ell m s
    let L := l p
    let r := C.r m s p.2
    1 ≤ L → L * |lap g (fun y => l (p.1,y)) p.2 - lap h (fun y => l (p.1,y)) p.2| ≤ M * r ^ 2 := by
  obtain ⟨A, mA, HA⟩ := ell_coordinate_jets (n := n) K
  obtain ⟨mF, HF⟩ := ell_smooth_germ (n := n) K
  obtain ⟨mS, HS⟩ := energy_scales_small (n := n) K 1 (by norm_num)
  obtain ⟨mR, HR⟩ := radius_small_at_Y (n := n) (δ := 1) (by norm_num)
  obtain ⟨D, hD, HD⟩ := second_connection_entries (n := n) K C₀
  obtain ⟨Cj, Hj⟩ := D1.jet_bound (n := n) K 1 le_rfl
  let I := |D1.ccBK K| + |C₀|
  let Gc := abs (D1.ccΓh n K (abs Cj))
  let M₀ : ℝ := |A| * (1 + n * Gc)
  have hGc : 0 ≤ Gc := by positivity
  have hM₀ : 0 ≤ M₀ := by positivity
  refine ⟨n ^ 2 * (|C₀| * M₀ + 2 * I * n * D * |A|), by positivity,
    2 + mA + mF + mS + mR, ?_⟩
  intro m hm s hs C hC hM p hp
  dsimp only
  intro hL
  set h := C.h m s 0
  set g := C.h m s 1
  set l := C.ell m s
  set L := l p
  set r := C.r m s p.2
  set β := C.β m s p.2
  let d := fun y => l (p.1,y)
  have hr : 0 < r := BG.Collar_r_pos C hs.1 p.2
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hr1 : r ≤ 1 := (HR m (by omega) s hs C p.2 hp.1).le
  obtain ⟨hβ, -, hscale⟩ := HS m (by omega) s hs C hC p hp
  change 1 ≤ β at hβ
  change L * r * β ^ 2 ≤ 1 at hscale
  have hβ₀ := zero_le_one.trans hβ
  have hβ2 : β ≤ β ^ 2 := by nlinarith [mul_nonneg hβ₀ (sub_nonneg.mpr hβ)]
  have hscl : L * r * β ≤ 1 := (mul_le_mul_of_nonneg_left hβ2 (by positivity)).trans hscale
  obtain ⟨f, hf, hfeq⟩ := HF m (by omega) s hs C hC p hp
  have hl : ContDiffAt ℝ 2 l p :=
    (hf.contDiffAt.of_le (by simp)).congr_of_eventuallyEq hfeq.symm
  have hy := hp.1
  rw [C.Y_def] at hy
  have ht : C.t p.2 ≤ 1 / 16 := by
    have hh := (abs_le.mp hy.2.2).2
    unfold Collar.t
    linarith [C.t₀_small]
  have hv (i : Fin n) : |d1 (C.vr m s) i p.2| ≤ |Cj| * β := by
    have H := Hj m (by omega) s hs C hC p.2 hy.1 ht
    rw [pow_one] at H
    exact (D1.cc_abs_d1_le_one _ _ _).trans
      (H.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hβ₀))
  have hcoeff (i j k : Fin n) : |christoffel h p.2 i j k| ≤ Gc * β := by
    have hb := D1.cc_Γh_entry C hC hs.1 hy.1 (by positivity : 0 ≤ |Cj| * β) hv i j k
    have hB (i : Fin n) : 0 ≤ D1.ccBK K :=
      (abs_nonneg _).trans ((D1.cc_collar_jet C hC (C.Ωc_sub hy.1) 0).2.2.1 i i)
    have hB0 := hB i
    have hp : 0 ≤ D1.ccΓB n (D1.ccBK K) := by unfold D1.ccΓB; positivity
    refine hb.trans ?_
    calc
      D1.ccΓh n K (|Cj| * β) ≤ D1.ccΓh n K |Cj| * β := by
        unfold D1.ccΓh
        nlinarith only [mul_nonneg hp (sub_nonneg.mpr hβ)]
      _ ≤ Gc * β := mul_le_mul_of_nonneg_right (le_abs_self _) hβ₀
  have hnorm (i : Fin n) : ‖(ey i : P n)‖ = 1 := by simp [ey, Prod.norm_mk, cubic_norm_axis]
  have hdf (i : Fin n) : |d1 d i p.2| ≤ |A| * r⁻¹ := by
    rw [show d1 d i p.2 = PG.ry l p i from (ry_fderiv_slice (hl.differentiableAt (by norm_num)) i).symm]
    have H := (HA m (by omega) s hs C hC p hp 0 (ey i)).1
    rw [hnorm, mul_one] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hd2 (i j : Fin n) : |d2 d i j p.2| ≤ |A| * (L * r ^ 2)⁻¹ := by
    rw [d2_right_slice hl]
    have H := (HA m (by omega) s hs C hC p hp (ey i) (ey j)).2
    rw [hnorm, hnorm, mul_one, mul_one] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hH (i j : Fin n) : |hessMat h d p.2 i j| ≤ M₀ * (L * r ^ 2)⁻¹ := by
    unfold hessMat
    calc
      _ ≤ |A| * (L * r ^ 2)⁻¹ + n * ((Gc * β) * (|A| * r⁻¹)) :=
        (abs_sub _ _).trans (add_le_add (hd2 i j)
          (D1.cc_abs_sum_le fun k => D1.cc_abs_mul_le (hcoeff k i j) (hdf k)))
      _ = |A| * (L * r ^ 2)⁻¹ * (1 + n * Gc * (L * r * β))  := by field_simp
      _ ≤ _ := by
        unfold M₀
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_of_le_one_right (by positivity : 0 ≤ (n : ℝ) * Gc) hscl) 1)
            (abs_nonneg A)) (by positivity)
  have hΔ (i j : Fin n) : |((C.gam 1 p.2)⁻¹ - (C.gam 0 p.2)⁻¹) i j| ≤ |C₀| * r ^ 2 :=
    (hM p.2 hp.1 i j).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg r))
  have hInv (i j : Fin n) : |((g p.2)⁻¹ - (h p.2)⁻¹) i j| ≤ |C₀| * r ^ 4 := by
    convert D1.cc_D_entry C hC hs.1 hy.1 hΔ i j using 1
    ring
  have hI (i j : Fin n) : |(g p.2)⁻¹ i j| ≤ I * r ^ 2 := by
    have hH := D1.cc_hh_inv_entry C hC (m := m) hs.1 hy.1 i j
    calc
      _ ≤ |((g p.2)⁻¹ - (h p.2)⁻¹) i j| + |(h p.2)⁻¹ i j| := by
        rw [Matrix.sub_apply]
        simpa only [sub_zero] using abs_sub_le ((g p.2)⁻¹ i j) ((h p.2)⁻¹ i j) (0 : ℝ)
      _ ≤ |C₀| * r ^ 4 + r ^ 2 * |D1.ccBK K| :=
        add_le_add (hInv i j) (hH.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg r)))
      _ ≤ I * r ^ 2 := by
        unfold I
        have h4 := mul_le_mul_of_nonneg_right (show r ^ 2 ≤ 1 by nlinarith) (sq_nonneg r)
        nlinarith [mul_le_mul_of_nonneg_left h4 (abs_nonneg C₀)]
  have hΓ := HD m (by omega) s hs C hC hM p.2 hp.1
  have hest := lap_metric_perturbation_bound hInv hI hH hΓ hdf
  refine (mul_le_mul_of_nonneg_left hest hLp.le).trans ?_
  have hb : 1 + β ≤ 2 * β := by linarith
  calc
    _ ≤ L * (n ^ 2 * (|C₀| * r ^ 4 * (M₀ * (L * r ^ 2)⁻¹) +
      (I * r ^ 2) * (n * ((D * r ^ 2 * (2 * β)) * (|A| * r⁻¹))))) := by gcongr
    _ = n ^ 2 * (|C₀| * M₀ + (2 * I * n * D * |A|) * (L * r * β)) * r ^ 2 := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (add_le_add_right
          (mul_le_of_le_one_right (show 0 ≤ (2 : ℝ) * I * n * D * |A| by positivity) hscl) _)
        (sq_nonneg _)) (sq_nonneg _)


private theorem near_diff_geometry (K : ℕ → ℝ) :
    ∃ Λ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n,
    C.Bounded K → ∀ p ∈ C.Near m s,
    let h := C.h m s 0
    let r := C.r m s p.2
    p.1 ∈ C.Ωc ∧ p.2 ∈ C.Ωc ∧
      ∀ v : E n, gIn h p.1 v v ≤ (r ^ 2)⁻¹ * Λ * ‖v‖ ^ 2 ∧
        gIn h p.2 v v ≤ (r ^ 2)⁻¹ * Λ * ‖v‖ ^ 2 := by
  obtain ⟨Λ, B, ρ, CJ, m₀, hΛ, _, hρ4, H⟩ := D4X.near_pack (n := n) K
  refine ⟨Λ, hΛ, m₀, fun m hm s hs C hC p hp => ?_⟩
  obtain ⟨_, G, hξρ, _, _, _, _⟩ := H m hm s hs C hC p hp
  set b := bS K C m s p.2
  set ξ := aff p.2 b p.1
  have hξ : ξ ∈ _root_.Metric.ball (0 : E n) 1 := by
    rw [_root_.Metric.mem_ball, dist_zero_right]
    exact hξρ.trans_le (hρ4.trans (by norm_num))
  have h0 : aff p.2 b p.2 ∈ _root_.Metric.ball (0 : E n) 1 := by
    rw [aff_self]; exact _root_.Metric.mem_ball_self one_pos
  have hx : p.1 ∈ C.Ωc := by
    have hx := G.sub hξ
    change p.2 + b⁻¹ • ξ ∈ C.Ωc at hx
    rwa [show p.2 + b⁻¹ • ξ = p.1 by
      dsimp [ξ]; unfold aff
      rw [smul_smul, inv_mul_cancel₀ G.b_pos.ne', one_smul]
      abel] at hx
  have hy := hp.1
  rw [C.Y_def] at hy
  have hr := isRescale_kS K C m s p.2 G.a_pos.ne' G.b_pos.ne'
  exact ⟨hx, hy.1, fun v => ⟨rescale_upper_ell hr (fun w => (G.ell ξ hξ w).2) v,
    rescale_upper_ell hr (fun w => (G.ell _ h0 w).2) v⟩⟩

private theorem fderiv_split {u : P n → ℝ} {p : P n} (hu : DifferentiableAt ℝ u p) (w : P n) :
    fderiv ℝ u p w =
      fderiv ℝ (fun x => u (x,p.2)) p.1 w.1 + fderiv ℝ (fun y => u (p.1,y)) p.2 w.2 :=
  fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hu w

private theorem derivative_energy_bound {h : MetricField n} {p : P n} {u : P n → ℝ}
    (hu : DifferentiableAt ℝ u p) (hx : (h p.1).PosDef) (hy : (h p.2).PosDef)
    {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (hell : ∀ v : E n, gIn h p.1 v v ≤ (r^2)⁻¹ * Λ * ‖v‖^2 ∧
        gIn h p.2 v v ≤ (r^2)⁻¹ * Λ * ‖v‖^2) :
    let U := WithLp.toLp 2 (dxGrad h u p)
    let V := WithLp.toLp 2 (dyGrad h u p)
    let En := gIn h p.1 U U + gIn h p.2 V V
    ∀ w, |fderiv ℝ u p w| ≤ (2 * Real.sqrt Λ) * r⁻¹ * Real.sqrt En * ‖w‖ := by
  dsimp only
  set U := WithLp.toLp 2 (dxGrad h u p)
  set V := WithLp.toLp 2 (dyGrad h u p)
  set P := gIn h p.1 U U
  set Q := gIn h p.2 V V
  have hP : 0 ≤ P := by simpa [P, gIn, PG.gInner_eq] using hx.posSemidef.re_dotProduct_nonneg U.ofLp
  have hQ : 0 ≤ Q := by simpa [Q, gIn, PG.gInner_eq] using hy.posSemidef.re_dotProduct_nonneg V.ofLp
  intro w
  have hd {x : E n} {f : E n → ℝ} (hp : (h x).PosDef) {B : ℝ}
      (hB : B = gInner h x (gradVec h f x) (gradVec h f x))
      (hB₀ : 0 ≤ B) (hBPQ : B ≤ P + Q)
      (v : E n) (hv : gIn h x v v ≤ (r ^ 2)⁻¹ * Λ * ‖v‖ ^ 2) (hvw : ‖v‖ ≤ ‖w‖) :
      |fderiv ℝ f x v| ≤ Real.sqrt Λ * r⁻¹ * Real.sqrt (P+Q) * ‖w‖ := by
    have h := BG.sq_fderiv_le h f x hp v
    rw [← hB] at h
    have H := Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_left hv hB₀))
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hB₀, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hr.le,
      Real.sqrt_sq (norm_nonneg _)] at H
    calc
      _ ≤ _ := H
      _ = Real.sqrt Λ * r⁻¹ * Real.sqrt B * ‖v‖ := by ring
      _ ≤ _ := by gcongr
  rw [fderiv_split hu]
  have HL := hd hx (f := fun x => u (x,p.2)) (B := P) rfl hP
    (le_add_of_nonneg_right hQ) w.1 (hell w.1).1 (norm_fst_le w)
  have HR := hd hy (f := fun y => u (p.1,y)) (B := Q) rfl hQ
    (le_add_of_nonneg_left hP) w.2 (hell w.2).2 (norm_snd_le w)
  exact (abs_add_le _ _).trans ((add_le_add HL HR).trans_eq (by ring))

private theorem equal_direction_energy (h : MetricField n) {p : P n} {u : P n → ℝ}
    (hu : DifferentiableAt ℝ u p) (hx : (h p.1).PosDef) (hy : (h p.2).PosDef) :
    let U := WithLp.toLp 2 (dxGrad h u p)
    let V := WithLp.toLp 2 (dyGrad h u p)
    fderiv ℝ u p (U,-V) = gIn h p.1 U U - gIn h p.2 V V := by
  dsimp only
  rw [fderiv_split hu, map_neg, fderiv_eq_pair_grad hx, fderiv_eq_pair_grad hy]
  rfl

/-- Kinetic contraction with the actual mixed metrics. -/
theorem tangential_kinetic_error (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ A > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n,
    C.Bounded K → C.MetricBound C₀ m s → ∀ p ∈ C.Near m s,
    let h := C.h m s 0
    let g := C.h m s 1
    let l := C.ell m s
    let r := C.r m s p.2
    1 ≤ l p → ∀ u : P n → ℝ, DifferentiableAt ℝ u p →
    let U := WithLp.toLp 2 (dxGrad h u p)
    let V := WithLp.toLp 2 (dyGrad h u p)
    let P := gIn h p.1 U U
    let Q := gIn h p.2 V V
    let K := fderiv ℝ u p (tangentialDirection h g l u p)
    |K - (P-Q)| ≤ A * r ^ 2 * (P+Q) ∧ |K| ≤ 2 * A * (P+Q) := by
  obtain ⟨Λ, hΛ, mG, HG⟩ := near_diff_geometry (n := n) K
  obtain ⟨D, hD, mD, HD⟩ := tangential_direction_perturbation (n := n) K C₀
  obtain ⟨a, mE, HE⟩ := D4X.ends (n := n) K
  refine ⟨2 * Real.sqrt Λ * D, by positivity, mG + mD + mE, ?_⟩
  intro m hm s hs C hC hM p hp
  dsimp only
  intro hL u hu
  set h := C.h m s 0
  set g := C.h m s 1
  set l := C.ell m s
  set r := C.r m s p.2
  set U := WithLp.toLp 2 (dxGrad h u p)
  set V := WithLp.toLp 2 (dyGrad h u p)
  set En := gIn h p.1 U U + gIn h p.2 V V
  set Z := tangentialDirection h g l u p
  set Z₀ : P n := (U,-V)
  obtain ⟨hx,hy,hell⟩ := HG m (by omega) s hs C hC p hp
  have hpx := h_posDef_at C (m := m) hs.1 (C.Ωc_sub hx) 0
  have hpy := h_posDef_at C (m := m) hs.1 (C.Ωc_sub hy) 0
  have hr : 0 < r := BG.Collar_r_pos C hs.1 p.2
  have hN := (HE m (by omega) s hs C hC p hp).1
  have hEn : 0 ≤ En := add_nonneg (hN U).1 (hN V).2
  obtain ⟨hδ, -, hZ⟩ := HD m (by omega) s hs C hC hM p hp hL u
  have hdu := derivative_energy_bound hu hpx hpy hr hΛ hell
  constructor
  · rw [← equal_direction_energy h hu hpx hpy, ← map_sub]
    calc
      _ ≤ (2 * Real.sqrt Λ) * r⁻¹ * Real.sqrt En * (D * r ^ 3 * Real.sqrt En) :=
        (hdu (Z-Z₀)).trans (mul_le_mul_of_nonneg_left hδ (by positivity))
      _ = _ := by
        rw [show (2 * Real.sqrt Λ) * r⁻¹ * Real.sqrt En * (D * r ^ 3 * Real.sqrt En) =
          (2 * Real.sqrt Λ * D) * r ^ 2 * (Real.sqrt En) ^ 2 by field_simp]
        rw [Real.sq_sqrt hEn]
  · calc
      _ ≤ (2 * Real.sqrt Λ) * r⁻¹ * Real.sqrt En * (2 * D * r * Real.sqrt En) :=
        (hdu Z).trans (mul_le_mul_of_nonneg_left hZ (by positivity))
      _ = _ := by
        rw [show (2 * Real.sqrt Λ) * r⁻¹ * Real.sqrt En * (2 * D * r * Real.sqrt En) =
          2 * (2 * Real.sqrt Λ * D) * (Real.sqrt En) ^ 2 by field_simp]
        rw [Real.sq_sqrt hEn]


private theorem coordDot_dx_eq_left_deriv {h : MetricField n} {p : P n} {α l : P n → ℝ}
    (hα : DifferentiableAt ℝ α p) :
    coordDot (fun i => d1 (fun x => α (x,p.2)) i p.1) (dxGrad h l p) =
      fderiv ℝ α p (WithLp.toLp 2 (dxGrad h l p),0) := by
  have hfr : fderiv ℝ (fun x => α (x,p.2)) p.1 (WithLp.toLp 2 (dxGrad h l p)) =
      fderiv ℝ α p (WithLp.toLp 2 (dxGrad h l p), 0) :=
    congrArg (fun F : E n →L[ℝ] ℝ => F (WithLp.toLp 2 (dxGrad h l p)))
      (hα.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
  rw [← hfr, D1.cc_fderiv_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Control the divergence of the unequal-metric distance multiplier, and
the lower-order terms coming from the derivatives of its coefficient. -/
theorem tangential_divergence_and_coefficient_error (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ M ≥ (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n,
    C.Bounded K → C.MetricBound C₀ m s → ∀ p ∈ C.Near m s,
    let h := C.h m s 0
    let g := C.h m s 1
    let l := C.ell m s
    let L := l p
    let r := C.r m s p.2
    let α := tangentialAlpha g l
    let X := energyFlux (tangentialA h g l) (l ∘ (PU.pe n).symm)
    let Eₓ := WithLp.toLp 2 (dxGrad h l p)
    let d := L * covDiv (blockMetric h g) X (PU.pe n p)
    let d₀ := L * (lap h (fun x => l (x,p.2)) p.1 - lap h (fun y => l (p.1,y)) p.2)
    1 ≤ L → |d-d₀| ≤ M * r ^ 2 ∧ |d₀| ≤ M ∧
      ∀ u : P n → ℝ,
      let U := WithLp.toLp 2 (dxGrad h u p)
      let V := WithLp.toLp 2 (dyGrad h u p)
      let P := gIn h p.1 U U
      let Q := gIn h p.2 V V
      let R := 2 * fderiv ℝ α p (tangentialDirection h g l u p) * gIn h p.1 Eₓ U -
        fderiv ℝ α p (tangentialDirection h g l l p) * P
      L * |R| ≤ M * r ^ 2 * (P+Q) := by
  obtain ⟨A, hA, mA, HA⟩ := tangentialAlpha_collar_jets (n := n) K C₀
  obtain ⟨D, hD, mD, HD⟩ := tangential_direction_perturbation (n := n) K C₀
  obtain ⟨J, hJ, mJ, HJ⟩ := right_laplace_distance_error (n := n) K C₀
  obtain ⟨a, mE, HE⟩ := D4X.ends (n := n) K
  obtain ⟨Λ, hΛ, mG, HG⟩ := near_diff_geometry (n := n) K
  obtain ⟨mF, HF⟩ := ell_smooth_germ (n := n) K
  obtain ⟨mS, HS⟩ := energy_scales_small (n := n) K 1 (by norm_num)
  let B := (n : ℝ) * |a| * (Real.sqrt (Lg n K)) ^ 2
  have hB : 0 ≤ B := by positivity
  let B₁ := A * (|(n : ℝ) - 1| + B) + J + A * D * Real.sqrt 2
  let B₂ := 2 * B
  let B₃ := 4 * A * D + 2 * A * D * Real.sqrt 2
  have hB₁ : 0 ≤ B₁ := by positivity
  have hB₂ : 0 ≤ B₂ := by positivity
  have hB₃ : 0 ≤ B₃ := by positivity
  refine ⟨B₁+B₂+B₃, by positivity, mA + mD + mJ + mE + mG + mF + mS, ?_⟩
  intro m hm s hs C hC hM p hp
  dsimp only
  intro hL
  set h := C.h m s 0
  set g := C.h m s 1
  set l := C.ell m s
  set L := l p
  set r := C.r m s p.2
  set β := C.β m s p.2
  set α := tangentialAlpha g l
  set X := energyFlux (tangentialA h g l) (l ∘ (PU.pe n).symm)
  set Eₓ := WithLp.toLp 2 (dxGrad h l p)
  set Eᵧ := WithLp.toLp 2 (dyGrad h l p)
  set Xl := lap h (fun x => l (x,p.2)) p.1
  set Yl := lap h (fun y => l (p.1,y)) p.2
  set Yg := lap g (fun y => l (p.1,y)) p.2
  have hr : 0 < r := BG.Collar_r_pos C hs.1 p.2
  have hLp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨hβ, -, hsc⟩ := HS m (by omega) s hs C hC p hp
  change 1 ≤ β at hβ
  change L * r * β ^ 2 ≤ 1 at hsc
  have hβ₀ := zero_le_one.trans hβ
  have hβ2 : β ≤ β ^ 2 := by nlinarith [mul_nonneg hβ₀ (sub_nonneg.mpr hβ)]
  have hscl : L * r * β ≤ 1 := (mul_le_mul_of_nonneg_left hβ2 (by positivity)).trans hsc
  obtain ⟨hn, ⟨heikx, -, hx⟩, heiky, -, hy⟩ := HE m (by omega) s hs C hC p hp
  change gIn h p.1 Eₓ Eₓ = 1 at heikx
  change gIn h p.2 Eᵧ Eᵧ = 1 at heiky
  have hend (W : ℝ) (hW : |W - (n - 1) / L| ≤ n * a * (r * bS K C m s p.2) ^ 2 * L) :
      |L * W - (n - 1)| ≤ B := by
    rw [← show L * (W - (n - 1) / L) = L * W - (n - 1) by field_simp,
      abs_mul, abs_of_pos hLp]
    calc
      _ ≤ L * (n * a * (r * bS K C m s p.2) ^ 2 * L) :=
        mul_le_mul_of_nonneg_left hW hLp.le
      _ ≤ L * (n * |a| * (r * bS K C m s p.2) ^ 2 * L) := by gcongr; exact le_abs_self _
      _ = B * (L * r * β) ^ 2 := by unfold B bS; ring
      _ ≤ B * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscl 2) hB
      _ = B := by rw [one_pow, mul_one]
  have hX := hend Xl hx
  have hY := hend Yl hy
  have hXabs : |L * Xl| ≤ |(n : ℝ)-1| + B := calc
    _ ≤ |L * Xl - (n-1)| + |(n : ℝ)-1| := by simpa only [sub_zero] using abs_sub_le (L*Xl) (n-1) 0
    _ ≤ _ := by linarith
  have hd₀ : |L * (Xl-Yl)| ≤ B₂ := by
    rw [show L * (Xl-Yl) = (L * Xl - (n-1)) - (L * Yl - (n-1)) by ring]
    exact (abs_sub _ _).trans ((add_le_add hX hY).trans_eq (by unfold B₂; ring))
  obtain ⟨hx,hy,-⟩ := HG m (by omega) s hs C hC p hp
  have hpx := h_posDef_at C (m := m) hs.1 (C.Ωc_sub hx) 0
  have hpy := h_posDef_at C (m := m) hs.1 (C.Ωc_sub hy) 1
  have hxd := h_entry_differentiableAt C hC (m := m) hs.1 hx 0
  have hyd := h_entry_differentiableAt C hC (m := m) hs.1 hy 1
  obtain ⟨f, hf, hfeq⟩ := HF m (by omega) s hs C hC p hp
  have hl : ContDiffAt ℝ 2 l p :=
    (hf.contDiffAt.of_le (by simp)).congr_of_eventuallyEq hfeq.symm
  obtain ⟨hαv, hαd⟩ := HA m (by omega) s hs C hC hM p hp hL
  change |α p - 1| ≤ A * r ^ 2 at hαv
  have hαdiff := tangentialAlpha_differentiableAt hyd hpy.det_pos.ne' hl
  have hdiv := covDiv_tangentialA (g₁ := h) (g₂ := g) hpx.det_pos hpy.det_pos
    (h_symm_eventually C hs.1 hx 0) (h_symm_eventually C hs.1 hy 1) hxd hyd hl hl
  rw [coordDot_dx_eq_left_deriv hαdiff] at hdiv
  have hnE : ‖(Eₓ, -Eᵧ)‖ ≤ D * r * Real.sqrt 2 := by
    have H := (HD m (by omega) s hs C hC hM p hp hL l).2.1
    simpa only [heikx, heiky, one_add_one_eq_two, Eₓ, Eᵧ, h, l, r] using H
  have hnZ : ‖tangentialDirection h g l l p‖ ≤ 2 * D * r * Real.sqrt 2 := by
    have H := (HD m (by omega) s hs C hC hM p hp hL l).2.2
    simpa only [heikx, heiky, one_add_one_eq_two, Eₓ, Eᵧ, h, l, r] using H
  have hnEx : ‖(Eₓ, (0 : E n))‖ ≤ D * r * Real.sqrt 2 := by
    simpa only [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_neg] using
      (show ‖(Eₓ, (0 : E n))‖ ≤ ‖(Eₓ, -Eᵧ)‖ from by
        rw [Prod.norm_mk, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
        exact le_max_left _ _) |>.trans hnE
  have hdXα : |L * fderiv ℝ α p (Eₓ, 0)| ≤ A * D * Real.sqrt 2 * r ^ 2 := calc
    _ = L * |fderiv ℝ α p (Eₓ, 0)| := by rw [abs_mul, abs_of_pos hLp]
    _ ≤ L * (A * (r / L) * (D * r * Real.sqrt 2)) :=
      mul_le_mul_of_nonneg_left ((hαd (Eₓ,0)).trans (mul_le_mul_of_nonneg_left hnEx (by positivity))) hLp.le
    _ = _ := by field_simp
  have hΔ := HJ m (by omega) s hs C hC hM p hp hL
  have hDiv : |L * covDiv (blockMetric h g) X (PU.pe n p) - L * (Xl-Yl)| ≤ B₁ * r ^ 2 := by
    change |L * covDiv (blockMetric h g) (energyFlux (tangentialA h g l) (l ∘ (PU.pe n).symm)) (PU.pe n p) -
      L * (Xl-Yl)| ≤ _
    rw [hdiv]
    change |L * (α p * Xl - Yg + fderiv ℝ α p (Eₓ,0)) - L * (Xl-Yl)| ≤ _
    rw [show L * (α p * Xl - Yg + fderiv ℝ α p (Eₓ,0)) - L * (Xl-Yl) =
      (α p - 1) * (L * Xl) - L * (Yg - Yl) + L * fderiv ℝ α p (Eₓ,0) by ring]
    calc
      _ ≤ |(α p - 1) * (L * Xl)| + |L * (Yg-Yl)| + |L * fderiv ℝ α p (Eₓ,0)| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ (A * r ^ 2) * (|(n : ℝ) - 1|+B) + J * r ^ 2 + A * D * Real.sqrt 2 * r ^ 2 := by
        rw [abs_mul ((α p - 1)), abs_mul L (Yg-Yl), abs_of_pos hLp]
        exact add_le_add (add_le_add (mul_le_mul hαv hXabs (abs_nonneg _) (by positivity)) hΔ) hdXα
      _ = _ := by unfold B₁; ring
  refine ⟨hDiv.trans (by gcongr; linarith), hd₀.trans (by linarith), ?_⟩
  intro u
  set U := WithLp.toLp 2 (dxGrad h u p)
  set V := WithLp.toLp 2 (dyGrad h u p)
  set P := gIn h p.1 U U
  set Q := gIn h p.2 V V
  set En := P+Q
  have hP : 0 ≤ P := (hn U).1
  have hQ : 0 ≤ Q := (hn V).2
  have hEn : 0 ≤ En := add_nonneg hP hQ
  have hLx : |gIn h p.1 Eₓ U| ≤ Real.sqrt En := by
    have H := BG.sq_fderiv_le h (fun x => l (x,p.2)) p.1 hpx U
    rw [fderiv_eq_pair_grad hpx] at H
    change gIn h p.1 U Eₓ ^ 2 ≤ gIn h p.1 Eₓ Eₓ * P at H
    rw [D1.cc_gIn_symm h p.1 hpx.isHermitian U Eₓ] at H
    change gIn h p.1 Eₓ U ^ 2 ≤ gIn h p.1 Eₓ Eₓ * P at H
    rw [heikx, one_mul] at H
    exact (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt H : |gIn h p.1 Eₓ U| ≤ Real.sqrt P)
      |>.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right hQ))
  set F := tangentialDirection h g l u p
  set Z := tangentialDirection h g l l p
  have hNF : ‖F‖ ≤ 2 * D * r * Real.sqrt En := (HD m (by omega) s hs C hC hM p hp hL u).2.2
  have hαF := (hαd F).trans (mul_le_mul_of_nonneg_left hNF (by positivity : 0 ≤ A * (r/L)))
  have hαZ := (hαd Z).trans (mul_le_mul_of_nonneg_left hnZ (by positivity : 0 ≤ A * (r/L)))
  change L * |2 * fderiv ℝ α p F * gIn h p.1 Eₓ U - fderiv ℝ α p Z * P| ≤ _
  calc
    _ ≤ L * (2 * |fderiv ℝ α p F| * |gIn h p.1 Eₓ U| + |fderiv ℝ α p Z| * P) := by
      apply mul_le_mul_of_nonneg_left _ hLp.le
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hP, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    _ ≤ L * (2 * (A * (r/L) * (2 * D * r * Real.sqrt En)) * Real.sqrt En +
      (A * (r/L) * (2 * D * r * Real.sqrt 2)) * En) := by
        gcongr
        exact le_add_of_nonneg_right hQ
    _ = B₃ * r ^ 2 * En := by
      unfold B₃
      field_simp
      ring_nf
      rw [Real.sq_sqrt hEn]
      ring
    _ ≤ _ := by gcongr; linarith


/-- The three pointwise estimates for the actual unequal-metric tangential
current. The coercive term uses the equal-metric distance Hessian and
longitudinal derivative, with the natural dimensionless collar weight. -/
theorem tangential_metric_errors (K : ℕ → ℝ) (C₀ k : ℝ) (hk : 1 < k) :
    ∃ c > (0 : ℝ), ∃ M > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K → C.MetricBound C₀ m s →
    ∀ p ∈ C.Near m s,
    let h := C.h m s 0
    let g := C.h m s 1
    let l := C.ell m s
    let L := l p
    let r := C.r m s p.2
    let β := C.β m s p.2
    let η₂ := L ^ 2 * r ^ 2 * β
    1 ≤ L → ∀ u : P n → ℝ, ContDiffAt ℝ 2 u p →
    let U := WithLp.toLp 2 (dxGrad h u p)
    let V := WithLp.toLp 2 (dyGrad h u p)
    let P := gIn h p.1 U U
    let Q := gIn h p.2 V V
    let S := (fderiv ℝ l p (U,-V)) ^ 2 + L * prodHess h h l p U (-V)
    let X := energyFlux (tangentialA h g l) (l ∘ (PU.pe n).symm) (PU.pe n p)
    let Pu := covDiv (blockMetric h g) (energyFlux (tangentialA h g l) (u ∘ (PU.pe n).symm))
      (PU.pe n p)
    c * S ≤ tangentialBulk k h g l u p + ε * (S + η₂ * (P+Q)) ∧
    (coordDot X (fun i => d1 (u ∘ (PU.pe n).symm) i (PU.pe n p))) ^ 2
      ≤ M * (S + η₂ * (P+Q)) ∧
    Pu ^ 2 ≤ M * ((lap h (fun x => u (x,p.2)) p.1) ^ 2 + (lap g (fun y => u (p.1,y)) p.2) ^ 2)
      + ε * r ^ 2 * β * P := by
  obtain ⟨B, hB, mB, HB⟩ := tangential_divergence_and_coefficient_error (n := n) K C₀
  obtain ⟨A, hA, mA, HA⟩ := tangential_kinetic_error (n := n) K C₀
  obtain ⟨J, hJ, mJ, HJ⟩ := tangential_hessian_error (n := n) K C₀
  obtain ⟨M, hM, HM⟩ := tangential_divergence_small (n := n) K C₀
  obtain ⟨d, hd, mI, HI⟩ := equal_metric_index_control (n := n) K
  obtain ⟨a, mE, HE⟩ := D4X.ends (n := n) K
  obtain ⟨Λ, hΛ, mG, HG⟩ := near_diff_geometry (n := n) K
  obtain ⟨mF, HF⟩ := ell_smooth_germ (n := n) K
  let c : ℝ := min (k-1) 2
  have hc : 0 < c := lt_min (sub_pos.mpr hk) (by norm_num)
  let Err : ℝ := 1 + (2 * (k-1) + 2 * J + 3 * A * B + B)
  have hErr : 0 < Err := by positivity
  refine ⟨c, hc, max M 2, (hM.trans_le (le_max_left _ _)), fun ε hε => ?_⟩
  let δ : ℝ := min 1 (ε / Err)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδerr : δ * Err ≤ ε := (le_div_iff₀ hErr).mp (min_le_right _ _)
  obtain ⟨mT, HT⟩ := transport_direction_error (n := n) K C₀ δ hδ
  obtain ⟨mD, HD⟩ := equal_metric_divergence_small (n := n) K δ hδ
  obtain ⟨mS, HS⟩ := energy_scales_small (n := n) K δ hδ
  obtain ⟨mM, HM⟩ := HM ε hε
  refine ⟨mB + mA + mJ + mT + mD + mI + mE + mG + mF + mS + mM, ?_⟩
  intro m hm s hs C hC hMB p hp
  dsimp only
  intro hL u hu
  set h := C.h m s 0
  set g := C.h m s 1
  set l := C.ell m s
  set L := l p
  set r := C.r m s p.2
  set β := C.β m s p.2
  set η₂ := L ^ 2 * r ^ 2 * β
  set U := WithLp.toLp 2 (dxGrad h u p)
  set V := WithLp.toLp 2 (dyGrad h u p)
  set P := gIn h p.1 U U
  set Q := gIn h p.2 V V
  set En := P+Q
  set F := tangentialDirection h g l u p
  set v := fderiv ℝ l p F
  set v₀ := fderiv ℝ l p (U,-V)
  set H := L * prodHess h g l p F.1 F.2
  set H₀ := L * prodHess h h l p U (-V)
  set S := v₀ ^ 2 + H₀
  set bulk := tangentialBulk k h g l u p
  have hr : 0 < r := BG.Collar_r_pos C hs.1 p.2
  have hLp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨hβ, hβinv, hsc⟩ := HS m (by omega) s hs C hC p hp
  change 1 ≤ β at hβ
  change β⁻¹ ≤ δ at hβinv
  change L * r * β ^ 2 ≤ δ at hsc
  have hβp := zero_lt_one.trans_le hβ
  have hβpow : β ≤ (β ^ 2) ^ 2 := by
    have hb2 : β ≤ β ^ 2 := by nlinarith [mul_nonneg hβp.le (sub_nonneg.mpr hβ)]
    exact hb2.trans (by nlinarith [mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hβ)])
  have hη1 : η₂ ≤ 1 := calc
    _ ≤ (L * r * β ^ 2) ^ 2 := by
      dsimp only [η₂]
      linear_combination (L ^ 2 * r ^ 2) * hβpow
    _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) (hsc.trans hδ1) 2
    _ = 1 := one_pow _
  have hη0 : 0 ≤ η₂ := by positivity
  have hweight : r ^ 2 ≤ δ * η₂ := calc
    _ ≤ L ^ 2 * r ^ 2 := by
      have hL2 : 1 ≤ L ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hL 2
      exact le_mul_of_one_le_left (sq_nonneg _) hL2
    _ = β⁻¹ * η₂ := by unfold η₂; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hβinv hη0
  obtain ⟨hx,hy,-⟩ := HG m (by omega) s hs C hC p hp
  have hpx := h_posDef_at C (m := m) hs.1 (C.Ωc_sub hx) 0
  have hpy := h_posDef_at C (m := m) hs.1 (C.Ωc_sub hy) 0
  have hpg := h_posDef_at C (m := m) hs.1 (C.Ωc_sub hy) 1
  have hxd := h_entry_differentiableAt C hC (m := m) hs.1 hx 0
  have hyd := h_entry_differentiableAt C hC (m := m) hs.1 hy 1
  obtain ⟨f, hf, hfeq⟩ := HF m (by omega) s hs C hC p hp
  have hl : ContDiffAt ℝ 2 l p :=
    (hf.contDiffAt.of_le (by simp)).congr_of_eventuallyEq hfeq.symm
  have hl' := hl.differentiableAt (by norm_num)
  have hu' := hu.differentiableAt (by norm_num)
  have hX₀ : v₀ = gIn h p.1 U (WithLp.toLp 2 (dxGrad h l p)) -
      gIn h p.2 (-V) (-WithLp.toLp 2 (dyGrad h l p)) := by
    unfold v₀
    rw [fderiv_split hl', fderiv_eq_pair_grad hpx, fderiv_eq_pair_grad hpy,
      gIn_neg_right, sub_neg_eq_add]
    rfl
  have hn := (HE m (by omega) s hs C hC p hp).1
  have hP : 0 ≤ P := (hn U).1
  have hQ : 0 ≤ Q := (hn V).2
  have hEn : 0 ≤ En := add_nonneg hP hQ
  have hv0 : 0 ≤ H₀ := (HI m (by omega) s hs C hC p hp hη1 U (-V)).1
  have hS : 0 ≤ S := add_nonneg (sq_nonneg _) hv0
  have hT : (v-v₀) ^ 2 ≤ δ * η₂ * En := HT m (by omega) s hs C hC hMB p hp hL u
  have hvlo : v₀ ^ 2 ≤ 2 * v ^ 2 + 2 * (δ * η₂ * En) := by
    nlinarith only [hT, sq_nonneg (v + (v-v₀))]
  have hvup : v ^ 2 ≤ 2 * (S + η₂ * En) := by
    have hδle : δ * η₂ * En ≤ η₂ * En := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg hη0 hEn) hδ1
    nlinarith only [hT, hδle, hv0, sq_nonneg (v₀ - (v-v₀)), (show S = v₀^2 + H₀ from rfl)]
  have hH : |H-H₀| ≤ J * r ^ 2 * En := HJ m (by omega) s hs C hC hMB p hp hL u
  have hHlo : H₀ ≤ H + J * r ^ 2 * En := by linarith [(neg_abs_le (H-H₀)).trans' (neg_le_neg hH)]
  set d₀ := L * (lap h (fun x => l (x,p.2)) p.1 - lap h (fun y => l (p.1,y)) p.2)
  set d₁ := L * covDiv (blockMetric h g) (energyFlux (tangentialA h g l)
      (l ∘ (PU.pe n).symm)) (PU.pe n p)
  set K₁ := fderiv ℝ u p F
  let R := 2 * fderiv ℝ (tangentialAlpha g l) p F * gIn h p.1 (WithLp.toLp 2 (dxGrad h l p)) U -
    fderiv ℝ (tangentialAlpha g l) p (tangentialDirection h g l l p) * P
  obtain ⟨hdd, hd₀, hR⟩ := HB m (by omega) s hs C hC hMB p hp hL
  have hR : L * |R| ≤ B * r ^ 2 * En := hR u
  obtain ⟨hKδ, hK⟩ := HA m (by omega) s hs C hC hMB p hp hL u hu'
  have hD₀ : |d₀ * (P-Q)| ≤ δ * (S + η₂ * En) := by
    have h := HD m (by omega) s hs C hC p hp hL U (-V)
    simpa only [hX₀, gIn_neg_left, gIn_neg_right, neg_neg, P, Q, S, v₀, d₀, En, H₀] using h
  have hD₁ : |d₁ * K₁| ≤ δ * (S + η₂ * En) + 3 * A * B * r ^ 2 * En := calc
    _ = |d₀ * (P-Q) + (d₁-d₀) * K₁ + d₀ * (K₁ - (P-Q))| := by congr 1; ring
    _ ≤ |d₀ * (P-Q)| + |(d₁-d₀) * K₁| + |d₀ * (K₁ - (P-Q))| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ δ * (S + η₂ * En) + (B * r ^ 2) * (2 * A * En) + B * (A * r ^ 2 * En) := by
      rw [abs_mul (d₁-d₀), abs_mul d₀ (K₁ - (P-Q))]
      exact add_le_add (add_le_add hD₀ (mul_le_mul hdd hK (abs_nonneg _) (by positivity)))
        (mul_le_mul hd₀ hKδ (abs_nonneg _) hB)
    _ = _ := by ring
  have hbulk : bulk = 2 * (k-1) * v ^ 2 + 2 * H - d₁ * K₁ + L * R :=
    tangentialBulk_reduced k h g hpx hpg (h_symm_eventually C hs.1 hx 0)
      (h_symm_eventually C hs.1 hy 1) hxd hyd hl hu'
  have hlo : c * S ≤ bulk + ε * (S + η₂ * En) := by
    have hcv : c * v₀^2 ≤ (k-1) * v₀^2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hcH : c * H₀ ≤ 2 * H₀ := mul_le_mul_of_nonneg_right (min_le_right _ _) hv0
    have hva : (k-1) * v₀ ^ 2 ≤ (k-1) * (2 * v ^ 2 + 2 * (δ * η₂ * En)) :=
      mul_le_mul_of_nonneg_left hvlo (sub_nonneg.mpr hk.le)
    have hRa : -(B * r ^ 2 * En) ≤ L * R := by
      have hh := mul_le_mul_of_nonneg_left (neg_abs_le R) hLp.le
      linarith only [hh, hR]
    have hDa := (le_abs_self (d₁*K₁)).trans hD₁
    have hErrA : (2*J + 3*A*B + B) * (r ^ 2 * En) ≤
        (2*J + 3*A*B+B) * (δ * η₂ * En) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hweight hEn) (by positivity)
    have hWt : (2 * (k-1) + 2*J + 3*A*B + B) * (δ * η₂ * En) ≤
        (Err-1) * (δ * (S + η₂ * En)) := by
      rw [show Err-1 = 2*(k-1) + 2*J + 3*A*B+B by unfold Err; ring, mul_assoc δ η₂ En]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hS) hδ.le) (by positivity)
    have hAbs : Err * (δ * (S + η₂ * En)) ≤ ε * (S + η₂ * En) := by
      rw [← mul_assoc, mul_comm Err δ]
      exact mul_le_mul_of_nonneg_right hδerr (add_nonneg hS (mul_nonneg hη0 hEn))
    nlinarith only [hbulk, hcv, hcH, hva, hRa, hDa, hHlo, hErrA, hWt, hAbs,
      (show S = v₀^2 + H₀ from rfl)]
  refine ⟨hlo, ?_, ?_⟩
  · rw [tangential_transport_eq h g hpx.isHermitian hpg.isHermitian hl' hu']
    exact hvup.trans (mul_le_mul_of_nonneg_right (le_max_right M (2 : ℝ))
      (add_nonneg hS (mul_nonneg hη0 hEn)))
  · exact (HM m (by omega) s hs C hC hMB p hp hL u hu).trans
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_left M (2 : ℝ))
        (add_nonneg (sq_nonneg (lap h (fun x => u (x,p.2)) p.1))
          (sq_nonneg (lap g (fun y => u (p.1,y)) p.2)))) le_rfl)

end LocalCalderon.Thm21.Geom.Energy
