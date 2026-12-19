module
public import Proof.LocalCalderon.ENodeE5Meas
public import Proof.LocalCalderon.ENodeE5R1Pt
import Proof.LocalCalderon.ENodeE6Alg
import Proof.LocalCalderon.ENodeGlue
import Proof.LocalCalderon.ENodeGlueMetric
import Proof.LocalCalderon.CutRegRadius
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open LocalCalderon.Thm21.Geom.CutReg
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem locOp_zero_off {l : ℕ} {Sop : (E n → ℂ) → E n → ℂ} (hS : LocOp l Sop)
    {φ : E n → ℂ} {x : E n} (hx : x ∉ tsupport φ) : Sop φ x = 0 := by
  obtain ⟨a, b, h, _, _⟩ := hS
  have hev := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [h, hev.eq_of_nhds]
  have hd (i : Fin n) : d1 φ i x = 0 := by
    simp [d1, Filter.EventuallyEq.fderiv_eq hev]
  simp [hd]

theorem r1_sum_zero_off {K : ℕ → ℝ} {Kc : ℝ} (S : Setting n) (hStd : S.Std K Kc) {θ₀ : ℝ → ℝ}
    {m : ℕ} {s Cc : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {H' R₁ R₂c : P n → ℂ}
    (hE : S.Errors θ₀ m s Cc H' R₁ R₂c)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    {l : ℕ} {Sop : (E n → ℂ) → E n → ℂ} (hSop : LocOp l Sop)
    {φ : E n → ℂ} (hφY : tsupport φ ⊆ S.C.Y₀)
    {y : E n} (hy : y ∉ D2 S.C m s (S.C.rsup m s φ).toReal) :
    mom1 R₁ φ y + Sop φ y = 0 := by
  have hr := BG.Collar_r_pos S.C (m := m) hs.1 y
  have ht (x : E n) (hx : x ∈ tsupport φ) (hyY : y ∈ S.C.Y)
      (he : S.C.ed x y ≤ ENNReal.ofReal (3 * S.C.r m s y)) : False := by
    have hel : S.C.ed x y < ENNReal.ofReal (4 * S.C.r m s y) :=
      he.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    exact hy (mem_D2 S.C hStd.bounded hs h1 h2 hsmall hφY hx hyY hel).1
  have hzero (x : E n) : R₁ (x, y) * φ x = 0 := by
    by_contra hn
    rcases hE.1 (x,y) (fun h => hn (by simp [h])) with ⟨hi, _, _, he⟩
    exact ht x (subset_tsupport φ (fun h => hn (by simp [h]))) (interior_subset hi) he
  have hyφ : y ∉ tsupport φ := by
    intro hyφ
    apply ht y hyφ (interior_subset (S.C.Y₀_sub_int (hφY hyφ)))
    rw [S.C.enode_ed_self (S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int (hφY hyφ))))]
    exact zero_le
  simp [mom1, hzero, locOp_zero_off hSop hyφ]

theorem r1_integral {K : ℕ → ℝ} {Kc : ℝ} (S : Setting n) (hStd : S.Std K Kc) {θ₀ : ℝ → ℝ}
    {m : ℕ} {s Cc : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {H' R₁ R₂c : P n → ℂ}
    (hE : S.Errors θ₀ m s Cc H' R₁ R₂c)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    {l : ℕ} (hl : l ≤ 1) {Cf : ℝ} (hCf : 0 ≤ Cf) {q : ℕ} {Vf : Fin q → E n → ℂ}
    (hJ : S.C.JetFamily l Cf Vf) {Sop : (E n → ℂ) → E n → ℂ} (hSop : LocOp l Sop)
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφY : tsupport φ ⊆ S.C.Y₀)
    {Bφ : ℝ} (hB0 : 0 ≤ Bφ)
    (hφ0 : ∀ x, ‖φ x‖ ≤ Bφ) (hφ1 : ∀ x, ‖fderiv ℝ φ x‖ ≤ Bφ)
    (hφ2 : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Bφ)
    (hmom : ∀ k, (fun y => mom1 R₁ (Vf k) y + Sop (Vf k) y)
      =ᵐ[volume.restrict (interior S.C.Y)] 0)
    {g : E n → ℂ} {Bg : ℝ}
    (hg : ∀ᵐ y ∂volume.restrict (interior S.C.Y), ‖g y‖ ≤ Bg)
    (hg0 : ∀ y ∉ interior S.C.Y, g y = 0)
    {X : ℝ≥0∞}
    (hM : ∫⁻ y in S.C.Y, ENNReal.ofReal (S.C.χ y ^ 2) * S.C.M2 m s H' y ≤ X) :
    let ρ := (S.C.rsup m s φ).toReal
    let A := Msz Bφ Cf * (EC n K ^ 2 + EC n K + 1)
    ‖∫ y, (mom1 R₁ φ y + Sop φ y) * g y‖ₑ ≤ ENNReal.ofReal Bg * ENNReal.ofReal Cc *
      (ENNReal.ofReal (2 * A * EC n K ^ ((n : ℝ) / 2) * (2 * ρ) ^ ((n : ℝ) / 2 + l)) *
        volume (ball (0 : E n) 1) ^ (1 / 2 : ℝ) *
        (volume (D2 S.C m s ρ) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ))) := by
  let ρ := (S.C.rsup m s φ).toReal
  let A := Msz Bφ Cf * (EC n K ^ 2 + EC n K + 1)
  let D := D2 S.C m s ρ
  let V := volume (ball (0 : E n) 1)
  let f := fun y => (mom1 R₁ φ y + Sop φ y) * g y
  let w := fun y =>
    ENNReal.ofReal ((S.C.r m s y ^ 2)⁻¹ * (A * S.C.r m s y ^ (1 + l)) +
      (S.C.r m s y)⁻¹ * (A * S.C.r m s y ^ l)) *
    ((ENNReal.ofReal ((EC n K * S.C.r m s y) ^ n) * V) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal (S.C.r m s y ^ 2) * S.C.M2 m s H' y) ^ (1 / 2 : ℝ))
  have hDm : MeasurableSet D := D2_meas _ _ _ _
  have h0 : ∀ y ∉ D, f y = 0 := fun y hy => by
    simp [f, r1_sum_zero_off S hStd hs hE h1 h2 hsmall hSop hφY hy]
  have hin : MeasurableSet (interior S.C.Y) := isOpen_interior.measurableSet
  have hmom' : ∀ᵐ y ∂volume.restrict (interior S.C.Y),
      ∀ k, mom1 R₁ (Vf k) y + Sop (Vf k) y = 0 := ae_all_iff.2 hmom
  have hbound : ∀ᵐ y ∂volume.restrict D, ‖f y‖ₑ ≤ ENNReal.ofReal Bg * ENNReal.ofReal Cc * w y := by
    have hgood : ∀ᵐ y ∂volume, y ∈ interior S.C.Y →
        (∀ k, mom1 R₁ (Vf k) y + Sop (Vf k) y = 0) ∧ ‖g y‖ ≤ Bg :=
      (ae_restrict_iff' hin).1 (hmom'.and hg)
    filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hDm] with y hy hDy
    by_cases hiy : y ∈ interior S.C.Y
    · obtain ⟨hm, hb⟩ := hy hiy
      have hr := r1_point S hStd hs hE h1 h2 hl hCf hJ hSop hφ hB0 hφ0 hφ1 hφ2
        (D2_sub_Y _ _ _ _ hDy) hm
      calc
        ‖f y‖ₑ = ‖g y‖ₑ * ‖mom1 R₁ φ y + Sop φ y‖ₑ := by dsimp [f]; rw [eNorm_mul, mul_comm]
        _ ≤ ENNReal.ofReal Bg * (ENNReal.ofReal Cc * w y) :=
          mul_le_mul' (by simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal hb)
            (by simpa only [w, A, V, mul_assoc] using hr)
        _ = _ := by ring
    · simp [f, hg0 y hiy]
  have hw := Kr_int S.C hs l (A := A) (E := EC n K) (ρ := ρ)
    (by have := EC_pos (n := n) K; unfold A Msz; positivity) (EC_pos (n := n) K) ENNReal.toReal_nonneg
    (V := V) (measure_ball_lt_top (μ := (volume : Measure (E n))) (x := (0 : E n)) (r := 1)).ne H' hM
  change ‖∫ y, f y‖ₑ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae hbound).trans ?_)
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  exact mul_le_mul' le_rfl hw

end LocalCalderon.Thm21.Geom.E5
