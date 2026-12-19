module

public import Proof.LocalCalderon.CollarD4IdxColl
public import Proof.LocalCalderon.CollarD4IdxAlg
public import Proof.LocalCalderon.CollarCurv
import Mathlib

/-! # D4 index bound: the curvature bound for non-unit `g`-orthogonal vectors -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
variable {n : ℕ}

theorem riem_smul_thd (G : MetricField n) (x X Y Z : E n) (c : ℝ) :
    riem G x X Y (c • Z) = c • riem G x X Y Z := by
  unfold riem
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

theorem gIn_h_eq (C : Collar n) (m : ℕ) (s : ℝ) (x U V : E n) :
    gIn (C.h m s 0) x U V = (C.r m s x ^ 2)⁻¹ * gIn C.g x U V := by
  have : C.h m s 0 = fun z => (C.r m s z ^ 2)⁻¹ • C.g z := by funext z; rfl
  rw [this, cc_gIn_smul_metric]

theorem curv_nonunit (K : ℕ → ℝ) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ x ∈ C.Band, ∀ U X : E n, gIn C.g x U X = 0 →
        gIn (C.h m s 0) x (riem (C.h m s 0) x U X X) U ≤
          -(c * (C.r m s x ^ 2 * C.β m s x)) * gIn (C.h m s 0) x X X * gIn (C.h m s 0) x U U := by
  obtain ⟨c, hc, m₀, H⟩ := curvature (n := n) K
  refine ⟨c, hc, m₀, fun m hm s hs C hB x hx U X hUX => ?_⟩
  have hs0 : 0 < s := hs.1
  have hP := D1.posDef_g C hx.1
  have hr : 0 < C.r m s x := cc_r_pos C m hs0 x
  have hzero : ∀ W : Fin n → ℝ, W ≠ 0 → 0 < gInner C.g x W W := fun W hW => PG.gInner_pos hP hW
  have z1 : ∀ (G : MetricField n) (V : E n), gIn G x 0 V = 0 := fun G V => by
    simpa using cc_gIn_smul_left G x 0 V 0
  have z2 : ∀ (G : MetricField n) (V : E n), gIn G x V 0 = 0 := fun G V => by
    simpa using cc_gIn_smul_right G x V 0 0
  by_cases hU : U = 0
  · subst hU
    have : riem (C.h m s 0) x (0 : E n) X X = 0 := by
      have := riem_smul_fst (C.h m s 0) x (0 : E n) X X 0
      simpa using this
    rw [this]; simp [z1, z2]
  by_cases hX : X = 0
  · subst hX
    have : riem (C.h m s 0) x U (0 : E n) 0 = 0 := by
      have := riem_smul_snd (C.h m s 0) x U (0 : E n) 0 0
      simpa using this
    rw [this]; simp [z1, z2]
  have hUU : 0 < gIn C.g x U U := by
    apply hzero; intro h; apply hU; ext i; exact congrFun h i
  have hXX : 0 < gIn C.g x X X := by
    apply hzero; intro h; apply hX; ext i; exact congrFun h i
  set a := (Real.sqrt (gIn C.g x U U))⁻¹ with ha
  set b := (Real.sqrt (gIn C.g x X X))⁻¹ with hb
  have ha2 : a ^ 2 * gIn C.g x U U = 1 := by
    rw [ha, inv_pow, Real.sq_sqrt hUU.le]; field_simp
  have hb2 : b ^ 2 * gIn C.g x X X = 1 := by
    rw [hb, inv_pow, Real.sq_sqrt hXX.le]; field_simp
  have key := H m hm s hs C hB x hx (a • U) (b • X)
    (by rw [cc_gIn_smul_left, cc_gIn_smul_right]; nlinarith [ha2])
    (by rw [cc_gIn_smul_left, cc_gIn_smul_right]; nlinarith [hb2])
    (by rw [cc_gIn_smul_left, cc_gIn_smul_right, hUX]; ring)
  have hr2 : (C.r m s x ^ 2)⁻¹ ≠ 0 := (inv_pos.2 (pow_pos hr 2)).ne'
  unfold sec at key
  rw [riem_smul_fst, riem_smul_snd, riem_smul_thd] at key
  simp only [gIn_h_eq C m s x, cc_gIn_smul_left, cc_gIn_smul_right, hUX, smul_smul, mul_zero,
    ne_eq] at key
  set R := gIn C.g x (riem (C.h m s 0) x U X X) U with hR
  set ρ := (C.r m s x ^ 2)⁻¹ with hρ
  have hρ0 : 0 < ρ := inv_pos.2 (pow_pos hr 2)
  have hden : ρ * (a * (a * gIn C.g x U U)) * (ρ * (b * (b * gIn C.g x X X))) - 0 ^ 2 = ρ ^ 2 := by
    have h1 : a * (a * gIn C.g x U U) = 1 := by rw [← ha2]; ring
    have h2 : b * (b * gIn C.g x X X) = 1 := by rw [← hb2]; ring
    rw [h1, h2]; ring
  rw [hden] at key
  have e : ρ * (ρ * (a * (a * (b * b) * R)) / ρ ^ 2) = a ^ 2 * b ^ 2 * R := by
    field_simp
  rw [e] at key
  have hUUXX : (a ^ 2 * gIn C.g x U U) * (b ^ 2 * gIn C.g x X X) = 1 := by rw [ha2, hb2]; ring
  have hR2 : R ≤ -(c * C.β m s x) * (gIn C.g x U U * gIn C.g x X X) := by
    have := mul_le_mul_of_nonneg_left key (mul_pos hUU hXX).le
    have h3 : (gIn C.g x U U * gIn C.g x X X) * (a ^ 2 * b ^ 2 * R) = R := by
      have : (gIn C.g x U U * gIn C.g x X X) * (a ^ 2 * b ^ 2 * R) =
          ((a ^ 2 * gIn C.g x U U) * (b ^ 2 * gIn C.g x X X)) * R := by ring
      rw [this, hUUXX, one_mul]
    rw [h3] at this
    linarith
  simp only [gIn_h_eq C m s x]
  have hrr : C.r m s x ^ 2 * ρ = 1 := by rw [hρ]; field_simp
  have : ρ * R ≤ ρ * (-(c * C.β m s x) * (gIn C.g x U U * gIn C.g x X X)) :=
    mul_le_mul_of_nonneg_left hR2 hρ0.le
  have e2 : -(c * (C.r m s x ^ 2 * C.β m s x)) * (ρ * gIn C.g x X X) * (ρ * gIn C.g x U U) =
      ρ * (-(c * C.β m s x) * (gIn C.g x U U * gIn C.g x X X)) := by
    have : -(c * (C.r m s x ^ 2 * C.β m s x)) * (ρ * gIn C.g x X X) * (ρ * gIn C.g x U U) =
        -(c * C.β m s x) * (C.r m s x ^ 2 * ρ) * (ρ * (gIn C.g x U U * gIn C.g x X X)) := by ring
    rw [this, hrr]; ring
  rw [e2]
  exact this

end LocalCalderon.Thm21.Geom.Idx
