module

public import Proof.LocalCalderon.ENodeC8Norm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix
open scoped ContDiff
open LocalCalderon.Thm21 MT
variable {n : ℕ}

/-- Ball-to-ball interpolation on a connected ambient domain yields interpolation
from any nonempty open observation region to any compact subset. -/
theorem interp_from_radial_balls {α : Type*} {l : Filter α}
    (T : α → (E n → ℂ) → E n → ℂ) {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {Ω S K : Set (E n)} (hΩo : IsOpen Ω) (hΩ : IsConnected Ω)
    (hS : IsOpen S) (hSne : S.Nonempty) (hSΩ : S ⊆ Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hlocal : ∀ k φ, ContDiff ℝ ∞ φ → ∀ x ∉ tsupport φ, T k φ x = 0)
    (hball : ∀ (y : E n) (a b c : ℝ), 0 < a → a < b → b < c →
      radialBall G y (c ^ 2) ⊆ Ω →
      ∃ σ ∈ Ioc (0 : ℝ) 1, ∀ᶠ k in l,
        Interp (T k) (radialBall G y (c ^ 2)) (radialBall G y (a ^ 2)) (radialBall G y (b ^ 2)) σ) :
    ∃ σ ∈ Ioc (0 : ℝ) 1, ∀ᶠ k in l, Interp (T k) Ω S K σ := by
  obtain ⟨k,hk,M,hM,hbounds⟩ := nrm_bounds hG
  refine interp_compact_chain T hΩ hS hSne hSΩ hK hKΩ hlocal ?_
  intro x hx
  obtain ⟨R₀,hR₀,hRsub⟩ := Metric.isOpen_iff.mp hΩo x hx
  let c := R₀ / (4 * k)
  let b := c / 2
  let R := min (R₀ / 4) (b / (4 * M))
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < b := half_pos hc
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  refine ⟨R,hR,fun y hy N hN => ?_⟩
  obtain ⟨r,hr,hrN⟩ := Metric.mem_nhds_iff.mp hN
  let a := min (b / 2) (r / (2 * k))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hab : a < b := (min_le_left ..).trans_lt (half_lt_self hb)
  have hbc : b < c := half_lt_self hc
  have hIn : radialBall G y (a ^ 2) ⊆ N := by
    rw [radialBall_eq_nrm hG y ha]
    intro z hz
    apply hrN
    rw [mem_ball, dist_eq_norm]
    have hz' := (hbounds (z-y)).1.trans_lt (mul_lt_mul_of_pos_left hz hk)
    have ha' := mul_le_mul_of_nonneg_left (min_le_right (b/2) (r/(2*k))) hk.le
    have he : k * (r/(2*k)) = r/2 := by field_simp
    rw [he] at ha'
    exact hz'.trans (ha'.trans_lt (half_lt_self hr))
  have hOut : ball x R ⊆ radialBall G y (b ^ 2) := by
    rw [radialBall_eq_nrm hG y hb]
    intro z hz
    have hdist : dist z y < 2 * R := by
      have hzy := dist_triangle z x y
      rw [dist_comm x y] at hzy
      rw [mem_ball] at hy hz
      linarith only [hzy,hy,hz]
    change nrm G (z-y) < b
    rw [dist_eq_norm] at hdist
    have hR' := mul_le_mul_of_nonneg_left (min_le_right (R₀/4) (b/(4*M)))
      (show 0 ≤ M * 2 by positivity)
    have he : M * 2 * (b / (4*M)) = b/2 := by field_simp; ring
    rw [he] at hR'
    exact ((hbounds (z-y)).2.trans_lt (mul_lt_mul_of_pos_left hdist hM)).trans
      (by linarith only [hR', hb])
  have hBig : radialBall G y (c ^ 2) ⊆ Ω := by
    rw [radialBall_eq_nrm hG y hc]
    intro z hz
    apply hRsub
    rw [mem_ball]
    have hn := (hbounds (z-y)).1.trans_lt (mul_lt_mul_of_pos_left hz hk)
    rw [← dist_eq_norm] at hn
    have he : k*c = R₀/4 := by dsimp [c]; field_simp
    rw [he] at hn
    have hd := dist_triangle z y x
    have hy' := (mem_ball.mp hy).trans_le (min_le_left ..)
    linarith only [hd,hn,hy',hR₀]
  obtain ⟨σ,hσ,hI⟩ := hball y a b c ha hab hbc hBig
  have hOsub := (radialBall_mono G y
    (pow_le_pow_left₀ hb.le hbc.le 2)).trans hBig
  refine ⟨_,hIn,ball x R,isOpen_ball,mem_ball_self hR,hOut.trans hOsub,σ,hσ,?_⟩
  filter_upwards [hI] with p hp
  exact interp_output_mono hOut hOsub (interp_domain_mono hBig (hlocal p) hσ.2 hp)

end LocalCalderon.Thm21.Geom.C8
