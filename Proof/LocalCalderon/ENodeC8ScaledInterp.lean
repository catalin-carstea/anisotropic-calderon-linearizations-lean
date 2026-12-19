module

public import Proof.LocalCalderon.ENodeC8AnnularInterp
public import Proof.LocalCalderon.ENodeC8OpScale
public import Proof.LocalCalderon.ENodeC8WeakScale
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix TopologicalSpace
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21
variable {n : ℕ}

/-- Use positive scales throughout interpolation. -/
def smallScale (n : ℕ) : Filter (E n × ℝ) := 𝓝[{p | 0 < p.2}] (0,0)

theorem mapped_compact_near_zero {K : Set (E n)} (hK : IsCompact K)
    {U : Set (E n)} (hU : IsOpen U) (h0 : (0 : E n) ∈ U) :
    ∀ᶠ p in 𝓝 ((0,0) : E n × ℝ), ∀ z ∈ K, GB.affine p.1 p.2 z ∈ U := by
  refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
  have hC : Continuous (fun w : (E n × ℝ) × E n => GB.affine w.1.1 w.1.2 w.2) := by
    unfold GB.affine
    fun_prop
  exact hC.continuousAt.eventually (hU.mem_nhds (by simpa [GB.affine] using h0))

theorem scaled_radial_interp (i₀ : Fin n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) (h0 : (0 : E n) ∈ U)
    {g : MetricField n} (hg : SmoothElliptic U g) (κ : E n → ℂ)
    (hpr : ∀ x ∈ U, L.a x = κ x • cplx (g x)⁻¹) (testByTranspose : Bool)
    (a : E n) {a₀ a₁ a₂ b c₁ c₂ c : ℝ}
    (h0a : 0 < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h2b : a₂ < b)
    (hb1 : b < c₁) (h12c : c₁ < c₂) (h2c : c₂ < c) :
    ∀ᶠ p in smallScale n, Interp
      (if testByTranspose then (opAtScale L p.1 p.2).appT else (opAtScale L p.1 p.2).app)
      (radialBall (g 0) a c) (radialBall (g 0) a a₂) (radialBall (g 0) a b)
      ((b⁻¹ - c₁⁻¹) / (a₀⁻¹ - c₁⁻¹)) := by
  have hc := (h0a.trans h01).trans (h12.trans (h2b.trans (hb1.trans (h12c.trans h2c))))
  let Ω := radialBall (g 0) a c
  let C := {x : E n | radiusSq (g 0) (x-a) ∈ Icc 0 c}
  have hC : IsCompact C := radiusSq_band_compact (hg.2 0 h0) a hc.le
  have hΩC : Ω ⊆ C := fun x hx => ⟨MT.qd_nonneg_of_posDef (hg.2 0 h0) _, hx.le⟩
  refine radial_interp_eventually (l := smallScale n) nhdsWithin_le_nhds (g := metricAtScale g)
    (hg.2 0 h0) ?_ a h0a h01 h12 h2b hb1 h12c h2c
    (fun x _ i j => (metricAtScale_continuous g U.isOpen hg h0 x i j i).1)
    (fun x _ k i j => (metricAtScale_continuous g U.isOpen hg h0 x i j k).2) _ ?_
  · funext x
    simp [metricAtScale, GB.affine]
  have hsmall : ∀ᶠ p in smallScale n, ∀ z ∈ C, GB.affine p.1 p.2 z ∈ U :=
    nhdsWithin_le_nhds (mapped_compact_near_zero hC U.isOpen h0)
  filter_upwards [hsmall, (self_mem_nhdsWithin : {p : E n × ℝ | 0 < p.2} ∈ smallScale n)]
    with p hp hprpos
  intro ψ χ K Sc O S l m u W
  let V : Opens (E n) := ⟨GB.affine p.1 p.2 ⁻¹' U, U.isOpen.preimage (GB.affine_contDiff _ _).continuous⟩
  let Ω' : Opens (E n) := ⟨Ω, radialBall_isOpen _ _ _⟩
  have hsub : (Ω' : Set (E n)) ⊆ V := fun x hx => hp x (hΩC hx)
  have hL' : (opAtScale L p.1 p.2).Admissible V := admissible_opAtScale hL p.1 hprpos
  have hg' : SmoothElliptic V (metricAtScale g p) :=
    smoothElliptic_metricAtScale hg p.1 p.2
  have hprincipal : ∀ x ∈ V, (opAtScale L p.1 p.2).a x =
      κ (GB.affine p.1 p.2 x) • cplx (metricAtScale g p x)⁻¹ :=
    fun x hx => hpr (GB.affine p.1 p.2 x) hx
  cases testByTranspose
  · exact PG.interp_y hL' hg' hprincipal i₀ (Ω := Ω') hsub W
  · exact PG.interp_x hL' hg' hprincipal i₀ (Ω := Ω') hsub W

theorem scaled_radial_ball_interp (i₀ : Fin n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) (h0 : (0 : E n) ∈ U)
    {g : MetricField n} (hg : SmoothElliptic U g) (κ : E n → ℂ)
    (hpr : ∀ x ∈ U, L.a x = κ x • cplx (g x)⁻¹) (testByTranspose : Bool)
    (y : E n) {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    ∃ σ ∈ Ioc (0 : ℝ) 1, ∀ᶠ p in smallScale n, Interp
      (if testByTranspose then (opAtScale L p.1 p.2).appT else (opAtScale L p.1 p.2).app)
      (radialBall (g 0) y (c ^ 2)) (radialBall (g 0) y (a ^ 2))
      (radialBall (g 0) y (b ^ 2)) σ := by
  let a₀ := (a/2)^2
  let a₁ := (3*a/4)^2
  let c₁ := ((b+c)/2)^2
  let c₂ := ((b+3*c)/4)^2
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have h0a : 0 < a₀ := by dsimp [a₀]; positivity
  have h01 : a₀ < a₁ := pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  have h12 : a₁ < a^2 := pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  have h2b : a^2 < b^2 := pow_lt_pow_left₀ hab ha.le two_ne_zero
  have hb1 : b^2 < c₁ := pow_lt_pow_left₀ (by linarith) hb.le two_ne_zero
  have h12c : c₁ < c₂ := pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  have h2c : c₂ < c^2 := pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  have hci' : c₁⁻¹ < (b^2)⁻¹ :=
    (inv_lt_inv₀ (by dsimp [c₁]; positivity) (by positivity)).2 hb1
  have hbi : (b^2)⁻¹ < a₀⁻¹ := (inv_lt_inv₀ (by positivity) h0a).2 ((h01.trans h12).trans h2b)
  have hden := sub_pos.mpr (hci'.trans hbi)
  refine ⟨_, ⟨div_pos (sub_pos.mpr hci') hden, (div_le_one hden).mpr (by linarith)⟩, ?_⟩
  exact scaled_radial_interp i₀ hL h0 hg κ hpr testByTranspose y h0a h01 h12 h2b hb1 h12c h2c

end LocalCalderon.Thm21.Geom.C8
