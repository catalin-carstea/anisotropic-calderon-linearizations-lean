module
public import Proof.LocalCalderon.CollarBridge
import Mathlib
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-! # Bridge B-c: Tau Ceti's Riemannian distance is the coordinate intrinsic distance

`GMetric.cdist_eq` (collar design §1).  Route: a global `C¹` curve in the chart is a `C¹` curve
in `WithMetric G.riem` with the same length; Mathlib's locally constant near-minimizers are
globally `C¹`; curves shorter than `2 d(x,y)` stay in the doubled ball, hence in `Ω`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace BG
open TauCeti TauCeti.Manifold

-- Adapted from environment/TauCeti-v2/TauCeti/Geometry/Manifold/Riemannian/WithMetric/Curve.lean (Tau Ceti 38eb8b2)
theorem norm_curveVelocity_toWithMetric_gNorm (G : GMetric n) (γ : ℝ → E n) (u : ℝ) :
    ‖curveVelocity 𝓘(ℝ, E n) (TauCeti.WithMetric.toWithMetric G.riem ∘ γ) u‖ =
      gNorm G.g (γ u) (deriv γ u) := by
  have hv : curveVelocity 𝓘(ℝ, E n) (TauCeti.WithMetric.toWithMetric G.riem ∘ γ) u =
      mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (TauCeti.WithMetric.toWithMetric G.riem) (γ u)
        (curveVelocity 𝓘(ℝ, E n) γ u) := by
    rw [curveVelocity_apply, curveVelocity_apply,
      ← TauCeti.WithMetric.coe_diffeomorph_symm ∞,
      Diffeomorph.mfderiv_diffeomorph_comp _ (by simp)]
    rfl
  have hback : mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) TauCeti.WithMetric.ofWithMetric
      (TauCeti.WithMetric.toWithMetric G.riem (γ u))
      (curveVelocity 𝓘(ℝ, E n) (TauCeti.WithMetric.toWithMetric G.riem ∘ γ) u) =
        curveVelocity 𝓘(ℝ, E n) γ u :=
    (congrArg (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) TauCeti.WithMetric.ofWithMetric
      (TauCeti.WithMetric.toWithMetric G.riem (γ u))) hv).trans
        (TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric _ _)
  rw [norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def]
  have := congrArg Real.sqrt (congrArg₂ (fun v w ↦ G.riem.inner (γ u) v w) hback hback)
  simp only [Function.comp_apply] at this ⊢
  rw [this, curveVelocity_eq_deriv, G.riem_inner]
  rfl

theorem pathELength_toWithMetric (G : GMetric n) {c : ℝ → E n} (hc : ContDiff ℝ 1 c) :
    Manifold.pathELength 𝓘(ℝ, E n) (TauCeti.WithMetric.toWithMetric G.riem ∘ c) 0 1 =
      ENNReal.ofReal (curveLen G.g c) := by
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E n) 1 (TauCeti.WithMetric.toWithMetric G.riem ∘ c) univ :=
    (TauCeti.WithMetric.contMDiff_toWithMetric.comp (contMDiff_iff_contDiff.2 hc)).contMDiffOn
  rw [hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin (subset_univ _)]
  simp only [curveVelocityWithin_univ, norm_curveVelocity_toWithMetric_gNorm]
  rfl

theorem riemannianEDist_eq_cedist (G : GMetric n) (x y : E n) :
    Manifold.riemannianEDist 𝓘(ℝ, E n) (TauCeti.WithMetric.toWithMetric G.riem x)
        (TauCeti.WithMetric.toWithMetric G.riem y) = cedist G.g univ x y := by
  apply le_antisymm
  · refine le_iInf₂ fun c hc => ?_
    rw [← pathELength_toWithMetric G hc.1]
    exact Manifold.riemannianEDist_le_pathELength
      ((TauCeti.WithMetric.contMDiff_toWithMetric.comp (contMDiff_iff_contDiff.2 hc.1)).contMDiffOn)
      (by simp [hc.2.1]) (by simp [hc.2.2.1]) zero_le_one
  · refine le_of_forall_gt fun r hr => ?_
    obtain ⟨γ, h0, h1, hγ, hlen, -, -⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
    set c : ℝ → E n := TauCeti.WithMetric.ofWithMetric ∘ γ with hcdef
    have hc : ContDiff ℝ 1 c :=
      contMDiff_iff_contDiff.1 (TauCeti.WithMetric.contMDiff_ofWithMetric.comp hγ)
    have hγc : γ = TauCeti.WithMetric.toWithMetric G.riem ∘ c := by
      funext t; simp [c]
    have hmem : c ∈ Adm univ x y := ⟨hc, by simp [c, h0], by simp [c, h1], fun _ _ => mem_univ _⟩
    calc cedist G.g univ x y ≤ ENNReal.ofReal (curveLen G.g c) := iInf₂_le c hmem
      _ = _ := (pathELength_toWithMetric G hc).symm
      _ < r := by rw [← hγc]; exact hlen

theorem gNorm_smul (G : GMetric n) (x v : E n) (a : ℝ) :
    gNorm G.g x (a • v) = |a| * gNorm G.g x v := by
  unfold gNorm
  rw [← gcl_apply, ← gcl_apply]
  have : gcl G x (a • v) (a • v) = a * a * gcl G x v v := by
    rw [map_smul, map_smul]; simp [smul_eq_mul]; ring
  rw [this, Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self_eq_abs]

theorem gNorm_nonneg (g : MetricField n) (x v : E n) : 0 ≤ gNorm g x v := Real.sqrt_nonneg _

theorem continuous_gNorm_deriv (G : GMetric n) {c : ℝ → E n} (hc : ContDiff ℝ 1 c) :
    Continuous (fun t => gNorm G.g (c t) (deriv c t)) := by
  have h1 : Continuous (fun t => gcl G (c t) (deriv c t) (deriv c t)) :=
    (((contDiff_gcl G).continuous.comp hc.continuous).clm_apply
      (hc.continuous_deriv le_rfl)).clm_apply (hc.continuous_deriv le_rfl)
  have : (fun t => gNorm G.g (c t) (deriv c t)) =
      fun t => Real.sqrt (gcl G (c t) (deriv c t) (deriv c t)) := by
    funext t; simp only [gNorm, gcl_apply]
  rw [this]; exact h1.sqrt

theorem cedist_mono (g : MetricField n) {Ω Ω' : Set (E n)} (h : Ω ⊆ Ω') (x y : E n) :
    cedist g Ω' x y ≤ cedist g Ω x y :=
  iInf₂_mono' fun c hc => ⟨c, ⟨hc.1, hc.2.1, hc.2.2.1, fun t ht => h (hc.2.2.2 t ht)⟩, le_rfl⟩

theorem cedist_self (g : MetricField n) {Ω : Set (E n)} {x : E n} (hx : x ∈ Ω) :
    cedist g Ω x x = 0 := by
  refine le_antisymm ?_ bot_le
  refine (iInf₂_le (fun _ : ℝ => x) ⟨contDiff_const, rfl, rfl, fun _ _ => hx⟩).trans ?_
  simp [curveLen, gNorm, gIn, gInner]

/-- A sub-arc of a `C¹` curve from `x` is no longer than the curve. -/
theorem cedist_univ_le_curveLen (G : GMetric n) {c : ℝ → E n} (hc : ContDiff ℝ 1 c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cedist G.g univ (c 0) (c t) ≤ ENNReal.ofReal (curveLen G.g c) := by
  set F : ℝ → ℝ := fun u => gNorm G.g (c u) (deriv c u) with hF
  have hFc : Continuous F := continuous_gNorm_deriv G hc
  let ct : ℝ → E n := fun s => c (t * s)
  have hct : ContDiff ℝ 1 ct := hc.comp (contDiff_const.mul contDiff_id)
  have hder : ∀ s, deriv ct s = t • deriv c (t * s) := by
    intro s
    have h2 : HasDerivAt (fun s => c (t * s)) (t • deriv c (t * s)) s := by
      have := ((hc.differentiable one_ne_zero (t * s)).hasDerivAt.scomp s
        ((hasDerivAt_id s).const_mul t))
      simpa [Function.comp_def] using this
    exact h2.deriv
  have hlen : curveLen G.g ct = ∫ u in (0 : ℝ)..t, F u := by
    have : ∀ s, gNorm G.g (ct s) (deriv ct s) = t * F (t * s) := by
      intro s; simp only [hder, gNorm_smul, abs_of_nonneg ht.1]; rfl
    simp only [curveLen, this]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left]
    simp
  have hle : (∫ u in (0 : ℝ)..t, F u) ≤ ∫ u in (0 : ℝ)..1, F u := by
    have := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := t) (c := 1)
      (hFc.intervalIntegrable (μ := volume) _ _) (hFc.intervalIntegrable _ _)
    have : 0 ≤ ∫ u in t..1, F u :=
      intervalIntegral.integral_nonneg ht.2 fun u _ => gNorm_nonneg _ _ _
    linarith
  calc cedist G.g univ (c 0) (c t) ≤ ENNReal.ofReal (curveLen G.g ct) :=
        iInf₂_le ct ⟨hct, by simp [ct], by simp [ct], fun _ _ => mem_univ _⟩
    _ ≤ _ := by rw [hlen]; exact ENNReal.ofReal_le_ofReal hle

end BG
open BG

/-- Bridge B-c: Tau Ceti's Riemannian distance (finite: `E n` is connected) agrees with the
coordinate intrinsic distance of any open `Ω` containing the closed `cedist`-ball of radius
`2 cedist G.g univ x y` about `x`. -/
theorem GMetric.cdist_eq (G : GMetric n) {Ω : Set (E n)} (hΩ : IsOpen Ω) {x y : E n}
    (hfin : cedist G.g univ x y < ⊤)
    (hball : ∀ z, cedist G.g univ x z ≤ 2 * cedist G.g univ x y → z ∈ Ω) :
    (Manifold.riemannianEDist 𝓘(ℝ, E n) (TauCeti.WithMetric.toWithMetric G.riem x)
        (TauCeti.WithMetric.toWithMetric G.riem y)) ≠ ⊤ ∧
      (Manifold.riemannianEDist 𝓘(ℝ, E n) (TauCeti.WithMetric.toWithMetric G.riem x)
        (TauCeti.WithMetric.toWithMetric G.riem y)).toReal = cdist G.g Ω x y := by
  rw [riemannianEDist_eq_cedist]
  refine ⟨hfin.ne, ?_⟩
  suffices h : cedist G.g Ω x y = cedist G.g univ x y by rw [cdist, h]
  have hxΩ : x ∈ Ω := hball x (by rw [cedist_self G.g (mem_univ x)]; exact bot_le)
  by_cases hxy : x = y
  · subst hxy
    rw [cedist_self G.g hxΩ, cedist_self G.g (mem_univ x)]
  refine le_antisymm ?_ (cedist_mono G.g (subset_univ Ω) x y)
  set d := cedist G.g univ x y with hd
  have hpos : 0 < d := by
    rw [hd, ← riemannianEDist_eq_cedist]
    exact TauCeti.Manifold.riemannianEDist_pos.2
      (fun h => hxy (by simpa using congrArg TauCeti.WithMetric.ofWithMetric h))
  refine le_of_forall_gt fun r hr => ?_
  have h2 : d < 2 * d := by
    rw [two_mul]; exact ENNReal.lt_add_right hfin.ne hpos.ne'
  have hlt : d < min r (2 * d) := lt_min hr h2
  obtain ⟨c, hc, hlen⟩ : ∃ c ∈ Adm univ x y, ENNReal.ofReal (curveLen G.g c) < min r (2 * d) := by
    have hlt' : (⨅ c ∈ Adm univ x y, ENNReal.ofReal (curveLen G.g c)) < min r (2 * d) := hlt
    obtain ⟨c, h⟩ := iInf_lt_iff.1 hlt'
    obtain ⟨hc, h⟩ := iInf_lt_iff.1 h
    exact ⟨c, hc, h⟩
  have hcΩ : c ∈ Adm Ω x y := by
    refine ⟨hc.1, hc.2.1, hc.2.2.1, fun t ht => hball _ ?_⟩
    have := cedist_univ_le_curveLen G hc.1 ht
    rw [hc.2.1] at this
    exact this.trans ((hlen.trans_le (min_le_right _ _)).le)
  exact (iInf₂_le c hcΩ).trans_lt (hlen.trans_le (min_le_left _ _))

end LocalCalderon.Thm21.Geom
