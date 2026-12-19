module

public import Proof.LocalCalderon.GlobalN10BoundaryGauge
import Proof.LocalCalderon.GlobalT6
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import Mathlib

/-! # N0: naturality and conformal covariance of the Laplace term -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set MeasureTheory Bundle
open scoped ContDiff Manifold InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {m : ℕ} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (m + 1)) N]
  [IsManifold (𝓡∂ (m + 1)) ∞ N]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

local notation "J" => 𝓡∂ (m + 1)
local notation "Rr" => 𝓘(ℝ, ℝ)

omit [IsManifold (𝓡∂ (m + 1)) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
theorem contMDiff_rpow_weight {c : M → ℝ} (hc : ContMDiff J Rr ∞ c) (hpos : ∀ x, 0 < c x)
    (b : ℝ) : ContMDiff J Rr ∞ (fun x => c x ^ b) := by
  intro x
  exact (Real.contDiffAt_rpow_const_of_ne (p := b) (hpos x).ne').contMDiffAt.comp x (hc x)

theorem laplace_comp_isometry (g : Metric (m + 1) M) (g' : Metric (m + 1) N) {emb : M → N}
    (hs : ContMDiff J J ∞ emb)
    (hinner : ∀ x (v w : TangentSpace J x),
      g'.inner (emb x) (mfderiv J J emb x v) (mfderiv J J emb x w) = g.inner x v w)
    {u : N → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    laplace g (u ∘ emb) x = laplace g' u (emb x) := by
  rw [laplace_eq_T6 g (hu.comp hs), laplace_eq_T6 g' hu]
  let Φ : TauCeti.WithMetric g → TauCeti.WithMetric g' :=
    fun x => TauCeti.WithMetric.toWithMetric g' (emb x.ofWithMetric)
  have hmd : ∀ x : TauCeti.WithMetric g, ∀ v : TangentSpace J x,
      mfderiv J J Φ x v = mfderiv J J emb x.ofWithMetric v := by
    intro x v
    have hA := (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (g := g) x)
    have hB := ((hs.mdifferentiable (by simp)) x.ofWithMetric).hasMFDerivAt
    have hC := TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := g') (emb x.ofWithMetric)
    have h1 := (HasMFDerivAt.comp x hC (HasMFDerivAt.comp x hB hA)).mfderiv
    change mfderiv J J Φ x v = _
    have : mfderiv J J Φ x = _ := h1
    rw [this]
    rfl
  have hΦinner : ∀ x (v w : TangentSpace J x),
      inner ℝ (mfderiv J J Φ x v) (mfderiv J J Φ x w) = inner ℝ v w := by
    intro x v w
    rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.inner_def, hmd, hmd]
    simp only [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    exact hinner _ v w
  have hΦs : ContMDiff J J ∞ Φ :=
    TauCeti.WithMetric.contMDiff_toWithMetric.comp
      (hs.comp TauCeti.WithMetric.contMDiff_ofWithMetric)
  have hiso : TauCeti.IsLocalRiemannianIsometry J J Φ := by
    refine ⟨hΦs, fun y => ?_, hΦinner⟩
    have hinj : Function.Injective (mfderiv J J Φ y) := by
      intro a b hab
      have h0 : mfderiv J J Φ y (a - b) = 0 := by
        rw [map_sub, hab, sub_self]
      have := hΦinner y (a - b) (a - b)
      rw [h0, inner_zero_left] at this
      have h2 : inner ℝ (a - b) (a - b) = (0 : ℝ) := this.symm
      exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)
    have hsurj : Function.Surjective (mfderiv J J Φ y) := by
      have := LinearMap.injective_iff_surjective
        (f := (mfderiv J J Φ y : E (m + 1) →L[ℝ] E (m + 1)).toLinearMap)
      exact this.1 hinj
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj), rfl⟩
  have hu' : ContMDiff J 𝓘(ℝ, ℝ) ∞ (u ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g' → ℝ) :=
    hu.comp TauCeti.WithMetric.contMDiff_ofWithMetric
  have key := hiso.laplaceBeltrami_comp (u := u ∘ TauCeti.WithMetric.ofWithMetric)
    (x := TauCeti.WithMetric.toWithMetric g x) (hu'.contMDiffAt.of_le (by simp))
  have e2 := T6.lap_ofWM g' hu (Φ (TauCeti.WithMetric.toWithMetric g x))
  have e3 := T6.lap_ofWM g (hu.comp hs) (TauCeti.WithMetric.toWithMetric g x)
  have hcomp : (u ∘ emb) ∘ (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → M) =
      (u ∘ (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g' → N)) ∘ Φ := by
    funext y; simp [Φ]
  rw [hcomp] at e3
  rw [key, e2] at e3
  simpa [Φ] using e3.symm

/-- The weighted Laplace term composes under the conformal scale used in the contract. -/
theorem laplace_conformal_product (hn : 3 ≤ m + 1)
    (g : Metric (m + 1) M) (g' : Metric (m + 1) N) {Φ : M → N}
    (hΦ : ContMDiff J J ∞ Φ) {c : M → ℝ} (hc : ContMDiff J Rr ∞ c) (hpos : ∀ x, 0 < c x)
    (hconf : ∀ x (v w : TangentSpace J x), g'.inner (Φ x) (mfderiv J J Φ x v) (mfderiv J J Φ x w) =
      c x ^ (4 / (((m + 1 : ℕ) : ℝ) - 2)) * g.inner x v w)
    {s : N → ℝ} (hs : ContMDiff J Rr ∞ s) (x : M) :
    laplace g (fun y => c y * s (Φ y)) x =
      s (Φ x) * laplace g c x +
        c x ^ ((((m + 1 : ℕ) : ℝ) + 2) / (((m + 1 : ℕ) : ℝ) - 2)) *
          laplace g' s (Φ x) := by
  let d : ℝ := ((m + 1 : ℕ) : ℝ) - 2
  let b : ℝ := 4 / d
  let f : M → ℝ := fun y => c y ^ b
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast (show 2 < m + 1 by omega))
  have hfs : ContMDiff J Rr ∞ f := contMDiff_rpow_weight hc hpos b
  have hp (y : M) : 0 < f y := Real.rpow_pos_of_pos (hpos y) _
  let G := g.rescale f hfs hp
  have hIso : ∀ y (v w : TangentSpace J y),
      g'.inner (Φ y) (mfderiv J J Φ y v) (mfderiv J J Φ y w) = G.inner y v w := by
    intro y v w
    rw [Bundle.ContMDiffRiemannianMetric.rescale_inner]
    exact hconf y v w
  have hnat := laplace_comp_isometry G g' hΦ hIso hs x
  change laplace g (c * (s ∘ Φ)) x = _
  rw [← hnat, laplace_eq_T6 G (hs.comp hΦ), laplace_eq_T6 g hc, laplace_eq_T6 g (hc.mul (hs.comp hΦ))]
  let := g.rb
  have := g.isContinuousRiemannianBundle
  have := g.isContMDiffRiemannianBundle_one
  have hc2 : ContMDiff J Rr 2 c := hc.of_le (by simp)
  have hs2 : ContMDiff J Rr 2 (s ∘ Φ) := (hs.comp hΦ).of_le (by simp)
  have hfgrad : TauCeti.Manifold.mgradient J f x =
      (b * c x ^ (b - 1)) • TauCeti.Manifold.mgradient J c x :=
    TauCeti.Manifold.mgradient_comp_hasDerivAt (Real.hasDerivAt_rpow_const (Or.inl (hpos x).ne'))
      (hc.mdifferentiableAt (by simp))
  have hcomp := g.laplaceBeltrami_rescale (by simp) hfs hp (hs2 x)
  have hmul := TauCeti.Manifold.laplaceBeltrami_mul (I := J) hc2 hs2 x
  have hdim : (Module.finrank ℝ (E (m + 1)) : ℝ) - 2 = d := by
    simp [d]
  rw [hdim, hfgrad, real_inner_smul_left] at hcomp
  have he : d / (2 * f x) * (b * c x ^ (b - 1)) = 2 * (c x)⁻¹ := by
    have hcP := hpos x
    have hexp : c x ^ (b - 1) = f x * (c x)⁻¹ := by
      rw [Real.rpow_sub hcP, Real.rpow_one, div_eq_mul_inv]
    rw [hexp]
    dsimp only [b]
    field_simp [hd.ne', (hp x).ne', hcP.ne']
    ring
  have hpwr : c x ^ ((((m + 1 : ℕ) : ℝ) + 2) / (((m + 1 : ℕ) : ℝ) - 2)) = f x * c x := by
    calc
      _ = c x ^ (b + 1) := by
        congr 1
        change (((m + 1 : ℕ) : ℝ) + 2) / d = 4 / d + 1
        field_simp [hd.ne']
        dsimp only [d]
        ring
      _ = _ := by rw [Real.rpow_add (hpos x), Real.rpow_one]
  rw [← mul_assoc, he] at hcomp
  change TauCeti.Manifold.laplaceBeltrami J (c * (s ∘ Φ)) x =
    s (Φ x) * TauCeti.Manifold.laplaceBeltrami J c x + _
  change T6.lap G (s ∘ Φ) x = _ at hcomp
  rw [hmul, hpwr, hcomp]
  simp only [Function.comp_apply]
  field_simp [(hp x).ne', (hpos x).ne']
  ring

end LocalCalderon.Global.N10
