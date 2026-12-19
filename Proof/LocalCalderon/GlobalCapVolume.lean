module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.Divergence
public import Proof.LocalCalderon.GaugeSufficiencyVolume
import Mathlib
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry

/-! # C4: the metric volume of the enlarged manifold restricts to that of `M`

Tau Ceti's `riemannianVolume_map_eq_restrict_range_of_inner_mfderiv` applied to the injective
isometric embedding `emb : (M, g) → (M, g')`, read on the `WithMetric` copies. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.Cap
open Bundle Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

section Vol

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

theorem tauCetiVolume_eq_map (g : Metric (m + 1) M) :
    LocalCalderon.tauCetiVolume g =
      (TauCeti.riemannianVolume (𝓡∂ (m + 1)) (TauCeti.WithMetric g)).map
        TauCeti.WithMetric.ofWithMetric := by
  letI inst : RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (m + 1)) x) :=
    ⟨g.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1)))
    (fun y : M => TangentSpace (𝓡∂ (m + 1)) y) := g.isContinuousRiemannianBundle
  have h := (TauCeti.WithMetric.riemannianIsometry g).measurePreserving_riemannianVolume
  have hcoe : ⇑(TauCeti.WithMetric.riemannianIsometry g) =
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → M) :=
    TauCeti.WithMetric.coe_riemannianIsometry g
  have := h.map_eq
  rw [hcoe] at this
  exact this.symm

theorem tauCetiVolume_restrict_range (g g' : Metric (m + 1) M) {emb : M → M}
    (hs : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ emb) (hinj : Function.Injective emb)
    (hinner : ∀ x (v w : TangentSpace (𝓡∂ (m + 1)) x),
      g'.inner (emb x) (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) emb x v)
        (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) emb x w) = g.inner x v w) :
    (LocalCalderon.tauCetiVolume g').restrict (range emb) =
      (LocalCalderon.tauCetiVolume g).map emb := by
  let I := 𝓡∂ (m + 1)
  let Φ : TauCeti.WithMetric g → TauCeti.WithMetric g' :=
    fun x => TauCeti.WithMetric.toWithMetric g' (emb x.ofWithMetric)
  have hmd : ∀ x : TauCeti.WithMetric g, ∀ v : TangentSpace I x,
      mfderiv I I Φ x v = mfderiv I I emb x.ofWithMetric v := by
    intro x v
    have hA := (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (g := g) x)
    have hB := ((hs.mdifferentiable (by simp)) x.ofWithMetric).hasMFDerivAt
    have hC := TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := g') (emb x.ofWithMetric)
    have h1 := (HasMFDerivAt.comp x hC (HasMFDerivAt.comp x hB hA)).mfderiv
    change mfderiv I I Φ x v = _
    have : mfderiv I I Φ x = _ := h1
    rw [this]
    rfl
  have hΦinj : Function.Injective Φ := fun x y h => by
    apply TauCeti.WithMetric.ofWithMetric_injective
    exact hinj (TauCeti.WithMetric.toWithMetric_injective _ h)
  have hΦinner : ∀ x (v w : TangentSpace I x),
      inner ℝ (mfderiv I I Φ x v) (mfderiv I I Φ x w) = inner ℝ v w := by
    intro x v w
    rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.inner_def, hmd, hmd]
    simp only [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    have e1 : ∀ u : TangentSpace I (Φ x).ofWithMetric,
        mfderiv I I (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g' → M) (Φ x) u = u :=
      fun u => TauCeti.WithMetric.mfderiv_ofWithMetric_apply (Φ x) u
    erw [e1, e1]
    exact hinner _ v w
  have key := TauCeti.riemannianVolume_map_eq_restrict_range_of_inner_mfderiv (I := I) (I' := I)
    (Φ := Φ) hΦinj hΦinner rfl
  rw [tauCetiVolume_eq_map g, tauCetiVolume_eq_map g']
  have ho := TauCeti.WithMetric.measurableEmbedding_ofWithMetric (g := g)
  have ho' := TauCeti.WithMetric.measurableEmbedding_ofWithMetric (g := g')
  have hemb : Measurable emb := hs.continuous.measurable
  rw [ho'.restrict_map, Measure.map_map hemb ho.measurable]
  have hcomp : emb ∘ TauCeti.WithMetric.ofWithMetric =
      TauCeti.WithMetric.ofWithMetric ∘ Φ := by
    funext x; simp [Φ]
  have hpre : (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g' → M) ⁻¹' range emb
      = range Φ := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨TauCeti.WithMetric.toWithMetric g x, by simp [Φ, hx]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.ofWithMetric, rfl⟩
  rw [hcomp, hpre, ← key, Measure.map_map ho'.measurable (by
    have : Measurable Φ := by
      have : Continuous Φ := (TauCeti.WithMetric.continuous_toWithMetric (g := g')).comp
        (hs.continuous.comp TauCeti.WithMetric.continuous_ofWithMetric)
      exact this.measurable
    exact this)]

end Vol

end LocalCalderon.Global.Cap

namespace LocalCalderon.Global
open scoped ContDiff Manifold

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- C4. Metric volume of the enlarged manifold restricts to that of `M`. -/
theorem capVolume : capVolumeStmt n M := by
  intro _ _ _ _ _ _ Γ c g g' μ μ' hμ hμ' hg
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  rw [hμ.eq_tauCetiVolume, hμ'.eq_tauCetiVolume]
  exact Cap.tauCetiVolume_restrict_range g g' c.smooth c.left_inv.injective hg

end LocalCalderon.Global
