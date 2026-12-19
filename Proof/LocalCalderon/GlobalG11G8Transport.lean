module

-- Adapted from writers/global-g8-2/Proof/LocalCalderon/GlobalG8Transport.lean (anisotropic-calderon-linearizations)

public import Proof.LocalCalderon.GlobalG11G8BdryIter
public import Proof.LocalCalderon.GlobalG6ZeroExt
import Mathlib
import TauCeti.Analysis.Sobolev.Wkp.LinearIsometry

/-! **G8, transport.** The boundary bootstrap `bdry_bdd`, stated on the normal half-space of
`ℝ × E`, transported to the chart half-space `{y | 0 < y 0}` of `E n` along the linear isometry
`lineOrthogonalIsometry (axis 0)`. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G8
open TauCeti MeasureTheory Set TopologicalSpace Filter Module LocalCalderon.G6
open scoped ENNReal NNReal InnerProductSpace ContDiff

variable {n : ℕ} [NeZero n]

/-- Zero boundary values on `U`, for a function on an open subset of `E n`. -/
def ZeroE (Ω U : Opens (E n)) (u : Wkp (volume : Measure (E n)) Ω 2 2) : Prop :=
  ∀ ψ : E n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    ∃ v : W1p0 (volume : Measure (E n)) Ω 2,
      W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set (E n))]
        fun x => ψ x * Wkp.value 2 u x

theorem norm_axis0 : ‖(axis (0 : Fin n) : E n)‖ = 1 := by
  simp [axis]

/-- The coordinate isometry. -/
abbrev LL (n : ℕ) [NeZero n] :
    WithLp 2 (ℝ × (ℝ ∙ (axis (0 : Fin n) : E n))ᗮ) ≃ₗᵢ[ℝ] E n :=
  lineOrthogonalIsometry (axis (0 : Fin n) : E n) norm_axis0

theorem preimage_LL_Hn :
    (LL n) ⁻¹' (Hn n : Set (E n)) =
      (normalHalfSpace (E := (ℝ ∙ (axis (0 : Fin n) : E n))ᗮ) 0 : Set _) := by
  ext x
  have h := lineOrthogonalIsometry_symm_fst (axis (0 : Fin n) : E n) norm_axis0 (LL n x)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  simp only [mem_preimage, SetLike.mem_coe, mem_normalHalfSpace, h]
  rw [← real_inner_comm, ← mem_Hn_iff]

theorem bdry_bdd_E {ι : Type*} [Fintype ι] {Ω U : Opens (E n)}
    (hΩU : (Ω : Set (E n)) ∩ U = (Hn n : Set (E n)) ∩ U)
    {A : E n → E n →L[ℝ] E n} (hA : AEStronglyMeasurable A (volume.restrict (Ω : Set (E n))))
    (hcont : ∀ x ∈ U, ContinuousWithinAt A Ω x)
    (hell : ∀ x ∈ U, x ∈ closure (Ω : Set (E n)) →
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (u : ι → Wkp (volume : Measure (E n)) Ω 2 2) (hu0 : ∀ l, ZeroE Ω U (u l))
    (f : ι → E n → ℝ) (hfm : ∀ l, AEStronglyMeasurable (f l) (volume.restrict (Ω : Set (E n))))
    (htr : ∀ l, ∀ᵐ x ∂(volume.restrict (Ω : Set (E n))),
      traceCLM ℝ (E n) (A x ∘L Wkp.iteratedGradient 1 (u l) x) = f l x)
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : Dom C (Ω : Set (E n)) (fun k => Wkp.value 2 (u k)) (fun k => grad (u k)) f)
    {x₀ : E n} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, _root_.Metric.ball x₀ r ⊆ U ∧ ∃ B : ℝ, ∀ l, ∀ᵐ x ∂(volume.restrict
        ((Ω ⊓ ⟨_root_.Metric.ball x₀ r, _root_.Metric.isOpen_ball⟩ : Opens (E n)) : Set (E n))),
        |Wkp.value 2 (u l) x| ≤ B := by
  let e := LL n
  let V := WithLp 2 (ℝ × (ℝ ∙ (axis (0 : Fin n) : E n))ᗮ)
  let Ω' : Opens V := ⟨e ⁻¹' Ω, Ω.isOpen.preimage e.continuous⟩
  let U' : Opens V := ⟨e ⁻¹' U, U.isOpen.preimage e.continuous⟩
  have he : MeasurePreserving e (volume : Measure V) (volume : Measure (E n)) :=
    e.measurePreserving
  have heΩ : MeasurePreserving e (volume.restrict (Ω' : Set V)) (volume.restrict (Ω : Set (E n))) :=
    he.restrict_preimage Ω.isOpen.measurableSet
  have hΩU' : (Ω' : Set V) ∩ U' =
      (normalHalfSpace (E := (ℝ ∙ (axis (0 : Fin n) : E n))ᗮ) 0 : Set V) ∩ U' := by
    change e ⁻¹' Ω ∩ e ⁻¹' U = _
    rw [← preimage_inter, hΩU, preimage_inter, preimage_LL_Hn]
    rfl
  let A' : V → V →L[ℝ] V := fun x => e.symm.toContinuousLinearMap ∘L A (e x) ∘L e.toContinuousLinearMap
  let f' := fun l => f l ∘ e
  let u' := fun l => Wkp.compLinearIsometryEquiv he (U := Ω') (W := Ω) rfl 2 (u l)
  have hcontLin : Continuous (fun Q : E n →L[ℝ] E n =>
      e.symm.toContinuousLinearMap ∘L Q ∘L e.toContinuousLinearMap) := by fun_prop
  have hA' : AEStronglyMeasurable A' (volume.restrict (Ω' : Set V)) :=
    hcontLin.comp_aestronglyMeasurable (hA.comp_measurePreserving heΩ)
  have hcont' : ∀ x ∈ U', ContinuousWithinAt A' Ω' x := fun x hx =>
    hcontLin.continuousAt.comp_continuousWithinAt
      ((hcont (e x) hx).comp e.continuous.continuousWithinAt (fun _ hy => hy))
  have hell' : ∀ x ∈ U', x ∈ closure (Ω' : Set V) →
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A' x ξ, ξ⟫_ℝ := by
    intro x hx hxc
    have hex : e x ∈ closure (Ω : Set (E n)) := by
      change x ∈ closure (e.toHomeomorph ⁻¹' (Ω : Set (E n))) at hxc
      rw [← e.toHomeomorph.preimage_closure] at hxc
      exact hxc
    obtain ⟨lam, hlam, hq⟩ := hell (e x) hx hex
    refine ⟨lam, hlam, fun ξ => ?_⟩
    calc
      _ = lam * ‖e ξ‖ ^ 2 := by rw [e.norm_map]
      _ ≤ ⟪A (e x) (e ξ), e ξ⟫_ℝ := hq _
      _ = _ := by
        change ⟪A (e x) (e ξ), e ξ⟫_ℝ = ⟪e.symm (A (e x) (e ξ)), ξ⟫_ℝ
        rw [← e.inner_map_map, e.apply_symm_apply]
  have huv (l) : (Wkp.value 2 (u' l) : V → ℝ) =ᵐ[volume.restrict (Ω' : Set V)]
      fun x => Wkp.value 2 (u l) (e x) := Wkp.value_compLinearIsometryEquiv_ae he rfl 2 (u l)
  have hug (l) : (grad (u' l) : V → V) =ᵐ[volume.restrict (Ω' : Set V)]
      fun x => e.symm (grad (u l) (e x)) := by
    change (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u' l)) : V → V) =ᵐ[_] _
    dsimp only [u']
    rw [Wkp.lowerOrder_compLinearIsometryEquiv]
    simpa only [LinearIsometryEquiv.iteratedGradientCongr_zero] using
      (Wkp.iteratedGradient_compLinearIsometryEquiv_ae he (U := Ω') rfl 0 (Wkp.lowerOrder 1 (u l)))
  have hUH (l) := Wkp.iteratedGradient_compLinearIsometryEquiv_ae he (U := Ω') rfl 1 (u l)
  have htr' : ∀ l, ∀ᵐ x ∂(volume.restrict (Ω' : Set V)),
      traceCLM ℝ V (A' x ∘L Wkp.iteratedGradient 1 (u' l) x) = f' l x := by
    intro l
    filter_upwards [hUH l, heΩ.quasiMeasurePreserving.ae (htr l)] with x hx ht
    rw [hx, LinearIsometryEquiv.iteratedGradientCongr_symm_succ_apply,
      LinearIsometryEquiv.iteratedGradientCongr_zero]
    change traceCLM ℝ V _ = f l (e x)
    rw [← ht]
    simp only [traceCLM_apply]
    rw [← LinearMap.trace_conj' ((A (e x) ∘L Wkp.iteratedGradient 1 (u l) (e x)).toLinearMap)
      e.symm.toLinearEquiv]
    congr 1
    ext ξ
    simp [A', LinearEquiv.conj_apply]
  have hh' : ∀ l, AEStronglyMeasurable (f' l) (volume.restrict (Ω' : Set V)) :=
    fun l => (hfm l).comp_measurePreserving heΩ
  have hdom' : Dom C (Ω' : Set V) (fun k => Wkp.value 2 (u' k)) (fun k => grad (u' k)) f' := by
    intro l
    filter_upwards [ae_all_iff.2 huv, ae_all_iff.2 hug, heΩ.quasiMeasurePreserving.ae (hdom l)] with x hv hg hx
    change |f l (e x)| ≤ C * (1 + ∑ k, (|Wkp.value 2 (u k) (e x)| + ‖grad (u k) (e x)‖)) at hx
    simpa only [f', Function.comp_apply, hv, hg, e.symm.norm_map] using hx
  have hu0' : ∀ l, Zero Ω' U' 2 (u' l) := by
    intro l ψ hψ hc hs
    let ζ := ψ ∘ e.symm
    have hζ : ContDiff ℝ ∞ ζ := hψ.comp e.symm.toContinuousLinearEquiv.contDiff
    have hζs : tsupport ζ = e '' tsupport ψ := by
      rw [show ζ = ψ ∘ e.symm.toHomeomorph from rfl, tsupport_comp_eq_preimage]
      ext x
      constructor
      · intro hx
        exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        change e.symm (e y) ∈ tsupport ψ
        rwa [e.symm_apply_apply]
    have hζc : HasCompactSupport ζ := by rw [HasCompactSupport, hζs]; exact hc.image e.continuous
    have hζU : tsupport ζ ⊆ (U : Set (E n)) := by
      rw [hζs]
      rintro _ ⟨z, hz, rfl⟩
      exact hs hz
    obtain ⟨v, hv⟩ := hu0 l ζ hζ hζc hζU
    let v' := Wkp.compLinearIsometryEquiv he (U := Ω') rfl 1 (v : W1p (volume : Measure (E n)) Ω 2)
    have hmem : v' ∈ w1p0Submodule (volume : Measure V) Ω' 2 := by
      rw [← wkp0Submodule_one]
      apply Wkp.compLinearIsometryEquiv_mem_wkp0Submodule he rfl 1
      rw [wkp0Submodule_one]
      exact v.2
    refine ⟨⟨v', hmem⟩, ?_⟩
    have hv' := Wkp.value_compLinearIsometryEquiv_ae he (U := Ω') rfl 1 (v : W1p (volume : Measure (E n)) Ω 2)
    filter_upwards [hv', heΩ.quasiMeasurePreserving.ae_eq_comp hv, huv l] with x e1 e2 e3
    change W1p.value v' x = _
    have hw1 : Wkp.value 1 v' x = Wkp.value 1 (v : W1p (volume : Measure (E n)) Ω 2) (e x) := e1
    have he1 : W1p.value v' x = W1p.value v.1 (e x) := by
      let w : Wkp (volume : Measure (E n)) Ω 2 1 := v.1
      change W1p.value v' x = W1p.value w (e x)
      change Wkp.value 1 v' x = Wkp.value 1 w (e x) at hw1
      simpa only [Wkp.value_one] using hw1
    have he3 : Wkp.value 2 (u' l) x = Wkp.value 2 (u l) (e x) := e3
    rw [he1, he3]
    simpa [ζ] using e2
  have hdim : 0 < finrank ℝ V := by
    rw [e.toLinearEquiv.finrank_eq]
    simp [NeZero.pos n]
  obtain ⟨r, hr, hrU, B, hB⟩ := bdry_bdd hdim hΩU' (by norm_num : (1 : ℝ≥0∞) < 2)
    (by norm_num) hA' hcont' hell' u' hu0' f' hh' htr' hC hdom'
    (x₀ := e.symm x₀) (by simpa [U'] using hx₀)
  have hrU' : _root_.Metric.ball x₀ r ⊆ U := by
    intro x hx
    have hxin : e.symm x ∈ _root_.Metric.ball (e.symm x₀) r := by
      simpa only [_root_.Metric.mem_ball, e.symm.dist_map] using hx
    have := hrU hxin
    simpa [U'] using this
  refine ⟨r, hr, hrU', B, fun l => ?_⟩
  let b : Opens (E n) := ⟨_root_.Metric.ball x₀ r, _root_.Metric.isOpen_ball⟩
  let b' : Opens V := ⟨_root_.Metric.ball (e.symm x₀) r, _root_.Metric.isOpen_ball⟩
  have hpre : e ⁻¹' ((Ω ⊓ b : Opens (E n)) : Set (E n)) = ((Ω' ⊓ b' : Opens V) : Set V) := by
    ext x
    change (e x ∈ (Ω : Set (E n)) ∧ dist (e x) x₀ < r) ↔
      (e x ∈ (Ω : Set (E n)) ∧ dist x (e.symm x₀) < r)
    have hd := e.dist_map x (e.symm x₀)
    rw [e.apply_symm_apply] at hd
    rw [hd]
  have heB : MeasurePreserving e (volume.restrict ((Ω' ⊓ b' : Opens V) : Set V))
      (volume.restrict ((Ω ⊓ b : Opens (E n)) : Set (E n))) :=
    hpre ▸ he.restrict_preimage (Ω ⊓ b).isOpen.measurableSet
  have ht : ∀ᵐ x ∂volume.restrict ((Ω' ⊓ b' : Opens V) : Set V),
      |Wkp.value 2 (u l) (e x)| ≤ B := by
    filter_upwards [hB l, ae_restrict_of_ae_restrict_of_subset inter_subset_left (huv l)] with x hx he'
    rwa [he'] at hx
  rw [← heB.map_eq]
  exact e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff.2 ht

end LocalCalderon.G8
