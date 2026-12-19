module

public import Proof.LocalCalderon.GlobalT12NormalCoordinates
import Proof.LocalCalderon.SmoothDensityApprox
import Proof.LocalCalderon.CollarD1Tools
import Mathlib

/-! # T12: choose compact product collars inside a flow chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter Set MeasureTheory
open scoped Topology ContDiff
open LocalCalderon.Global.Cap

variable {n : ℕ} [NeZero n]

theorem isCompact_normalBox {I : Set ℝ} {U : Set (Zt n)}
    (hI : IsCompact I) (hU : IsCompact U) : IsCompact (normalBox I U) := by
  change IsCompact ((normalSplit n).symm ⁻¹' (I ×ˢ U))
  rw [← (normalSplit n).image_eq_preimage_symm]
  exact (hI.prod hU).image (normalSplit n).continuous

theorem exists_normalBox_mem_subset_nhds {a : E n} (ha : a 0 = 0) {V : Set (E n)}
    (hV : V ∈ 𝓝 a) :
    ∃ (r : ℝ) (z : Zt n), 0 < r ∧ a ∈ normalBox (Ioo (-r) r) (Metric.ball z r) ∧
      normalBox (Icc (-r) r) (Metric.closedBall z r) ⊆ V := by
  let e := normalSplit n
  let p := e.symm a
  let z := p.2
  have hp : p = (0, z) := Prod.ext ha rfl
  have hP : e ⁻¹' V ∈ 𝓝 p :=
    e.continuous.continuousAt.preimage_mem_nhds (by simpa [p] using hV)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hP
  refine ⟨r, z, hr, ?_, ?_⟩
  · change p ∈ Ioo (-r) r ×ˢ Metric.ball z r
    rw [hp]
    exact ⟨⟨neg_lt_zero.mpr hr, hr⟩, Metric.mem_ball_self hr⟩
  · intro x hx
    have hx' : e.symm x ∈ Metric.closedBall p r := by
      rw [Metric.mem_closedBall, hp, Prod.dist_eq, max_le_iff, Real.dist_eq, sub_zero]
      exact ⟨abs_le.mpr hx.1, hx.2⟩
    have := hball hx'
    change e (e.symm x) ∈ V at this
    rwa [e.apply_symm_apply] at this

/-- Local smoothing by a compact cutoff preserves the given map on an open neighborhood
of the center. -/
theorem exists_globally_smooth_eqOn_nhds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : E n} {O : Set (E n)} (hO : IsOpen O) (ha : a ∈ O)
    {f : E n → F} (hf : ContDiffOn ℝ ∞ f O) :
    ∃ (g : E n → F) (U : Set (E n)), IsOpen U ∧ a ∈ U ∧ U ⊆ O ∧
      ContDiff ℝ ∞ g ∧ EqOn g f U := by
  obtain ⟨χ, hχ, hχ₁, _, hχO, _⟩ :=
    SmoothDens.exists_cutoff isCompact_singleton hO (singleton_subset_iff.2 ha)
  have hχ' : ∀ᶠ x in 𝓝 a, χ x = 1 := by simpa using hχ₁
  obtain ⟨U, hU₁, hUopen, hUa⟩ := mem_nhds_iff.1 (inter_mem (hO.mem_nhds ha) hχ')
  refine ⟨fun x => χ x • f x, U, hUopen, hUa, fun x hx => (hU₁ hx).1,
    Thm21.Geom.Construct.contDiff_smul_of_tsupport hO hf hχ hχO, fun x hx => ?_⟩
  change χ x • f x = f x
  rw [show χ x = 1 from (hU₁ hx).2, one_smul]

/-- Cut off both maps of a smooth local change of variables without altering the
inverse identities on smaller open sets. -/
theorem exists_globalized_local_inverse {a : E n} {O : Set (E n)} (hO : IsOpen O) (ha : a ∈ O)
    {f f' : E n → E n} (hf : ContDiffOn ℝ ∞ f O) (hW : IsOpen (f '' O))
    (hf' : ContDiffOn ℝ ∞ f' (f '' O)) (hleft : ∀ x ∈ O, f' (f x) = x) :
    ∃ (F G : E n → E n) (U V : Set (E n)), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
      IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ U ⊆ O ∧ V ⊆ f '' O ∧
      EqOn F f U ∧ EqOn G f' V ∧ MapsTo F U V ∧ MapsTo G V U ∧
      (∀ x ∈ U, G (F x) = x) ∧ (∀ y ∈ V, F (G y) = y) ∧
      (∀ x ∈ U, (fderiv ℝ F x).det ≠ 0) ∧ (∀ y ∈ V, (fderiv ℝ G y).det ≠ 0) := by
  obtain ⟨F, U₀, hU₀, haU₀, hU₀O, hF, hFf⟩ := exists_globally_smooth_eqOn_nhds hO ha hf
  obtain ⟨G, V₀, hV₀, hbV₀, hV₀W, hG, hGf⟩ :=
    exists_globally_smooth_eqOn_nhds hW (mem_image_of_mem f ha) hf'
  let U := U₀ ∩ f ⁻¹' V₀
  let V := (f '' O) ∩ f' ⁻¹' U
  have hU : IsOpen U := (hf.continuousOn.mono hU₀O).isOpen_inter_preimage hU₀ hV₀
  have hV : IsOpen V := hf'.continuousOn.isOpen_inter_preimage hW hU
  have hUO : U ⊆ O := inter_subset_left.trans hU₀O
  have hleft' (x : E n) (hx : x ∈ U) : f x ∈ V := by
    refine ⟨mem_image_of_mem f (hUO hx), ?_⟩
    change f' (f x) ∈ U
    rwa [hleft x (hUO hx)]
  have hr (y : E n) (hy : y ∈ V) : f (f' y) = y := by
    obtain ⟨x, hx, rfl⟩ := hy.1
    rw [hleft x hx]
  have hVV₀ : V ⊆ V₀ := by
    intro y hy
    have hy' : f (f' y) ∈ V₀ := hy.2.2
    rwa [hr y hy] at hy'
  have hFmap : MapsTo F U V := fun x hx => (hFf hx.1).symm ▸ hleft' x hx
  have hGmap : MapsTo G V U := fun y hy => (hGf (hVV₀ hy)).symm ▸ hy.2
  have hGF (x : E n) (hx : x ∈ U) : G (F x) = x := by
    rw [hFf hx.1, hGf hx.2, hleft x (hUO hx)]
  have hFG (y : E n) (hy : y ∈ V) : F (G y) = y := by
    rw [hGf (hVV₀ hy), hFf hy.2.1, hr y hy]
  refine ⟨F, G, U, V, hF, hG, hU, hV, ⟨haU₀, hbV₀⟩, hUO, inter_subset_left,
    hFf.mono inter_subset_left, hGf.mono hVV₀, hFmap, hGmap, hGF, hFG, ?_, ?_⟩
  · intro x hx
    have heq : G ∘ F =ᶠ[𝓝 x] id := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hGF y hy
    have hd := ((hG.differentiable (by simp) (F x)).hasFDerivAt.comp x
      (hF.differentiable (by simp) x).hasFDerivAt).congr_of_eventuallyEq heq.symm
    have he := congrArg ContinuousLinearMap.det (hd.unique (hasFDerivAt_id x))
    change LinearMap.det (_ ∘ₗ _) = LinearMap.det (LinearMap.id : E n →ₗ[ℝ] E n) at he
    rw [LinearMap.det_comp, LinearMap.det_id] at he
    exact right_ne_zero_of_mul (he.trans_ne one_ne_zero)
  · intro y hy
    have heq : F ∘ G =ᶠ[𝓝 y] id := by
      filter_upwards [hV.mem_nhds hy] with x hx
      exact hFG x hx
    have hd := ((hF.differentiable (by simp) (G y)).hasFDerivAt.comp y
      (hG.differentiable (by simp) y).hasFDerivAt).congr_of_eventuallyEq heq.symm
    have he := congrArg ContinuousLinearMap.det (hd.unique (hasFDerivAt_id y))
    change LinearMap.det (_ ∘ₗ _) = LinearMap.det (LinearMap.id : E n →ₗ[ℝ] E n) at he
    rw [LinearMap.det_comp, LinearMap.det_id] at he
    exact right_ne_zero_of_mul (he.trans_ne one_ne_zero)

end LocalCalderon.Global.T12
