module

public import Proof.LocalCalderon.GlobalCapField
public import Proof.LocalCalderon.GlobalCapExt
public import Proof.LocalCalderon.GlobalCapTensor
import Mathlib

/-! # C2/C3, step A: a local smooth inverse of `emb` near each point of its range

At `x`, the chart representative of `emb` is extended across the face by the Seeley
extension; the inverse function theorem makes the extension a local diffeomorphism `F̃`. The
map `Ψ = F̃⁻¹ ∘ e_{emb x}` is smooth on an open neighbourhood `O` of `emb x` in `M`, and on
`range emb ∩ O` it is the chart `e_x` read through `inv`. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.Cap
open Set Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, LocalCalderon.E n)

/-- **Step A.** A smooth local inverse of `emb`, read in the chart at `x`. -/
theorem exists_local_inverse {Γ : Set M} (c : Cap n Γ) (x : M) {N : Set (LocalCalderon.E n)}
    (hN : N ∈ 𝓝 (extChartAt J x x)) :
    ∃ O : Set M, IsOpen O ∧ c.emb x ∈ O ∧ ∃ Ψ : M → LocalCalderon.E n,
      ContMDiffOn J Ie ∞ Ψ O ∧ (∀ y ∈ O, Ψ y ∈ N) ∧
      (∀ y ∈ O, Function.Injective (mfderiv J Ie Ψ y)) ∧
      ∀ x', c.emb x' ∈ O → x' ∈ (extChartAt J x).source ∧ Ψ (c.emb x') = extChartAt J x x' ∧
        ((mfderiv J Ie Ψ (c.emb x')).comp (mfderiv J J c.emb x') :
          LocalCalderon.E n →L[ℝ] LocalCalderon.E n) = mfderiv J Ie (extChartAt J x) x' := by
  classical
  set e := extChartAt J x with he_def
  set q := c.emb x with hq_def
  set e' := extChartAt J q with he'_def
  set a := e x with ha_def
  set f : LocalCalderon.E n → LocalCalderon.E n := e' ∘ c.emb ∘ e.symm with hf_def
  have hemb_cont : Continuous c.emb := c.smooth.continuous
  have hfT : ContDiffOn ℝ ∞ f (e.target ∩ e.symm ⁻¹' (univ ∩ c.emb ⁻¹' e'.source)) :=
    (contMDiffOn_iff.mp (c.smooth.contMDiffOn (s := univ))).2 x q
  have haT : a ∈ e.target := mem_extChartAt_target x
  have haJ : a ∈ range J := extChartAt_target_subset_range x haT
  have hT : e.target ∩ e.symm ⁻¹' (univ ∩ c.emb ⁻¹' e'.source) ∈ 𝓝[range J] a := by
    rw [← nhdsWithin_extChartAt_target_eq_of_mem haT]
    refine inter_mem self_mem_nhdsWithin ?_
    refine ((continuousOn_extChartAt_symm (I := J) x).continuousWithinAt haT).preimage_mem_nhdsWithin ?_
    rw [ha_def, he_def, extChartAt_to_inv, univ_inter]
    exact hemb_cont.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q))
  obtain ⟨u, hu, hau, huT⟩ := mem_nhdsWithin.mp hT
  obtain ⟨F, r, hr, hball, hF, hFf⟩ :=
    exists_contDiff_extension_halfSpace (f := f) (a := a) (s := u) (hfT.mono huT)
      (hu.mem_nhds hau)
  -- the derivative of `F` at `a` is the differential of `emb`
  have hFa : fderiv ℝ F a = mfderiv J J c.emb x := by
    have hmd : MDifferentiableAt J J c.emb x := (c.smooth x).mdifferentiableAt (by simp)
    rw [hmd.mfderiv]
    have hev : F =ᶠ[𝓝[range J] a] f := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hr),
        self_mem_nhdsWithin] with z hz1 hz2
      exact hFf ⟨hz1, hz2⟩
    rw [← (hF.differentiable (by simp) a).fderivWithin ((J).uniqueDiffOn a haJ),
      hev.fderivWithin_eq (hFf ⟨Metric.mem_ball_self hr, haJ⟩)]
    rfl
  have hinj : Function.Injective (fderiv ℝ F a) := by
    rw [hFa]; exact mfderiv_emb_injective c x
  have hsurj : Function.Surjective (fderiv ℝ F a) :=
    LinearMap.surjective_of_injective (f := (fderiv ℝ F a : LocalCalderon.E n →L[ℝ] LocalCalderon.E n).toLinearMap) hinj
  let L : LocalCalderon.E n ≃L[ℝ] LocalCalderon.E n :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ F a)
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have hL : (L : LocalCalderon.E n →L[ℝ] LocalCalderon.E n) = fderiv ℝ F a := rfl
  have hstrict : HasStrictFDerivAt F (L : LocalCalderon.E n →L[ℝ] LocalCalderon.E n) a := by
    rw [hL]
    exact hF.contDiffAt.hasStrictFDerivAt (hF.differentiable (by simp) a).hasFDerivAt (by simp)
  set Φ := hstrict.toOpenPartialHomeomorph F
  -- the set where `dF` is invertible
  set U₁ : Set (LocalCalderon.E n) :=
    fderiv ℝ F ⁻¹' range ((↑) : (LocalCalderon.E n ≃L[ℝ] LocalCalderon.E n) →
      LocalCalderon.E n →L[ℝ] LocalCalderon.E n)
  have hU₁ : IsOpen U₁ := ContinuousLinearEquiv.isOpen.preimage (hF.continuous_fderiv (by simp))
  have haU₁ : a ∈ U₁ := ⟨L, hL⟩
  obtain ⟨N₀, hN₀N, hN₀, haN₀⟩ := mem_nhds_iff.mp hN
  set B := U₁ ∩ Metric.ball a r ∩ N₀
  have hB : IsOpen B := (hU₁.inter Metric.isOpen_ball).inter hN₀
  set Φ' := Φ.restrOpen B hB
  have hΦ'src : Φ'.source = Φ.source ∩ B := Φ.restrOpen_source B hB
  have hΦ'coe : ∀ z, Φ' z = F z := fun z => rfl
  have haΦ' : a ∈ Φ'.source := by
    rw [hΦ'src]
    exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, ⟨haU₁, Metric.mem_ball_self hr⟩, haN₀⟩
  have hsrcB : ∀ z ∈ Φ'.source, z ∈ B := fun z hz => by rw [hΦ'src] at hz; exact hz.2
  -- the inverse is smooth on the target
  have hGsmooth : ContDiffOn ℝ ∞ Φ'.symm Φ'.target := by
    intro z hz
    have hsrc : Φ'.symm z ∈ U₁ := (hsrcB _ (Φ'.map_target hz)).1.1
    obtain ⟨Lz, hLz⟩ := hsrc
    have hder : HasFDerivAt Φ' (Lz : LocalCalderon.E n →L[ℝ] LocalCalderon.E n) (Φ'.symm z) := by
      rw [hLz]; exact (hF.differentiable (by simp) _).hasFDerivAt
    exact (Φ'.contDiffAt_symm hz hder hF.contDiffAt).contDiffWithinAt
  set Ψ : M → LocalCalderon.E n := Φ'.symm ∘ e' with hΨ_def
  set O₀ := e'.source ∩ e' ⁻¹' Φ'.target
  have hO₀ : IsOpen O₀ := isOpen_extChartAt_preimage' q Φ'.open_target
  have hΨ : ContMDiffOn J Ie ∞ Ψ O₀ := by
    have h1 : ContMDiffOn Ie Ie ∞ Φ'.symm Φ'.target := contMDiffOn_iff_contDiffOn.mpr hGsmooth
    have h2 : ContMDiffOn J Ie ∞ e' e'.source := by
      have := contMDiffOn_extChartAt (I := J) (x := q) (n := ∞)
      rwa [← extChartAt_source (I := J)] at this
    exact h1.comp (h2.mono inter_subset_left) (fun y hy => hy.2)
  -- the neighbourhood `N₁` of `x` where `F ∘ e = e' ∘ emb`
  set N₁ := (e.source ∩ e ⁻¹' Φ'.source) ∩ c.emb ⁻¹' e'.source
  have hN₁ : IsOpen N₁ := (isOpen_extChartAt_preimage' x Φ'.open_source).inter
    ((isOpen_extChartAt_source q).preimage hemb_cont)
  have hxN₁ : x ∈ N₁ := ⟨⟨mem_extChartAt_source x, haΦ'⟩, mem_extChartAt_source q⟩
  have hkey : ∀ x'' ∈ N₁, e' (c.emb x'') = F (e x'') := by
    intro x'' hx''
    have hball' : e x'' ∈ Metric.ball a r := (hsrcB _ hx''.1.2).1.2
    have hJ : e x'' ∈ range J := extChartAt_target_subset_range x (e.map_source hx''.1.1)
    rw [hFf ⟨hball', hJ⟩]
    simp only [hf_def, Function.comp, e.left_inv hx''.1.1]
  have hΨemb : ∀ x'' ∈ N₁, c.emb x'' ∈ O₀ ∧ Ψ (c.emb x'') = e x'' := by
    intro x'' hx''
    have h := hkey x'' hx''
    refine ⟨⟨hx''.2, ?_⟩, ?_⟩
    · show e' (c.emb x'') ∈ Φ'.target
      rw [h, ← hΦ'coe]; exact Φ'.map_source hx''.1.2
    · show Φ'.symm (e' (c.emb x'')) = e x''
      rw [h, ← hΦ'coe]; exact Φ'.left_inv hx''.1.2
  have hqO₀ : q ∈ O₀ := (hΨemb x hxN₁).1
  -- shrink by continuity of `inv` on the range
  have hinvc : ContinuousWithinAt c.inv (range c.emb) q :=
    (c.inv_smooth q ⟨x, rfl⟩).continuousWithinAt
  have hpre : c.inv ⁻¹' N₁ ∈ 𝓝[range c.emb] q :=
    hinvc.preimage_mem_nhdsWithin (by rw [hq_def, c.left_inv x]; exact hN₁.mem_nhds hxN₁)
  obtain ⟨W₀, hW₀, hqW₀, hW₀sub⟩ := mem_nhdsWithin.mp hpre
  refine ⟨O₀ ∩ W₀, hO₀.inter hW₀, ⟨hqO₀, hqW₀⟩, Ψ, hΨ.mono inter_subset_left, ?_, ?_, ?_⟩
  · intro y hy
    exact hN₀N (hsrcB _ (Φ'.map_target hy.1.2)).2
  · intro y hy
    have hyO : y ∈ O₀ := hy.1
    have hz : e' y ∈ Φ'.target := hyO.2
    have hGd : DifferentiableAt ℝ Φ'.symm (e' y) :=
      (hGsmooth.contDiffAt (Φ'.open_target.mem_nhds hz)).differentiableAt (by simp)
    have he'd : MDifferentiableAt J Ie e' y := mdifferentiableAt_extChartAt (by
      rw [← extChartAt_source (I := J)]; exact hyO.1)
    have hcomp : mfderiv J Ie Ψ y = (mfderiv Ie Ie Φ'.symm (e' y)).comp (mfderiv J Ie e' y) :=
      mfderiv_comp y hGd.mdifferentiableAt he'd
    have hG1 : Function.Injective (fderiv ℝ Φ'.symm (e' y)) := by
      have hev : (F ∘ Φ'.symm) =ᶠ[𝓝 (e' y)] id := by
        filter_upwards [Φ'.open_target.mem_nhds hz] with w hw
        exact Φ'.right_inv hw
      have hFd : DifferentiableAt ℝ F (Φ'.symm (e' y)) := hF.differentiable (by simp) _
      have h1 := fderiv_comp (e' y) hFd hGd
      rw [hev.fderiv_eq, fderiv_id] at h1
      intro v w hvw
      have h2 : (fderiv ℝ F (Φ'.symm (e' y)) ∘L fderiv ℝ Φ'.symm (e' y)) v =
          (fderiv ℝ F (Φ'.symm (e' y)) ∘L fderiv ℝ Φ'.symm (e' y)) w := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]
      rwa [← h1] at h2
    have he'1 : Function.Injective (mfderiv J Ie e' y) := by
      obtain ⟨Le, hLe⟩ := isInvertible_mfderiv_extChartAt (I := J) (x := q) hyO.1
      rw [← hLe]; exact Le.injective
    rw [hcomp]
    intro v w hvw
    apply he'1
    apply hG1
    have := hvw
    rw [← mfderiv_eq_fderiv']
    exact this
  · intro x' hx'
    have hx'N₁ : x' ∈ N₁ := by
      have := hW₀sub ⟨hx'.2, x', rfl⟩
      simpa [mem_preimage, c.left_inv x'] using this
    refine ⟨hx'N₁.1.1, (hΨemb x' hx'N₁).2, ?_⟩
    have hev : Ψ ∘ c.emb =ᶠ[𝓝 x'] e := by
      filter_upwards [hN₁.mem_nhds hx'N₁] with z hz using (hΨemb z hz).2
    have hmem := (hΨemb x' hx'N₁).1
    have hΨd : MDifferentiableAt J Ie Ψ (c.emb x') :=
      ((hΨ _ hmem).contMDiffAt (hO₀.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hembd : MDifferentiableAt J J c.emb x' := (c.smooth x').mdifferentiableAt (by simp)
    exact (mfderiv_comp x' hΨd hembd).symm.trans hev.mfderiv_eq

end LocalCalderon.Global.Cap
