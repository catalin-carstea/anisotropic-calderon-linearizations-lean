module

public import Proof.LocalCalderon.GlobalDefs
import Mathlib

/-! # C2/C3, step 0: tensor fields read in charts

A `PullOp n W` is a smooth natural pull-back of `W`-valued tensors along linear maps of
`E n` (`W = E n →L ℂ` for one-forms, `W = E n →L E n →L ℝ` for bilinear forms). A field
`s : M → W` (using `TangentSpace J x = E n`) is smooth on `O` if its chart representatives
`P (d e_p⁻¹) (s ∘ e_p⁻¹)` are smooth on `e_p.target ∩ e_p⁻¹ O` for every chart `e_p`. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.Cap
open Set Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]

/-- A smooth natural pull-back of `W`-valued tensors along linear maps of `E n`. -/
structure PullOp (n : ℕ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  P : (LocalCalderon.E n →L[ℝ] LocalCalderon.E n) → W →L[ℝ] W
  smooth : ContDiff ℝ ∞ P
  comp : ∀ L L' β, P (L.comp L') β = P L' (P L β)
  id : ∀ β, P (ContinuousLinearMap.id ℝ _) β = β

/-- `mfderivWithin` between model vector spaces, without the tangent-space casts. -/
theorem mfderivWithin_eq_fderivWithin' {f : LocalCalderon.E n → LocalCalderon.E n}
    {s : Set (LocalCalderon.E n)} {x : LocalCalderon.E n} :
    (mfderivWithin 𝓘(ℝ, LocalCalderon.E n) 𝓘(ℝ, LocalCalderon.E n) f s x :
      LocalCalderon.E n →L[ℝ] LocalCalderon.E n) = fderivWithin ℝ f s x := by
  ext v
  rw [mfderivWithin_eq_fderivWithin]
  rfl

theorem mfderiv_eq_fderiv' {f : LocalCalderon.E n → LocalCalderon.E n} {x : LocalCalderon.E n} :
    (mfderiv 𝓘(ℝ, LocalCalderon.E n) 𝓘(ℝ, LocalCalderon.E n) f x :
      LocalCalderon.E n →L[ℝ] LocalCalderon.E n) = fderiv ℝ f x := by
  ext v
  rw [mfderiv_eq_fderiv]
  rfl

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

section Field

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, LocalCalderon.E n)

/-- The frame of the chart at `p` at the chart point `z`, as a linear map. -/
def frameL (p : M) (z : LocalCalderon.E n) : LocalCalderon.E n →L[ℝ] LocalCalderon.E n :=
  mfderivWithin Ie J (extChartAt J p).symm (range J) z

/-- The chart representative of a field. -/
def fieldRep (Pb : PullOp n W) (s : M → W) (p : M) (z : LocalCalderon.E n) : W :=
  Pb.P (frameL p z) (s ((extChartAt J p).symm z))

/-- Smoothness of a field on `O`, read in all charts. -/
def SmoothOn (Pb : PullOp n W) (s : M → W) (O : Set M) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞ (fieldRep Pb s p)
    ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O)

theorem SmoothOn.mono {Pb : PullOp n W} {s : M → W} {O O' : Set M} (h : SmoothOn Pb s O)
    (hO : O' ⊆ O) : SmoothOn Pb s O' := fun p =>
  (h p).mono (inter_subset_inter_right _ (preimage_mono hO))

/-- Pull-back of a Euclidean field `β` along a map `Ψ : M → E n`. -/
def pullField (Pb : PullOp n W) (β : LocalCalderon.E n → W) (Ψ : M → LocalCalderon.E n) : M → W :=
  fun y => Pb.P (mfderiv J Ie Ψ y) (β (Ψ y))

theorem uniqueDiffOn_chartSet (p : M) {O : Set M} (hO : IsOpen O) :
    UniqueDiffOn ℝ ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O) := by
  intro z hz
  have h1 : UniqueDiffWithinAt ℝ (range J) z := (J).uniqueDiffOn z
    ((extChartAt_target_subset_range p) hz.1)
  have h2 : (extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O ∈ 𝓝[range J] z := by
    rw [← nhdsWithin_extChartAt_target_eq_of_mem hz.1]
    exact inter_mem self_mem_nhdsWithin
      ((continuousOn_extChartAt_symm p).continuousWithinAt hz.1 |>.preimage_mem_nhdsWithin
        (hO.mem_nhds hz.2))
  have h3 := h1.inter' h2
  have hsub : (extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O ⊆ range J :=
    fun w hw => extChartAt_target_subset_range p hw.1
  rwa [inter_eq_right.mpr hsub] at h3

theorem chartSet_mem_nhdsWithin (p : M) {O : Set M} (hO : IsOpen O) {z : LocalCalderon.E n}
    (hz : z ∈ (extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O) :
    (extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O ∈ 𝓝[range J] z := by
  rw [← nhdsWithin_extChartAt_target_eq_of_mem hz.1]
  exact inter_mem self_mem_nhdsWithin
    ((continuousOn_extChartAt_symm p).continuousWithinAt hz.1 |>.preimage_mem_nhdsWithin
      (hO.mem_nhds hz.2))

/-- **Pull-back lemma.** A smooth Euclidean field pulled back along a smooth map is smooth.
For `Ψ = e_{p₀}` this is the chart-transition lemma. -/
theorem smoothOn_pullField (Pb : PullOp n W) {β : LocalCalderon.E n → W} (hβ : ContDiff ℝ ∞ β)
    {Ψ : M → LocalCalderon.E n} {O : Set M} (hO : IsOpen O)
    (hΨ : ContMDiffOn J Ie ∞ Ψ O) : SmoothOn Pb (pullField Pb β Ψ) O := by
  intro p
  set e := extChartAt J p
  set t := e.target ∩ e.symm ⁻¹' O
  have hf : ContDiffOn ℝ ∞ (Ψ ∘ e.symm) t := by
    have h := (contMDiffOn_iff.mp hΨ).2 p (0 : LocalCalderon.E n)
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
      preimage_univ, inter_univ, Function.id_comp] at h
    exact h
  have ht : UniqueDiffOn ℝ t := uniqueDiffOn_chartSet p hO
  have hd : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ (Ψ ∘ e.symm) t z) t :=
    hf.fderivWithin ht (by simp)
  have hmain : ContDiffOn ℝ ∞
      (fun z => Pb.P (fderivWithin ℝ (Ψ ∘ e.symm) t z) (β ((Ψ ∘ e.symm) z))) t :=
    (Pb.smooth.comp_contDiffOn hd).clm_apply (hβ.comp_contDiffOn hf)
  refine hmain.congr fun z hz => ?_
  have hzO : e.symm z ∈ O := hz.2
  have hΨd : MDifferentiableAt J Ie Ψ (e.symm z) :=
    ((hΨ _ hzO).contMDiffAt (hO.mem_nhds hzO)).mdifferentiableAt (by simp)
  have hsymm : MDifferentiableWithinAt Ie J e.symm (range J) z :=
    mdifferentiableWithinAt_extChartAt_symm hz.1
  have hU : UniqueMDiffWithinAt Ie (range J) z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      ((J).uniqueDiffOn z ((extChartAt_target_subset_range p) hz.1))
  have hchain : mfderivWithin Ie Ie (Ψ ∘ e.symm) (range J) z =
      (mfderiv J Ie Ψ (e.symm z)).comp (mfderivWithin Ie J e.symm (range J) z) :=
    mfderiv_comp_mfderivWithin z hΨd hsymm hU
  have hdiff : DifferentiableWithinAt ℝ (Ψ ∘ e.symm) t z :=
    (hf.differentiableOn (by simp)) z hz
  have hrange : fderivWithin ℝ (Ψ ∘ e.symm) (range J) z = fderivWithin ℝ (Ψ ∘ e.symm) t z :=
    fderivWithin_of_mem_nhdsWithin (chartSet_mem_nhdsWithin p hO hz)
      ((J).uniqueDiffOn z ((extChartAt_target_subset_range p) hz.1)) hdiff
  have hL : (mfderiv J Ie Ψ (e.symm z)).comp (frameL p z) = fderivWithin ℝ (Ψ ∘ e.symm) t z := by
    rw [← hrange, ← mfderivWithin_eq_fderivWithin', hchain]
    rfl
  simp only [fieldRep, pullField]
  calc _ = Pb.P ((mfderiv J Ie Ψ (e.symm z)).comp (frameL p z)) (β (Ψ (e.symm z))) :=
        (Pb.comp _ _ _).symm
    _ = _ := by rw [hL]; rfl

/-- A field supported (through a cut-off) inside its smoothness domain is smooth. -/
theorem smoothOn_smul (Pb : PullOp n W) {ρ : M → ℝ} (hρ : ContMDiff J 𝓘(ℝ, ℝ) ∞ ρ)
    {s : M → W} {O : Set M} (hO : IsOpen O) (hs : SmoothOn Pb s O) (hsupp : tsupport ρ ⊆ O) :
    SmoothOn Pb (fun y => ρ y • s y) univ := by
  intro p
  set e := extChartAt J p
  have hρc : ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target := by
    have h := (contMDiffOn_iff.mp (hρ.contMDiffOn (s := univ))).2 p (0 : ℝ)
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
      preimage_univ, inter_univ, Function.id_comp] at h
    exact h
  have heq : ∀ z, fieldRep Pb (fun y => ρ y • s y) p z = ρ (e.symm z) • fieldRep Pb s p z := by
    intro z
    simp only [fieldRep, map_smul]
    rfl
  have hset : e.target ∩ e.symm ⁻¹' univ = e.target := by simp
  rw [hset]
  refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
  by_cases hzO : e.symm z ∈ O
  · obtain ⟨u, hu, hu'⟩ := continuousOn_iff'.mp (continuousOn_extChartAt_symm (I := J) p) O hO
    refine ⟨u, hu, ?_, ?_⟩
    · have : z ∈ e.symm ⁻¹' O ∩ e.target := ⟨hzO, hz⟩
      rw [hu'] at this
      exact this.1
    · have hsub : e.target ∩ u = e.target ∩ e.symm ⁻¹' O := by
        rw [inter_comm e.target u, ← hu', inter_comm]
      rw [hsub]
      exact ((hρc.mono inter_subset_left).smul (hs p)).congr fun w _ => heq w
  · have hzK : e.symm z ∈ (tsupport ρ)ᶜ := fun h => hzO (hsupp h)
    obtain ⟨u, hu, hu'⟩ := continuousOn_iff'.mp (continuousOn_extChartAt_symm (I := J) p) _
      (isClosed_tsupport ρ).isOpen_compl
    refine ⟨u, hu, ?_, ?_⟩
    · have : z ∈ e.symm ⁻¹' (tsupport ρ)ᶜ ∩ e.target := ⟨hzK, hz⟩
      rw [hu'] at this
      exact this.1
    · refine (contDiffOn_const (c := (0 : W))).congr fun w hw => ?_
      have : w ∈ e.symm ⁻¹' (tsupport ρ)ᶜ ∩ e.target := by
        rw [hu']; exact ⟨hw.2, hw.1⟩
      rw [heq, image_eq_zero_of_notMem_tsupport this.1, zero_smul]

theorem smoothOn_sum (Pb : PullOp n W) {ι : Type*} (S : Finset ι) {s : ι → M → W} {O : Set M}
    (hs : ∀ i ∈ S, SmoothOn Pb (s i) O) : SmoothOn Pb (fun y => ∑ i ∈ S, s i y) O := by
  intro p
  have heq : ∀ z, fieldRep Pb (fun y => ∑ i ∈ S, s i y) p z = ∑ i ∈ S, fieldRep Pb (s i) p z := by
    intro z
    simp only [fieldRep, map_sum]
  exact (ContDiffOn.sum fun i hi => hs i hi p).congr fun z _ => heq z

theorem smoothOn_add (Pb : PullOp n W) {s s' : M → W} {O : Set M} (hs : SmoothOn Pb s O)
    (hs' : SmoothOn Pb s' O) : SmoothOn Pb (fun y => s y + s' y) O := by
  intro p
  refine ((hs p).add (hs' p)).congr fun z _ => ?_
  simp only [fieldRep, map_add]

theorem smoothOn_zero (Pb : PullOp n W) (O : Set M) : SmoothOn Pb (fun _ => (0 : W)) O := by
  intro p
  refine (contDiffOn_const (c := (0 : W))).congr fun z _ => ?_
  simp only [fieldRep, map_zero]

/-- The chart representative at `x` read back at a point of the chart. -/
theorem pull_fieldRep (Pb : PullOp n W) (s : M → W) (x : M) {x' : M}
    (hx' : x' ∈ (extChartAt J x).source) :
    Pb.P (mfderiv J Ie (extChartAt J x) x') (fieldRep Pb s x (extChartAt J x x')) = s x' := by
  simp only [fieldRep]
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := J) hx'
  calc _ = Pb.P ((frameL x (extChartAt J x x')).comp (mfderiv J Ie (extChartAt J x) x'))
        (s ((extChartAt J x).symm (extChartAt J x x'))) := (Pb.comp _ _ _).symm
    _ = Pb.P (ContinuousLinearMap.id ℝ _) (s ((extChartAt J x).symm (extChartAt J x x'))) := by
        congr 2
    _ = s x' := by rw [Pb.id, (extChartAt J x).left_inv hx']

end Field

end LocalCalderon.Global.Cap
