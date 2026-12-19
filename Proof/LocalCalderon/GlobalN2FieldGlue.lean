module

public import Proof.LocalCalderon.GlobalCapMetric
public import Proof.LocalCalderon.GlobalCapForm
import Proof.LocalCalderon.GlobalCapGlue
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Mathlib

/-! # N2: realize prescribed local cap fields by globally smooth extensions -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N2

open Filter Set Cap ContinuousLinearMap
open scoped ContDiff Manifold Topology
set_option synthInstance.maxHeartbeats 80000

variable {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

omit [T2Space M] [CompactSpace M] in
/-- Smoothness of a Euclidean pullback with coefficients defined on the image neighborhood. -/
theorem smoothOn_pullField_on (Pb : PullOp n V) {β : E n → V} {W : Set (E n)}
    (hβ : ContDiffOn ℝ ∞ β W) {Ψ : M → E n} {O : Set M} (hO : IsOpen O)
    (hΨ : ContMDiffOn J Ie ∞ Ψ O) (hm : MapsTo Ψ O W) : SmoothOn Pb (pullField Pb β Ψ) O := by
  intro p
  let e := extChartAt J p
  let t := e.target ∩ e.symm ⁻¹' O
  have hf : ContDiffOn ℝ ∞ (Ψ ∘ e.symm) t := by
    have h := (contMDiffOn_iff.mp hΨ).2 p (0 : E n)
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
      preimage_univ, inter_univ, Function.id_comp] at h
    exact h
  have ht : UniqueDiffOn ℝ t := uniqueDiffOn_chartSet p hO
  have hd : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ (Ψ ∘ e.symm) t z) t :=
    hf.fderivWithin ht (by simp)
  have hmain : ContDiffOn ℝ ∞
      (fun z => Pb.P (fderivWithin ℝ (Ψ ∘ e.symm) t z) (β ((Ψ ∘ e.symm) z))) t :=
    (Pb.smooth.comp_contDiffOn hd).clm_apply (hβ.comp hf (fun _ hz => hm hz.2))
  refine hmain.congr fun z hz => ?_
  have hΨd : MDifferentiableAt J Ie Ψ (e.symm z) :=
    (hΨ.contMDiffAt (hO.mem_nhds hz.2)).mdifferentiableAt (by simp)
  have hyJ := extChartAt_target_subset_range p hz.1
  have hchain := mfderiv_comp_mfderivWithin z hΨd
    (mdifferentiableWithinAt_extChartAt_symm hz.1)
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr ((J).uniqueDiffOn z hyJ))
  have hrange := fderivWithin_of_mem_nhdsWithin (chartSet_mem_nhdsWithin p hO hz)
    ((J).uniqueDiffOn z hyJ) (hf.differentiableOn (by simp) z hz)
  have hL : (mfderiv J Ie Ψ (e.symm z)).comp (frameL p z) = fderivWithin ℝ (Ψ ∘ e.symm) t z := by
    rw [← hrange, ← mfderivWithin_eq_fderivWithin', hchain]
    rfl
  let L : E n →L[ℝ] E n := mfderiv J Ie Ψ (e.symm z)
  change Pb.P (frameL p z) (Pb.P L (β (Ψ (e.symm z)))) =
    Pb.P (fderivWithin ℝ (Ψ ∘ e.symm) t z) (β (Ψ (e.symm z)))
  change L.comp (frameL p z) = _ at hL
  exact (Pb.comp L (frameL p z) (β (Ψ (e.symm z)))).symm.trans
    (congrArg (fun d : E n →L[ℝ] E n => Pb.P d (β (Ψ (e.symm z)))) hL)

omit [CompactSpace M] in
/-- Glue a prescribed smooth field near a compact cap to an existing global extension,
keeping the push-forward wherever the prescribed field agrees on the embedded manifold. -/
theorem exists_cap_field_blend (Pb : PullOp n V)
    {Γ : Set M} (c : Cap n Γ) {s base localField : M → V} {U L : Set M}
    (hU : IsOpen U) (hL : IsCompact L) (hLU : L ⊆ U)
    (hbase : SmoothOn Pb base univ) (hlocal : SmoothOn Pb localField U)
    (hbase_eq : ∀ x, Pb.P (mfderiv J J c.emb x) (base (c.emb x)) = s x)
    (hlocal_eq : ∀ x, c.emb x ∈ U → Pb.P (mfderiv J J c.emb x) (localField (c.emb x)) = s x) :
    ∃ (F : M → V), SmoothOn Pb F univ ∧ EqOn F localField L ∧
      (∀ x, Pb.P (mfderiv J J c.emb x) (F (c.emb x)) = s x) ∧
      (∀ y, ∃ a ∈ Icc (0 : ℝ) 1, (a ≠ 0 → y ∈ U) ∧
        F y = a • localField y + (1 - a) • base y) := by
  obtain ⟨ρ, hρ, hρL, _, hρU, hρI⟩ := hL.exists_contMDiff_one_nhds_tsupport_subset J hU hLU
  let F : M → V := fun x => ρ x • localField x + (1 - ρ x) • base x
  have hF : SmoothOn Pb F univ :=
    smoothOn_add Pb (smoothOn_smul Pb hρ hU hlocal hρU)
      (smoothOn_smul Pb (contMDiff_const.sub hρ) isOpen_univ hbase (subset_univ _))
  refine ⟨F, hF, fun y hy => ?_, fun x => ?_, fun y => ⟨ρ y, hρI y, fun h => hρU (subset_tsupport _ h), rfl⟩⟩
  · have hρy : ρ y = 1 := hρL.self_of_nhdsSet y hy
    simp [F, hρy]
  · change Pb.P _ (ρ (c.emb x) • localField (c.emb x) + (1 - ρ (c.emb x)) • base (c.emb x)) = s x
    rw [map_add, map_smul, map_smul, hbase_eq]
    by_cases h : ρ (c.emb x) = 0
    · simp [h]
    · rw [hlocal_eq x (hρU (subset_tsupport _ h)), ← add_smul,
        show ρ (c.emb x) + (1 - ρ (c.emb x)) = 1 by ring, one_smul]

/-- A prescribed positive symmetric metric near the cap extends to a global cap metric. -/
theorem exists_capMetric_prescribed {Γ : Set M} (c : Cap n Γ) (g : Metric n M)
    {S : M → BilinE n} {U L : Set M} (hU : IsOpen U) (hL : IsCompact L) (hLU : L ⊆ U)
    (hS : SmoothOn (bilinPull n) S U)
    (hSym : ∀ x ∈ U, ∀ v w, S x v w = S x w v)
    (hPos : ∀ x ∈ U, ∀ v ≠ 0, 0 < S x v v)
    (hS' : ∀ x, c.emb x ∈ U → ∀ v w,
      S (c.emb x) (mfderiv J J c.emb x v) (mfderiv J J c.emb x w) = g.inner x v w) :
    ∃ g' : Metric n M, CapMetric c g g' ∧ EqOn (fun x => (g'.inner x : BilinE n)) S L := by
  obtain ⟨g₀, hg₀⟩ := exists_capMetric_aux c g
  obtain ⟨F, hF, hFL, hcap, hconv⟩ := exists_cap_field_blend (bilinPull n) c hU hL hLU
    (smoothOn_of_metric g₀) hS
    (fun x => by ext v w; exact hg₀ x v w)
    (fun x hx => by ext v w; exact hS' x hx v w)
  have hs (x : M) (v w : E n) : F x v w = F x w v := by
    obtain ⟨a, ha, haU, hFi⟩ := hconv x
    let B : BilinE n := g₀.inner x
    have hB : B v w = B w v := g₀.symm x v w
    change F x = a • S x + (1 - a) • B at hFi
    rw [hFi]
    by_cases haz : a = 0
    · simpa [haz] using hB
    · simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hSym x (haU haz), hB]
  have hp (x : M) (v : E n) (hv : v ≠ 0) : 0 < F x v v := by
    obtain ⟨a, ha, haU, hFi⟩ := hconv x
    let B : BilinE n := g₀.inner x
    have hB : 0 < B v v := g₀.pos x v hv
    change F x = a • S x + (1 - a) • B at hFi
    rw [hFi]
    by_cases haz : a = 0
    · simpa [haz] using hB
    · simp only [add_apply, smul_apply, smul_eq_mul]
      exact add_pos_of_pos_of_nonneg (mul_pos (ha.1.lt_of_ne (Ne.symm haz)) (hPos x (haU haz) v hv))
        (mul_nonneg (sub_nonneg.mpr ha.2) hB.le)
  exact ⟨mkMetric F hs hp hF, fun x v w => congrArg (fun b : BilinE n => b v w) (hcap x), hFL⟩

/-- A prescribed smooth one-form near the cap extends the old one-form globally. -/
theorem exists_capForm_prescribed {Γ : Set M} (c : Cap n Γ)
    {A : Form n M} (hA : SmoothForm A)
    {S : M → E n →L[ℝ] ℂ} {U L : Set M} (hU : IsOpen U)
    (hL : IsCompact L) (hLU : L ⊆ U) (hS : SmoothOn (formPull n) S U)
    (hS' : ∀ x, c.emb x ∈ U → ∀ v, S (c.emb x) (mfderiv J J c.emb x v) = A x v) :
    ∃ A' : Form n M, SmoothForm A' ∧ CapForm c A A' ∧
      EqOn (fun x => (A' x : E n →L[ℝ] ℂ)) S L := by
  obtain ⟨A₀, hA₀, hcap₀⟩ := exists_capForm_aux c hA
  obtain ⟨F, hF, hFL, hcap, _⟩ := exists_cap_field_blend (formPull n) c hU hL hLU
    (smoothOn_of_smoothForm hA₀) hS
    (fun x => by ext v; exact hcap₀ x v)
    (fun x hx => by ext v; exact hS' x hx v)
  exact ⟨F, smoothForm_of_smoothOn hF, fun x v => congrArg (fun a : E n →L[ℝ] ℂ => a v) (hcap x), hFL⟩

/-- Pull-back of a scalar field, with no action on the fibre. -/
def scalarPull (n : ℕ) : PullOp n ℂ where
  P _ := ContinuousLinearMap.id ℝ ℂ
  smooth := contDiff_const
  comp _ _ _ := rfl
  id _ := rfl

theorem smoothOn_of_contMDiff {q : M → ℂ} (hq : ContMDiff J 𝓘(ℝ, ℂ) ∞ q) :
    SmoothOn (scalarPull n) q univ := by
  intro p
  change ContDiffOn ℝ ∞ (q ∘ (extChartAt J p).symm)
    ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' univ)
  have h := (contMDiffOn_iff.mp (hq.contMDiffOn (s := univ))).2 p (0 : ℂ)
  simpa only [extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, PartialEquiv.refl_source, preimage_univ, inter_univ, Function.id_comp] using h

theorem contMDiff_of_smoothOn {q : M → ℂ} (hq : SmoothOn (scalarPull n) q univ)
    (hqC : Continuous q) : ContMDiff J 𝓘(ℝ, ℂ) ∞ q := by
  apply contMDiffOn_univ.1
  refine contMDiffOn_iff.mpr ⟨hqC.continuousOn, fun p y => ?_⟩
  have hh := hq p
  change ContDiffOn ℝ ∞ (q ∘ (extChartAt J p).symm)
    ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' univ) at hh
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
    preimage_univ, inter_univ, Function.id_comp] using hh

theorem continuous_scalar_of_smoothOn {q : M → ℂ} (hq : SmoothOn (scalarPull n) q univ) :
    Continuous q := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  let e := extChartAt J p
  have hh : ContinuousOn (q ∘ e.symm) e.target := by
    have hh := (hq p).continuousOn
    change ContinuousOn (q ∘ e.symm) (e.target ∩ e.symm ⁻¹' univ) at hh
    simpa only [preimage_univ, inter_univ] using hh
  have hcomp : ContinuousOn ((q ∘ e.symm) ∘ e) e.source :=
    hh.comp (continuousOn_extChartAt p) (fun _ hx => e.map_source hx)
  have he : EqOn q ((q ∘ e.symm) ∘ e) e.source := fun x hx => by
    change q x = q (e.symm (e x))
    rw [e.left_inv hx]
  exact (hcomp.congr he p (mem_extChartAt_source p)).continuousAt
    ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))

private theorem exists_scalar_background {Γ : Set M} (c : Cap n Γ)
    {q : M → ℂ} (hq : ContMDiff J 𝓘(ℝ, ℂ) ∞ q) :
    ∃ q₀ : M → ℂ, SmoothOn (scalarPull n) q₀ univ ∧ ∀ x, q₀ (c.emb x) = q x := by
  have hlocal (x : M) : ∃ U S, IsOpen U ∧ c.emb x ∈ U ∧ SmoothOn (scalarPull n) S U ∧
      (∀ y, c.emb y ∈ U → S (c.emb y) = q y) := by
    let e := extChartAt J x
    have hs := smoothOn_of_contMDiff hq x
    have hs' : ContDiffOn ℝ ∞ (fieldRep (scalarPull n) q x) e.target := by
      simpa only [preimage_univ, inter_univ] using hs
    obtain ⟨O, hO, hOT⟩ : ∃ O, IsOpen O ∧ e.target = O ∩ range J :=
      ⟨(J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) x).target,
        (chartAt (EuclideanHalfSpace n) x).open_target.preimage (J).continuous_symm,
        extChartAt_target J x⟩
    have hxO : e x ∈ O := (hOT ▸ mem_extChartAt_target x).1
    obtain ⟨Q, r, hr, _, hQ, hEq⟩ :=
      exists_contDiff_extension_halfSpace (hOT ▸ hs') (hO.mem_nhds hxO)
    obtain ⟨U, hU, hxU, Ψ, _, _, _, hS, hP⟩ :=
      exists_local_push (scalarPull n) c x hQ (Metric.ball_mem_nhds _ hr)
        (fun z hz hzt => hEq ⟨hz, extChartAt_target_subset_range x hzt⟩)
    exact ⟨U, pullField (scalarPull n) Q Ψ, hU, hxU, hS, hP⟩
  choose U S hU hxU hS hP using hlocal
  have hK := isCompact_range c.smooth.continuous
  have hcov : range c.emb ⊆ ⋃ x, U x := by
    rintro _ ⟨x, rfl⟩
    exact mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨t, ρ, hsub, hnone, hsm⟩ := exists_glue (scalarPull n) hK U hU hcov S hS
    (fun _ => 0) (smoothOn_zero (scalarPull n) univ)
  refine ⟨_, hsm, ?_⟩
  intro x
  exact glue_pull (scalarPull n) ρ hnone S (fun _ => 0) (mem_range_self x)
    (mfderiv J J c.emb x) (q x) (fun k hk => hP k x (hsub k (subset_tsupport _ hk)))

/-- A prescribed smooth potential near the cap extends the old potential globally. -/
theorem exists_capPotential_prescribed {Γ : Set M} (c : Cap n Γ)
    {q : M → ℂ} (hq : ContMDiff J 𝓘(ℝ, ℂ) ∞ q) {S : M → ℂ} {U L : Set M}
    (hU : IsOpen U) (hL : IsCompact L) (hLU : L ⊆ U) (hS : SmoothOn (scalarPull n) S U)
    (hS' : ∀ x, c.emb x ∈ U → S (c.emb x) = q x) :
    ∃ q' : M → ℂ, ContMDiff J 𝓘(ℝ, ℂ) ∞ q' ∧ (∀ x, q' (c.emb x) = q x) ∧ EqOn q' S L := by
  obtain ⟨base, hbase, hbase_eq⟩ := exists_scalar_background c hq
  obtain ⟨F, hF, hFL, hcap, _⟩ := exists_cap_field_blend (scalarPull n) c hU hL hLU
    hbase hS hbase_eq hS'
  exact ⟨F, contMDiff_of_smoothOn hF (continuous_scalar_of_smoothOn hF), hcap, hFL⟩

end LocalCalderon.Global.N2
