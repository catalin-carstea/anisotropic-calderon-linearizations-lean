module

public import Proof.LocalCalderon.GlobalN10InteriorGauge
public import Proof.LocalCalderon.GlobalCapField
import Proof.LocalCalderon.GlobalN2FieldRead
import Proof.LocalCalderon.GlobalCapForm
import Proof.LocalCalderon.GlobalCapMetricMk
public import Proof.LocalCalderon.GlobalT6
import Proof.LocalCalderon.GaugeSufficiencyLaplace
import Mathlib

/-! # N10: extend the differential gauge identities to the boundary -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set MeasureTheory Cap
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

omit [T2Space M] [IsManifold (𝓡∂ n) ∞ M] in
theorem chart_eq_of_closure {F : Type*} [TopologicalSpace F] [T2Space F]
    (p : M) {S : Set M} (hp : p ∈ closure S) {f g : E n → F}
    (hf : ContinuousOn f (extChartAt J p).target)
    (hg : ContinuousOn g (extChartAt J p).target)
    (h : ∀ y ∈ (extChartAt J p).target, (extChartAt J p).symm y ∈ S →
      f y = g y) :
    f (extChartAt J p p) = g (extChartAt J p p) := by
  let e := extChartAt J p
  let S' : Set e.source := Subtype.val ⁻¹' S
  have hpS : (⟨p, mem_extChartAt_source p⟩ : e.source) ∈ closure S' := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have hi : Subtype.val '' S' = e.source ∩ S := by
      ext z
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, hz⟩
      · rintro ⟨hzt, hzi⟩
        exact ⟨⟨z, hzt⟩, hzi, rfl⟩
    rw [hi]
    exact (isOpen_extChartAt_source p).inter_closure ⟨mem_extChartAt_source p, hp⟩
  have hF : ContinuousOn (f ∘ e) e.source := hf.comp (continuousOn_extChartAt p) e.mapsTo
  have hG : ContinuousOn (g ∘ e) e.source := hg.comp (continuousOn_extChartAt p) e.mapsTo
  have hEq : EqOn ((f ∘ e) ∘ (Subtype.val : e.source → M))
      ((g ∘ e) ∘ (Subtype.val : e.source → M)) S' := by
    intro z hz
    have hzi : e.symm (e z) ∈ S := by rwa [e.left_inv z.2]
    exact h (e z) (e.map_source z.2) hzi
  exact (hEq.closure hF.domRestrict hG.domRestrict) hpS

omit [T2Space M] [IsManifold (𝓡∂ n) ∞ M] in
theorem chart_eq_of_interior {F : Type*} [TopologicalSpace F] [T2Space F]
    (p : M) {f g : E n → F}
    (hf : ContinuousOn f (extChartAt J p).target)
    (hg : ContinuousOn g (extChartAt J p).target)
    (h : ∀ y ∈ (extChartAt J p).target, (extChartAt J p).symm y ∈ (J).interior M →
      f y = g y) :
    f (extChartAt J p p) = g (extChartAt J p p) :=
  chart_eq_of_closure p (((J).dense_interior_of_finiteDimensional (M := M)) p) hf hg h

omit [T2Space M] in
theorem contDiffOn_read_mfderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : M) {u : M → F} (hu : ContMDiff J 𝓘(ℝ, F) ∞ u) :
    ContDiffOn ℝ ∞ (fun y => (show E n →L[ℝ] F from
      mfderiv J 𝓘(ℝ, F) u ((extChartAt J p).symm y)).comp (frameL p y)) (extChartAt J p).target := by
  let e := extChartAt J p
  have hf : ContDiffOn ℝ ∞ (u ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
  refine (hf.fderivWithin (uniqueDiffOn_extChartAt_target (I := J) p) (by simp)).congr
    fun y hy => ?_
  have hyJ := extChartAt_target_subset_range p hy
  have hchain := mfderiv_comp_mfderivWithin y (hu.mdifferentiableAt (by simp))
    (mdifferentiableWithinAt_extChartAt_symm hy)
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr ((J).uniqueDiffOn y hyJ))
  have hr := fderivWithin_of_mem_nhdsWithin
    (extChartAt_target_mem_nhdsWithin_of_mem hy) ((J).uniqueDiffOn y hyJ)
    (hf.differentiableOn (by simp) y hy)
  refine Eq.trans ?_ hr
  have hm : (show E n →L[ℝ] F from mfderivWithin Ie 𝓘(ℝ, F) (u ∘ e.symm) (range J) y) =
      fderivWithin ℝ (u ∘ e.symm) (range J) y := by
    rw [mfderivWithin_eq_fderivWithin]
    ext v
    rfl
  exact (show (mfderiv J 𝓘(ℝ, F) u (e.symm y)).comp
      (mfderivWithin Ie J e.symm (range J) y) =
        mfderivWithin Ie 𝓘(ℝ, F) (u ∘ e.symm) (range J) y from hchain.symm).trans hm

omit [T2Space M] in
theorem laplace_eq_T6 {m : ℕ} {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) P] [IsManifold (𝓡∂ (m + 1)) ∞ P]
    (g : Metric (m + 1) P) {c : P → ℝ}
    (hc : ContMDiff (𝓡∂ (m + 1)) Rr ∞ c) (x : P) :
    laplace g c x = T6.lap g c x := by
  let := g.rb
  have := g.isContinuousRiemannianBundle
  have := g.isContMDiffRiemannianBundle_one
  rw [LocalCalderon.laplace_eq_divergence g hc x, T6.lap, TauCeti.Manifold.laplaceBeltrami_def]
  rw [show (fun y => grad g c y) = TauCeti.Manifold.mgradient (𝓡∂ (m + 1)) c from
    funext (grad_eq_mgradient g c)]

omit [T2Space M] in
theorem continuous_laplace (g : Metric n M) {c : M → ℝ} (hc : ContMDiff J Rr ∞ c) :
    Continuous (laplace g c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [funext (laplace_eq_T6 g hc)]
  let := g.rb
  have := g.isContinuousRiemannianBundle
  have := g.isContMDiffRiemannianBundle_one
  exact TauCeti.Manifold.continuous_laplaceBeltrami (hc.of_le (by simp))

theorem gaugeAt_of_interior
    {g₁ : Metric n M} {g₂ : Metric n N} {A₁ : Form n M} {A₂ : Form n N}
    (hA₁ : SmoothForm A₁) (hA₂ : SmoothForm A₂)
    {q₁ : M → ℂ} {q₂ : N → ℂ} (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    {Φ : M → N} (hΦ : ContMDiff J J ∞ Φ) {c : M → ℝ} {κ : M → ℂ}
    (hc : ContMDiff J Rr ∞ c) (hκ : ContMDiff J Cc ∞ κ)
    (hcpos : ∀ x, 0 < c x) (hκ₀ : ∀ x, κ x ≠ 0)
    (hi : ∀ x ∈ (J).interior M, GaugeAt g₁ g₂ A₁ A₂ q₁ q₂ Φ c κ x) :
    ∀ x, GaugeAt g₁ g₂ A₁ A₂ q₁ q₂ Φ c κ x := by
  intro p
  let e := extChartAt J p
  let z := e p
  have hz : z ∈ e.target := mem_extChartAt_target p
  have hleft : e.symm z = p := e.left_inv (mem_extChartAt_source p)
  have hsurj : Function.Surjective (frameL p z) :=
    (isInvertible_mfderivWithin_extChartAt_symm (I := J) hz).surjective
  have hcE : ContinuousOn (c ∘ e.symm) e.target :=
    hc.continuous.comp_continuousOn (continuousOn_extChartAt_symm p)
  have hκE : ContinuousOn (κ ∘ e.symm) e.target :=
    hκ.continuous.comp_continuousOn (continuousOn_extChartAt_symm p)
  have hpow (r : ℝ) : Continuous (fun x => c x ^ r) :=
    hc.continuous.rpow_const (fun x => Or.inl (hcpos x).ne')
  have he : ContinuousOn e.symm e.target := continuousOn_extChartAt_symm p
  have hmet₁ := smoothOn_of_metric g₁ p
  have hmet₂ := N2.smoothOn_manifoldPull (bilinPull n) (smoothOn_of_metric g₂)
    isOpen_univ hΦ.contMDiffOn p
  have hform₁ := smoothOn_of_smoothForm hA₁ p
  have hform₂ := N2.smoothOn_manifoldPull (formPull n) (smoothOn_of_smoothForm hA₂)
    isOpen_univ hΦ.contMDiffOn p
  simp only [preimage_univ, inter_univ] at hmet₁ hmet₂ hform₁ hform₂
  have hM (v w : E n) : ∀ y ∈ e.target, e.symm y ∈ (J).interior M →
      fieldRep (bilinPull n) (N2.manifoldPull (bilinPull n) (fun x => g₂.inner x) Φ) p y v w =
        c (e.symm y) ^ (4 / ((n : ℝ) - 2)) *
          fieldRep (bilinPull n) (fun x => g₁.inner x) p y v w := by
    intro y _ hy
    exact (hi _ hy).1 (frameL p y v) (frameL p y w)
  have hA (v : E n) : ∀ y ∈ e.target, e.symm y ∈ (J).interior M →
      fieldRep (formPull n) (N2.manifoldPull (formPull n) (fun x => A₂ x) Φ) p y v =
        fieldRep (formPull n) (fun x => A₁ x) p y v -
          Complex.I * (κ (e.symm y))⁻¹ *
            (show ℂ from mfderiv J Cc κ (e.symm y) (frameL p y v)) := by
    intro y _ hy
    exact (hi _ hy).2.1 (frameL p y v)
  have hmc (v w : E n) := chart_eq_of_interior p
    ((hmet₂.clm_apply contDiffOn_const).clm_apply
      (contDiffOn_const (c := w)) |>.continuousOn)
    ((((hpow (4 / ((n : ℝ) - 2))).comp_continuousOn he).mul
      (((hmet₁.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn)))
    (hM v w)
  have hInv := hκE.inv₀ (fun y _ => hκ₀ (e.symm y))
  have hac (v : E n) := chart_eq_of_interior p
    ((hform₂.clm_apply (contDiffOn_const (c := v))).continuousOn)
    ((hform₁.clm_apply (contDiffOn_const (c := v))).continuousOn.sub
      ((continuousOn_const.mul hInv).mul
        ((contDiffOn_read_mfderiv p hκ).clm_apply (contDiffOn_const (c := v))).continuousOn))
    (hA v)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hleft]
    intro v w
    obtain ⟨v', rfl⟩ := hsurj (show E n from v)
    obtain ⟨w', rfl⟩ := hsurj (show E n from w)
    exact hmc v' w'
  · rw [← hleft]
    intro v
    obtain ⟨v', rfl⟩ := hsurj (show E n from v)
    exact hac v'
  · have hPc : Continuous (fun x => q₂ (Φ x)) := hq₂.comp hΦ.continuous
    have hC : Continuous (fun x => ((c x ^ (-((n : ℝ) + 2) / ((n : ℝ) - 2)) : ℝ) : ℂ) *
        (-(laplace g₁ c x : ℂ) + q₁ x * (c x : ℂ))) :=
      (Complex.continuous_ofReal.comp (hpow _)).mul
        ((Complex.continuous_ofReal.comp (continuous_laplace g₁ hc)).neg.add
          (hq₁.mul (Complex.continuous_ofReal.comp hc.continuous)))
    have hEq : EqOn (fun x => q₂ (Φ x)) (fun x =>
        ((c x ^ (-((n : ℝ) + 2) / ((n : ℝ) - 2)) : ℝ) : ℂ) *
          (-(laplace g₁ c x : ℂ) + q₁ x * (c x : ℂ))) ((J).interior M) :=
      fun x hx => (hi x hx).2.2
    exact (hEq.closure hPc hC) (((J).dense_interior_of_finiteDimensional (M := M)) p)

end LocalCalderon.Global.N10
