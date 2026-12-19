module

public import Proof.LocalCalderon.Sobolev
public import Proof.LocalCalderon.CarlemanComplex
import Mathlib
import TauCeti.Analysis.Sobolev.CompactSupport
import TauCeti.Analysis.Sobolev.Leibniz

/-! Coordinate jets of local `H²` functions, cutoffs and their Leibniz rule. -/

@[expose] public section

noncomputable section
open MeasureTheory Metric Filter Topology Set TopologicalSpace
open scoped ContDiff ENNReal

namespace LocalCalderon.Carleman

variable {d : ℕ}

/-- Coordinate first derivative of the jet `Du`. -/
def jh (Du : E d → E d →L[ℝ] ℂ) (k : Fin d) : E d → ℂ := fun x => Du x (axis k)

/-- Coordinate second derivative of the jet `D2u`. -/
def jg (D2u : E d → E d →L[ℝ] E d →L[ℝ] ℂ) (i k : Fin d) : E d → ℂ :=
  fun x => D2u x (axis i) (axis k)

theorem h2loc_coord_first {Ω : Opens (E d)} {u : E d → ℂ} {Du : E d → E d →L[ℝ] ℂ}
    {D2u : E d → E d →L[ℝ] E d →L[ℝ] ℂ} (hu : H2Loc Ω u Du D2u) (k : Fin d) :
    TauCeti.HasWeakLineDerivOn volume Ω u (jh Du k) (axis k) :=
  TauCeti.hasWeakFDerivOn_iff.1 hu.1.2.2 (axis k)

theorem h2loc_coord_second {Ω : Opens (E d)} {u : E d → ℂ} {Du : E d → E d →L[ℝ] ℂ}
    {D2u : E d → E d →L[ℝ] E d →L[ℝ] ℂ} (hu : H2Loc Ω u Du D2u) (i k : Fin d) :
    TauCeti.HasWeakLineDerivOn volume Ω (jh Du k) (jg D2u i k) (axis i) := by
  have h := (TauCeti.hasWeakFDerivOn_iff.1 hu.2.2 (axis i)).clm_comp (ContinuousLinearMap.apply ℝ ℂ (axis k))
  exact h

theorem norm_axis (k : Fin d) : ‖axis k‖ = 1 := by
  simp [axis, PiLp.norm_single]

theorem h2loc_memLp_u {Ω : Opens (E d)} {u : E d → ℂ} {Du : E d → E d →L[ℝ] ℂ}
    {D2u : E d → E d →L[ℝ] E d →L[ℝ] ℂ} (hu : H2Loc Ω u Du D2u) {K : Set (E d)}
    (hKΩ : K ⊆ Ω) (hK : IsCompact K) : MemLp u 2 (volume.restrict K) :=
  hu.1.1 K hKΩ hK

theorem h2loc_memLp_h {Ω : Opens (E d)} {u : E d → ℂ} {Du : E d → E d →L[ℝ] ℂ}
    {D2u : E d → E d →L[ℝ] E d →L[ℝ] ℂ} (hu : H2Loc Ω u Du D2u) {K : Set (E d)}
    (hKΩ : K ⊆ Ω) (hK : IsCompact K) (k : Fin d) : MemLp (jh Du k) 2 (volume.restrict K) := by
  have h := hu.1.2.1 K hKΩ hK
  refine h.of_le_mul (c := 1) ?_ (Eventually.of_forall fun x => ?_)
  · exact (ContinuousLinearMap.apply ℝ ℂ (axis k)).continuous.comp_aestronglyMeasurable h.aestronglyMeasurable
  · simp only [jh, one_mul]
    calc ‖Du x (axis k)‖ ≤ ‖Du x‖ * ‖axis k‖ := (Du x).le_opNorm _
      _ = ‖Du x‖ := by rw [norm_axis, mul_one]

theorem h2loc_memLp_g {Ω : Opens (E d)} {u : E d → ℂ} {Du : E d → E d →L[ℝ] ℂ}
    {D2u : E d → E d →L[ℝ] E d →L[ℝ] ℂ} (hu : H2Loc Ω u Du D2u) {K : Set (E d)}
    (hKΩ : K ⊆ Ω) (hK : IsCompact K) (i k : Fin d) : MemLp (jg D2u i k) 2 (volume.restrict K) := by
  have h := hu.2.1 K hKΩ hK
  refine h.of_le_mul (c := 1) ?_ (Eventually.of_forall fun x => ?_)
  · exact ((ContinuousLinearMap.apply ℝ ℂ (axis k)).comp
      (ContinuousLinearMap.apply ℝ (E d →L[ℝ] ℂ) (axis i))).continuous.comp_aestronglyMeasurable
        h.aestronglyMeasurable
  · simp only [jg, one_mul]
    calc ‖D2u x (axis i) (axis k)‖ ≤ ‖D2u x (axis i)‖ * ‖axis k‖ := (D2u x (axis i)).le_opNorm _
      _ ≤ (‖D2u x‖ * ‖axis i‖) * ‖axis k‖ :=
        mul_le_mul_of_nonneg_right ((D2u x).le_opNorm _) (norm_nonneg _)
      _ = ‖D2u x‖ := by rw [norm_axis, norm_axis]; ring


theorem memLp_smul_cont {S : Set (E d)} (hS : IsCompact S) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (w : E d → ℝ) (hw : Continuous w) (hwS : ∀ x, x ∉ S → w x = 0)
    {F : E d → V} (hF : MemLp F 2 (volume.restrict S)) :
    MemLp (fun x => w x • F x) 2 volume := by
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hF' : MemLp (S.indicator F) 2 volume :=
    (memLp_indicator_iff_restrict hSm.nullMeasurableSet).2 hF
  obtain ⟨M, hM0, hM⟩ := exists_bound_on hS hw
  have e : (fun x => w x • F x) = fun x => w x • S.indicator F x := by
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, hwS x hx]
  rw [e]
  refine hF'.of_le_mul (c := M) (hw.aestronglyMeasurable.smul hF'.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ S
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (by simpa using hM x hx) (norm_nonneg _)
  · simp [hx]

theorem memLp_global_of_restrict {S : Set (E d)} (hS : IsCompact S) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E d → V}
    (hF : MemLp F 2 (volume.restrict S)) (hvan : ∀ x, x ∉ S → F x = 0) : MemLp F 2 volume := by
  have h := (memLp_indicator_iff_restrict hS.isClosed.measurableSet.nullMeasurableSet).2 hF
  have e : S.indicator F = F := by
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, hvan x hx]
  rwa [e] at h

section cutoff

variable {x₁ : E d}

/-- The first derivative of a cutoff in direction `axis k`. -/
def dchi (χ : ContDiffBump x₁) (k : Fin d) : E d → ℝ := fun x => fderiv ℝ χ x (axis k)

/-- The mixed second derivative of a cutoff. -/
def ddchi (χ : ContDiffBump x₁) (i k : Fin d) : E d → ℝ :=
  fun x => fderiv ℝ (dchi χ k) x (axis i)

theorem contDiff_bump (χ : ContDiffBump x₁) : ContDiff ℝ ∞ (χ : E d → ℝ) := χ.contDiff

theorem contDiff_dchi (χ : ContDiffBump x₁) (k : Fin d) : ContDiff ℝ ∞ (dchi χ k) :=
  ((contDiff_bump χ).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_ddchi (χ : ContDiffBump x₁) (i k : Fin d) : ContDiff ℝ ∞ (ddchi χ i k) :=
  (((contDiff_dchi χ k).fderiv_right (m := ∞) (by simp))).clm_apply contDiff_const

theorem cut_zero (χ : ContDiffBump x₁) {x : E d} (hx : x ∉ closedBall x₁ χ.rOut) :
    χ x = 0 ∧ (∀ k, dchi χ k x = 0) ∧ ∀ i k, ddchi χ i k x = 0 := by
  have hxt : x ∉ tsupport χ := by rwa [χ.tsupport_eq]
  have hev : ∀ k, dchi χ k =ᶠ[𝓝 x] 0 := fun k => by
    have : (tsupport χ)ᶜ ∈ 𝓝 x := (isClosed_tsupport _).isOpen_compl.mem_nhds hxt
    filter_upwards [this] with y hy
    simp [dchi, fderiv_of_notMem_tsupport ℝ hy]
  refine ⟨image_eq_zero_of_notMem_tsupport hxt, fun k => (hev k).self_of_nhds, fun i k => ?_⟩
  simp [ddchi, (hev k).fderiv_eq]


/-- `χ u`. -/
def cutW (χ : ContDiffBump x₁) (u : E d → ℂ) : E d → ℂ := fun x => χ x • u x

/-- First derivative of `χ u`. -/
def cutH (χ : ContDiffBump x₁) (u : E d → ℂ) (h : Fin d → E d → ℂ) (k : Fin d) : E d → ℂ :=
  fun x => χ x • h k x + dchi χ k x • u x

/-- Second derivative of `χ u`. -/
def cutG (χ : ContDiffBump x₁) (u : E d → ℂ) (h : Fin d → E d → ℂ)
    (g : Fin d → Fin d → E d → ℂ) (i k : Fin d) : E d → ℂ :=
  fun x => (χ x • g i k x + dchi χ i x • h k x) + (dchi χ k x • h i x + ddchi χ i k x • u x)

theorem cut_vanish (χ : ContDiffBump x₁) (u : E d → ℂ) (h : Fin d → E d → ℂ)
    (g : Fin d → Fin d → E d → ℂ) {x : E d} (hx : x ∉ closedBall x₁ χ.rOut) :
    cutW χ u x = 0 ∧ (∀ k, cutH χ u h k x = 0) ∧ ∀ i k, cutG χ u h g i k x = 0 := by
  obtain ⟨h0, h1, h2⟩ := cut_zero χ hx
  refine ⟨by simp [cutW, h0], fun k => by simp [cutH, h0, h1], fun i k => by
    simp [cutG, h0, h1, h2]⟩

theorem cut_data {Ω : Opens (E d)} {u : E d → ℂ} {Du : E d → E d →L[ℝ] ℂ}
    {D2u : E d → E d →L[ℝ] E d →L[ℝ] ℂ} (hu : H2Loc Ω u Du D2u) {x₁ : E d}
    (χ : ContDiffBump x₁) (hχ : closedBall x₁ χ.rOut ⊆ Ω) :
    H2DataC (cutW χ u) (fun k => cutH χ u (jh Du) k) (fun i k => cutG χ u (jh Du) (jg D2u) i k) := by
  set S := closedBall x₁ χ.rOut with hS
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hχc := contDiff_bump χ
  have hvan := fun x (hx : x ∉ S) => cut_vanish χ u (jh Du) (jg D2u) hx
  -- weak derivatives on `Ω`
  have w1 : ∀ k, TauCeti.HasWeakLineDerivOn volume Ω (cutW χ u) (cutH χ u (jh Du) k) (axis k) :=
    fun k => (h2loc_coord_first hu k).contDiff_smul hχc
  have w2 : ∀ i k, TauCeti.HasWeakLineDerivOn volume Ω (cutH χ u (jh Du) k)
      (cutG χ u (jh Du) (jg D2u) i k) (axis i) := by
    intro i k
    have t1 := (h2loc_coord_second hu i k).contDiff_smul hχc
    have t2 := (h2loc_coord_first hu i).contDiff_smul (contDiff_dchi χ k)
    have := t1.add t2
    exact this
  -- extension by zero to the whole space
  have ext : ∀ (F F' : E d → ℂ) (v : E d),
      TauCeti.HasWeakLineDerivOn volume Ω F F' v → (∀ x, x ∉ S → F x = 0) →
      (∀ x, x ∉ S → F' x = 0) → TauCeti.HasWeakLineDerivOn volume (⊤ : Opens (E d)) F F' v := by
    intro F F' v h hF hF'
    have := h.indicator_of_isCompact hSc hχ (Eventually.of_forall fun x hx => hF x hx |> fun h => h)
      (Eventually.of_forall fun x hx => hF' x hx)
    have e1 : (Ω : Set (E d)).indicator F = F := by
      funext x
      by_cases hx : x ∈ (Ω : Set (E d))
      · simp [hx]
      · simp [hx, hF x (fun hxS => hx (hχ hxS))]
    have e2 : (Ω : Set (E d)).indicator F' = F' := by
      funext x
      by_cases hx : x ∈ (Ω : Set (E d))
      · simp [hx]
      · simp [hx, hF' x (fun hxS => hx (hχ hxS))]
    rwa [e1, e2] at this
  -- memberships
  have mu : MemLp u 2 (volume.restrict S) := h2loc_memLp_u hu hχ hSc
  have mh : ∀ k, MemLp (jh Du k) 2 (volume.restrict S) := fun k => h2loc_memLp_h hu hχ hSc k
  have mg : ∀ i k, MemLp (jg D2u i k) 2 (volume.restrict S) := fun i k => h2loc_memLp_g hu hχ hSc i k
  have z0 : ∀ x, x ∉ S → χ x = 0 := fun x hx => (cut_zero χ hx).1
  have z1 : ∀ k x, x ∉ S → dchi χ k x = 0 := fun k x hx => (cut_zero χ hx).2.1 k
  have z2 : ∀ i k x, x ∉ S → ddchi χ i k x = 0 := fun i k x hx => (cut_zero χ hx).2.2 i k
  have c0 : Continuous (χ : E d → ℝ) := hχc.continuous
  have c1 : ∀ k, Continuous (dchi χ k) := fun k => (contDiff_dchi χ k).continuous
  have c2 : ∀ i k, Continuous (ddchi χ i k) := fun i k => (contDiff_ddchi χ i k).continuous
  refine ⟨fun k => ext _ _ _ (w1 k) (fun x hx => (hvan x hx).1) (fun x hx => (hvan x hx).2.1 k),
    fun i k => ext _ _ _ (w2 i k) (fun x hx => (hvan x hx).2.1 k)
      (fun x hx => (hvan x hx).2.2 i k), ?_, ?_, ?_⟩
  · exact memLp_smul_cont hSc _ c0 z0 mu
  · intro k
    exact (memLp_smul_cont hSc _ c0 z0 (mh k)).add (memLp_smul_cont hSc _ (c1 k) (z1 k) mu)
  · intro i k
    exact ((memLp_smul_cont hSc _ c0 z0 (mg i k)).add (memLp_smul_cont hSc _ (c1 i) (z1 i) (mh k))).add
      ((memLp_smul_cont hSc _ (c1 k) (z1 k) (mh i)).add (memLp_smul_cont hSc _ (c2 i k) (z2 i k) mu))

end cutoff

end LocalCalderon.Carleman
