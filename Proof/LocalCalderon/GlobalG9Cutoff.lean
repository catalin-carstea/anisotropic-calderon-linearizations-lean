module

public import Proof.LocalCalderon.GlobalG9Smul
import Mathlib

/-! # G9, cutting off `H²` data on the half-space and reflecting -/

@[expose] public section
noncomputable section
namespace LocalCalderon.G9
open Set MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The closed upper half-space `{x | 0 ≤ x 0}`. -/
def Hs : Set (E n) := {x | 0 ≤ x 0}

theorem isClosed_Hs : IsClosed (Hs : Set (E n)) :=
  isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin n)).continuous

theorem mem_Hs {x : E n} : x ∈ (Hs : Set (E n)) ↔ 0 ≤ x 0 := Iff.rfl

theorem up_subset_Hs : (up : Set (E n)) ⊆ Hs := fun _ hx => mem_Hs.2 (le_of_lt (mem_up.1 hx))

/-- `H²` data on the closed half-space part of `V`: local `L²` bounds up to the boundary and weak
derivatives on the open part. -/
structure H2Data (V : Opens (E n)) (u : E n → F) (d : Fin n → E n → F)
    (dd : Fin n → Fin n → E n → F) : Prop where
  l2u : LocalL2 ((V : Set (E n)) ∩ Hs) u
  l2d : ∀ i, LocalL2 ((V : Set (E n)) ∩ Hs) (d i)
  l2dd : ∀ i j, LocalL2 ((V : Set (E n)) ∩ Hs) (dd i j)
  h2 : H2c (V ⊓ upO n) u d dd

theorem memLp_smul_bdd {θ : E n → ℝ} (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    {f : E n → F} {μ : Measure (E n)} (hf : MemLp f 2 μ) :
    MemLp (fun x => θ x • f x) 2 μ := by
  obtain ⟨C, hC⟩ := hθ.bounded_above_of_compact_support hθc
  refine hf.of_le_mul (c := C) (hθ.aestronglyMeasurable.smul hf.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem memLp_up_indicator_smul {ψ θ : E n → ℝ} (hψ : HasCompactSupport ψ)
    (hθ : Continuous θ) (hθc : HasCompactSupport θ) (hsub : tsupport θ ⊆ tsupport ψ)
    {a : E n → F} (ha : MemLp a 2 (volume.restrict (tsupport ψ ∩ Hs))) :
    MemLp ((up : Set (E n)).indicator (fun x => θ x • a x)) 2 volume := by
  have hKm : MeasurableSet (tsupport ψ ∩ Hs) :=
    ((isClosed_tsupport ψ).inter isClosed_Hs).measurableSet
  have h1 : MemLp ((tsupport ψ ∩ Hs).indicator a) 2 volume :=
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 ha
  obtain ⟨C, hC⟩ := hθ.bounded_above_of_compact_support hθc
  have heq : (up : Set (E n)).indicator (fun x => θ x • a x) =
      (up : Set (E n)).indicator (fun x => θ x • (tsupport ψ ∩ Hs).indicator a x) := by
    funext x
    by_cases hx : x ∈ (up : Set (E n))
    · simp only [indicator_of_mem hx]
      by_cases hθx : θ x = 0
      · simp [hθx]
      · have hxK : x ∈ tsupport ψ ∩ Hs :=
          ⟨hsub (subset_tsupport θ hθx), up_subset_Hs hx⟩
        simp [indicator_of_mem hxK]
    · simp [indicator_of_notMem hx]
  rw [heq]
  refine h1.of_le_mul (c := C) ((hθ.aestronglyMeasurable.smul h1.aestronglyMeasurable).indicator isOpen_up.measurableSet)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ (up : Set (E n))
  · simp only [indicator_of_mem hx, norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  · simp only [indicator_of_notMem hx, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hC x)) (norm_nonneg _)

theorem tsupport_th2_subset (θ : E n → ℝ) (i j : Fin n) : tsupport (th2 θ i j) ⊆ tsupport θ := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra h
  exact hx (th2_eq_zero h)

theorem contDiff_th2 {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (i j : Fin n) :
    ContDiff ℝ ∞ (th2 θ i j) :=
  contDiff_th1 (contDiff_th1 hθ i) j

/-- Cutting off `H²` data supported near a compact subset of `V` and reflecting. -/
theorem cutoff_seeley [CompleteSpace F] {V : Opens (E n)} {u : E n → F} {d : Fin n → E n → F}
    {dd : Fin n → Fin n → E n → F} (h : H2Data V u d dd) {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ∩ Hs ⊆ V) :
    ∃ (DW : Fin n → E n → F) (DDW : Fin n → Fin n → E n → F),
      H2c (⊤ : Opens (E n)) (refl seeleyC seeleyL (fun x => ψ x • u x)) DW DDW ∧
      MemLp (refl seeleyC seeleyL (fun x => ψ x • u x)) 2 volume ∧
      (∀ i, MemLp (DW i) 2 volume) ∧ (∀ i j, MemLp (DDW i j) 2 volume) := by
  set a : E n → F := fun x => ψ x • u x with ha
  set D : Fin n → E n → F := fun i x => ψ x • d i x + th1 ψ i x • u x with hD
  set DD : Fin n → Fin n → E n → F := fun i j x =>
    (ψ x • dd i j x + th1 ψ j x • d i x) + (th1 ψ i x • d j x + th2 ψ i j x • u x) with hDD
  have hH := h.h2.smul hψ
  have hup : H2c (upO n) a D DD := by
    refine H2c.extend hH fun x hx hx1 => ?_
    have hxψ : x ∉ tsupport ψ := fun hxt => hx1 ⟨hψV ⟨hxt, up_subset_Hs hx⟩, hx⟩
    refine ⟨⟨(tsupport ψ)ᶜ, (isClosed_tsupport ψ).isOpen_compl⟩, hxψ, fun y hy => ?_⟩
    have hy' : y ∉ tsupport ψ := hy
    have e0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy'
    refine ⟨by simp [ha, e0], fun i => by simp [hD, e0, th1_eq_zero hy'], fun i j => ?_⟩
    simp [hDD, e0, th1_eq_zero hy', th2_eq_zero hy']
  -- `L²` bounds
  have hK : tsupport ψ ∩ Hs ⊆ (V : Set (E n)) ∩ Hs := fun x hx => ⟨hψV hx, hx.2⟩
  have hKc : IsCompact (tsupport ψ ∩ Hs) := hψc.isCompact.inter_right isClosed_Hs
  have mu : MemLp u 2 (volume.restrict (tsupport ψ ∩ Hs)) := h.l2u _ hK hKc
  have md : ∀ i, MemLp (d i) 2 (volume.restrict (tsupport ψ ∩ Hs)) := fun i => h.l2d i _ hK hKc
  have mdd : ∀ i j, MemLp (dd i j) 2 (volume.restrict (tsupport ψ ∩ Hs)) :=
    fun i j => h.l2dd i j _ hK hKc
  have cψ := hψ.continuous
  have k1 : ∀ i, HasCompactSupport (th1 ψ i) := fun i => hψc.fderiv_apply (𝕜 := ℝ) (axis i)
  have k2 : ∀ i j, HasCompactSupport (th2 ψ i j) := fun i j => (k1 i).fderiv_apply (𝕜 := ℝ) (axis j)
  have c1 : ∀ i, Continuous (th1 ψ i) := fun i => (contDiff_th1 hψ i).continuous
  have c2 : ∀ i j, Continuous (th2 ψ i j) := fun i j => (contDiff_th2 hψ i j).continuous
  have s1 : ∀ i, tsupport (th1 ψ i) ⊆ tsupport ψ := fun i => tsupport_th1_subset ψ i
  have s2 : ∀ i j, tsupport (th2 ψ i j) ⊆ tsupport ψ := fun i j => tsupport_th2_subset ψ i j
  have ia : MemLp ((up : Set (E n)).indicator a) 2 volume :=
    memLp_up_indicator_smul hψc cψ hψc subset_rfl mu
  have indadd : ∀ (f g : E n → F), (up : Set (E n)).indicator (fun x => f x + g x) =
      (up : Set (E n)).indicator f + (up : Set (E n)).indicator g := fun f g => by
    funext x; by_cases hx : x ∈ (up : Set (E n)) <;> simp [indicator_of_mem, indicator_of_notMem, hx]
  have iD : ∀ i, MemLp ((up : Set (E n)).indicator (D i)) 2 volume := fun i => by
    have := (memLp_up_indicator_smul hψc cψ hψc subset_rfl (md i)).add
      (memLp_up_indicator_smul hψc (c1 i) (k1 i) (s1 i) mu)
    simpa only [hD, indadd] using this
  have iDD : ∀ i j, MemLp ((up : Set (E n)).indicator (DD i j)) 2 volume := fun i j => by
    have e1 := memLp_up_indicator_smul hψc cψ hψc subset_rfl (mdd i j)
    have e2 := memLp_up_indicator_smul hψc (c1 j) (k1 j) (s1 j) (md i)
    have e3 := memLp_up_indicator_smul hψc (c1 i) (k1 i) (s1 i) (md j)
    have e4 := memLp_up_indicator_smul hψc (c2 i j) (k2 i j) (s2 i j) mu
    simpa only [hDD, indadd] using (e1.add e2).add (e3.add e4)
  obtain ⟨s1', s2', m0, m1, m2⟩ := seeley_h2 ia iD iDD hup.1 hup.2
  exact ⟨fun i => refl (cvec i seeleyC) seeleyL (D i),
    fun i j => refl (cvec j (cvec i seeleyC)) seeleyL (DD i j), ⟨s1', s2'⟩, m0, m1, m2⟩

end LocalCalderon.G9
