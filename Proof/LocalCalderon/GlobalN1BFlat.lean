module

public import Proof.LocalCalderon.GlobalDefs
import Mathlib

/-! # N1, group B2: flatness from vanishing pure normal jets, and composition

`flat_of_normal_jets_abstract` is proved by induction on the order, using tangential vanishing on
the face and Schwarz symmetry inside the half-space.  `flat_comp` is the Faà di Bruno statement
that flatness at a point survives smooth composition.  `flatAgree_of_normal_jets` is the
Euclidean form feeding `FlatAgree`.
-/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1.Jets
open Set Filter Topology
open scoped ContDiff Manifold

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- The half-space `{ℓ ≥ 0}` cut to the open set `U`. -/
def hs (ℓ : E →L[ℝ] ℝ) (U : Set E) : Set E := {y | 0 ≤ ℓ y} ∩ U

/-- Directional derivative within `S`. -/
noncomputable def Dd (S : Set E) (w : E) (G : E → V) : E → V := fun y => fderivWithin ℝ G S y w

section
variable (ℓ : E →L[ℝ] ℝ) (e : E) (he : ℓ e = 1) {U : Set E} (hU : IsOpen U)

include he in
theorem hs_uniqueDiffOn (U : Set E) (hU : IsOpen U) : UniqueDiffOn ℝ (hs ℓ U) := by
  have hH : UniqueDiffOn ℝ {y : E | 0 ≤ ℓ y} := by
    apply uniqueDiffOn_convex
    · exact (convex_halfSpace_ge ℓ.isLinear 0)
    · refine ⟨e, ?_⟩
      apply interior_maximal (t := {y : E | 0 < ℓ y}) (fun y (hy : 0 < ℓ y) => hy.le)
        (isOpen_lt continuous_const ℓ.continuous)
      simp [he]
  exact hH.inter hU

include he in
theorem hs_mem_closure_interior {y : E} (hy : y ∈ hs ℓ U) (hU : IsOpen U) :
    y ∈ closure (interior (hs ℓ U)) := by
  have hconv : Convex ℝ {y : E | 0 ≤ ℓ y} := convex_halfSpace_ge ℓ.isLinear 0
  have hint : (interior {y : E | 0 ≤ ℓ y}).Nonempty := by
    refine ⟨e, ?_⟩
    apply interior_maximal (t := {y : E | 0 < ℓ y}) (fun y (hy : 0 < ℓ y) => hy.le)
      (isOpen_lt continuous_const ℓ.continuous)
    simp [he]
  have h1 : y ∈ closure (interior {y : E | 0 ≤ ℓ y}) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure hy.1
  have h2 : interior (hs ℓ U) = interior {y : E | 0 ≤ ℓ y} ∩ U := by
    unfold hs; rw [interior_inter, hU.interior_eq]
  rw [h2, inter_comm]
  exact hU.inter_closure ⟨hy.2, h1⟩

end

variable {ℓ : E →L[ℝ] ℝ} {e : E} {U : Set E}

theorem contDiffOn_Dd (hu : UniqueDiffOn ℝ (hs ℓ U)) {G : E → V} (hG : ContDiffOn ℝ ∞ G (hs ℓ U))
    (w : E) : ContDiffOn ℝ ∞ (Dd (hs ℓ U) w G) (hs ℓ U) := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ G (hs ℓ U) y) (hs ℓ U) :=
    hG.fderivWithin hu (by simp)
  exact h1.clm_apply contDiffOn_const

/-- A function vanishing on the face has vanishing tangential derivatives there. -/
theorem Dd_tangential_eq_zero (hU : IsOpen U) {G : E → V} (hG : ContDiffOn ℝ ∞ G (hs ℓ U))
    {w : E} (hw : ℓ w = 0) (hG0 : ∀ y ∈ hs ℓ U, ℓ y = 0 → G y = 0) {y : E} (hy : y ∈ hs ℓ U)
    (hy0 : ℓ y = 0) : Dd (hs ℓ U) w G y = 0 := by
  have hd : HasFDerivWithinAt G (fderivWithin ℝ G (hs ℓ U) y) (hs ℓ U) y :=
    ((hG.differentiableOn (by simp)) y hy).hasFDerivWithinAt
  have hγ : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add y
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), y + t • w ∈ hs ℓ U := by
    have : ContinuousAt (fun t : ℝ => y + t • w) 0 := hγ.continuousAt
    have hmem : (fun t : ℝ => y + t • w) 0 ∈ U := by simpa using hy.2
    filter_upwards [this.preimage_mem_nhds (hU.mem_nhds hmem)] with t ht
    refine ⟨?_, ht⟩
    simp [hy0, hw]
  have h1 := hd.comp_hasDerivAt_of_eq (x := (0:ℝ)) (f := fun t : ℝ => y + t • w) hγ
    hev (by simp)
  have h2 : HasDerivAt (G ∘ fun t : ℝ => y + t • w) 0 0 := by
    refine (hasDerivAt_const (0:ℝ) (0:V)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    exact hG0 _ ht (by simp [hy0, hw])
  exact h1.unique h2

theorem Dd_Dd (hu : UniqueDiffOn ℝ (hs ℓ U)) {G : E → V} (hG : ContDiffOn ℝ ∞ G (hs ℓ U))
    (v w : E) {y : E} (hy : y ∈ hs ℓ U) :
    Dd (hs ℓ U) v (Dd (hs ℓ U) w G) y =
      fderivWithin ℝ (fderivWithin ℝ G (hs ℓ U)) (hs ℓ U) y v w := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ G (hs ℓ U) y) (hs ℓ U) :=
    hG.fderivWithin hu (by simp)
  have hdc : DifferentiableWithinAt ℝ (fun y => fderivWithin ℝ G (hs ℓ U) y) (hs ℓ U) y :=
    (h1.differentiableOn (by simp)) y hy
  unfold Dd
  have := fderivWithin_clm_apply (𝕜 := ℝ) (s := hs ℓ U) (x := y)
    (c := fun y => fderivWithin ℝ G (hs ℓ U) y) (u := fun _ => w) (hu y hy) hdc
    (differentiableWithinAt_const w)
  rw [this]
  simp

theorem Dd_comm (he : ℓ e = 1) (hU : IsOpen U) {G : E → V} (hG : ContDiffOn ℝ ∞ G (hs ℓ U))
    (v w : E) {y : E} (hy : y ∈ hs ℓ U) :
    Dd (hs ℓ U) v (Dd (hs ℓ U) w G) y = Dd (hs ℓ U) w (Dd (hs ℓ U) v G) y := by
  have hu := hs_uniqueDiffOn ℓ e he U hU
  have h1 : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ G (hs ℓ U) y) (hs ℓ U) :=
    hG.fderivWithin hu (by simp)
  rw [Dd_Dd hu hG v w hy, Dd_Dd hu hG w v hy]
  have hsym : IsSymmSndFDerivWithinAt ℝ G (hs ℓ U) y :=
    (hG.contDiffWithinAt hy).isSymmSndFDerivWithinAt (by simp [minSmoothness_of_isRCLikeNormedField]) hu
      (hs_mem_closure_interior ℓ e he hy hU) hy
  exact hsym v w

theorem Dd_congr {S : Set E} {f g : E → V} (h : EqOn f g S) (w : E) :
    EqOn (Dd S w f) (Dd S w g) S := fun y hy => by
  unfold Dd
  rw [fderivWithin_congr h (h hy)]

theorem contDiffOn_Dd_iter (hu : UniqueDiffOn ℝ (hs ℓ U)) {G : E → V}
    (hG : ContDiffOn ℝ ∞ G (hs ℓ U)) (w : E) (k : ℕ) :
    ContDiffOn ℝ ∞ ((Dd (hs ℓ U) w)^[k] G) (hs ℓ U) := by
  induction k with
  | zero => simpa using hG
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiffOn_Dd hu ih w

theorem Dd_iter_comm (he : ℓ e = 1) (hU : IsOpen U) {G : E → V}
    (hG : ContDiffOn ℝ ∞ G (hs ℓ U)) (w : E) (k : ℕ) :
    EqOn ((Dd (hs ℓ U) e)^[k] (Dd (hs ℓ U) w G)) (Dd (hs ℓ U) w ((Dd (hs ℓ U) e)^[k] G))
      (hs ℓ U) := by
  have hu := hs_uniqueDiffOn ℓ e he U hU
  induction k with
  | zero => intro y _; rfl
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [Dd_congr ih e hy]
    exact Dd_comm he hU (contDiffOn_Dd_iter hu hG e k) e w hy

variable (ℓ e U) in
/-- Smooth on the half-space piece, with all pure normal derivatives vanishing on the face. -/
def NF (G : E → V) : Prop :=
  ContDiffOn ℝ ∞ G (hs ℓ U) ∧
    ∀ k : ℕ, ∀ y ∈ hs ℓ U, ℓ y = 0 → (Dd (hs ℓ U) e)^[k] G y = 0

theorem NF.dd (he : ℓ e = 1) (hU : IsOpen U) {G : E → V} (hG : NF ℓ e U G) (w : E) :
    NF ℓ e U (Dd (hs ℓ U) w G) := by
  have hu := hs_uniqueDiffOn ℓ e he U hU
  refine ⟨contDiffOn_Dd hu hG.1 w, fun k y hy hy0 => ?_⟩
  rw [Dd_iter_comm he hU hG.1 w k hy]
  set Gk := (Dd (hs ℓ U) e)^[k] G with hGk
  have hGk_s : ContDiffOn ℝ ∞ Gk (hs ℓ U) := contDiffOn_Dd_iter hu hG.1 e k
  have hGk0 : ∀ y ∈ hs ℓ U, ℓ y = 0 → Gk y = 0 := fun y hy hy0 => hG.2 k y hy hy0
  have hw : w = ℓ w • e + (w - ℓ w • e) := by abel
  have hw' : ℓ (w - ℓ w • e) = 0 := by simp [he]
  have h1 : Dd (hs ℓ U) w Gk y = ℓ w • Dd (hs ℓ U) e Gk y + Dd (hs ℓ U) (w - ℓ w • e) Gk y := by
    unfold LocalCalderon.GlobalN1.Jets.Dd
    conv_lhs => rw [hw]
    rw [map_add, map_smul]
  rw [h1, Dd_tangential_eq_zero hU hGk_s hw' hGk0 hy hy0]
  have : Dd (hs ℓ U) e Gk y = 0 := by
    have := hG.2 (k+1) y hy hy0
    rwa [Function.iterate_succ_apply'] at this
  rw [this]; simp

theorem iteratedFDerivWithin_Dd (he : ℓ e = 1) (hU : IsOpen U) {G : E → V}
    (hG : ContDiffOn ℝ ∞ G (hs ℓ U)) (wl : E) (k : ℕ) {y : E} (hy : y ∈ hs ℓ U)
    (m : Fin k → E) :
    iteratedFDerivWithin ℝ k (Dd (hs ℓ U) wl G) (hs ℓ U) y m =
      (iteratedFDerivWithin ℝ k (fun y => fderivWithin ℝ G (hs ℓ U) y) (hs ℓ U) y m) wl := by
  have hu := hs_uniqueDiffOn ℓ e he U hU
  have h1 : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ G (hs ℓ U) y) (hs ℓ U) :=
    hG.fderivWithin hu (by simp)
  have := (ContinuousLinearMap.apply ℝ V wl).iteratedFDerivWithin_comp_left
    (h1.contDiffWithinAt hy) hu hy (i := k) (by simp)
  have e2 : ((ContinuousLinearMap.apply ℝ V wl) ∘ (fun y => fderivWithin ℝ G (hs ℓ U) y))
      = Dd (hs ℓ U) wl G := rfl
  rw [e2] at this
  rw [this]; rfl

theorem iteratedFDerivWithin_eq_zero (he : ℓ e = 1) (hU : IsOpen U) (m : ℕ) :
    ∀ {G : E → V}, NF ℓ e U G → ∀ y ∈ hs ℓ U, ℓ y = 0 →
      iteratedFDerivWithin ℝ m G (hs ℓ U) y = 0 := by
  have hu := hs_uniqueDiffOn ℓ e he U hU
  induction m with
  | zero =>
    intro G hG y hy hy0
    ext m
    simp only [iteratedFDerivWithin_zero_apply]
    simpa using hG.2 0 y hy hy0
  | succ m ih =>
    intro G hG y hy hy0
    ext w
    rw [iteratedFDerivWithin_succ_apply_right hu hy]
    have := iteratedFDerivWithin_Dd he hU hG.1 (w (Fin.last m)) m hy (Fin.init w)
    rw [← this, ih (hG.dd he hU _) y hy hy0]
    rfl

theorem iteratedFDerivWithin_const_normal (he : ℓ e = 1) (hU : IsOpen U) (k : ℕ) :
    ∀ {G : E → V}, ContDiffOn ℝ ∞ G (hs ℓ U) → ∀ {y : E}, y ∈ hs ℓ U →
      iteratedFDerivWithin ℝ k G (hs ℓ U) y (fun _ => e) = (Dd (hs ℓ U) e)^[k] G y := by
  have hu := hs_uniqueDiffOn ℓ e he U hU
  induction k with
  | zero => intro G hG y hy; simp [iteratedFDerivWithin_zero_apply]
  | succ k ih =>
    intro G hG y hy
    rw [iteratedFDerivWithin_succ_apply_right hu hy, Function.iterate_succ_apply]
    have := iteratedFDerivWithin_Dd he hU hG e k hy (Fin.init (fun _ : Fin (k+1) => e))
    have h2 := ih (contDiffOn_Dd hu hG e) hy
    exact this.symm.trans h2

/-- **B2** (abstract form).  A function smooth on the half-space `{ℓ ≥ 0}` near the face, all of
whose pure normal derivatives vanish on the face, is flat there. -/
theorem flat_of_normal_jets_abstract (he : ℓ e = 1) (hU : IsOpen U) {F : E → V}
    (hF : ContDiffOn ℝ ∞ F ({y | 0 ≤ ℓ y} ∩ U))
    (hn : ∀ k : ℕ, ∀ y ∈ U, ℓ y = 0 →
      iteratedFDerivWithin ℝ k F {y | 0 ≤ ℓ y} y (fun _ => e) = 0) :
    ∀ (m : ℕ), ∀ y ∈ U, ℓ y = 0 → iteratedFDerivWithin ℝ m F {y | 0 ≤ ℓ y} y = 0 := by
  intro m y hyU hy0
  have hyS : y ∈ hs ℓ U := ⟨by simp [hy0], hyU⟩
  rw [← iteratedFDerivWithin_inter_open hU hyU]
  refine iteratedFDerivWithin_eq_zero he hU m ⟨hF, fun k z hz hz0 => ?_⟩ y hyS hy0
  rw [← iteratedFDerivWithin_const_normal he hU k hF hz]
  have := hn k z hz.2 hz0
  rwa [← iteratedFDerivWithin_inter_open hU hz.2] at this

/-- **`flat_comp`.**  If all derivatives of `F` vanish within `t` at `φ x`, then all derivatives
of `F ∘ φ` vanish within `s` at `x`, for `φ` smooth within `s` and mapping `s` into `t`. -/
theorem flat_comp {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {F : F' → V} {φ : E' → F'} {s : Set E'}
    {t : Set F'} {x : E'} (hF : ContDiffWithinAt ℝ ∞ F t (φ x))
    (hφ : ContDiffWithinAt ℝ ∞ φ s x) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (hx : x ∈ s) (hst : MapsTo φ s t)
    (hflat : ∀ m : ℕ, iteratedFDerivWithin ℝ m F t (φ x) = 0) (m : ℕ) :
    iteratedFDerivWithin ℝ m (F ∘ φ) s x = 0 := by
  rw [iteratedFDerivWithin_comp hF hφ ht hs hx hst (by simp)]
  ext v
  simp only [FormalMultilinearSeries.taylorComp, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.zero_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp [FormalMultilinearSeries.compAlongOrderedFinpartition, ftaylorSeriesWithin, hflat]

end LocalCalderon.GlobalN1.Jets

namespace LocalCalderon.GlobalN1
open Set
open scoped ContDiff Manifold
open LocalCalderon.Global LocalCalderon

variable {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The unit normal `e₀` of the half-space model. -/
def e0 (n : ℕ) [NeZero n] : E n := EuclideanSpace.single 0 1

/-- **B2** `flat_of_normal_jets`.  A function smooth on the half-space near the face all of whose
pure normal derivatives vanish at the face points of an open set `U` has vanishing jets there. -/
theorem flat_of_normal_jets {F : E n → V} {U : Set (E n)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (range (𝓡∂ n) ∩ U))
    (hn : ∀ k : ℕ, ∀ y ∈ U, y 0 = 0 →
      iteratedFDerivWithin ℝ k F (range (𝓡∂ n)) y (fun _ => e0 n) = 0) :
    ∀ (m : ℕ), ∀ y ∈ U, y 0 = 0 → iteratedFDerivWithin ℝ m F (range (𝓡∂ n)) y = 0 := by
  rw [range_modelWithCornersEuclideanHalfSpace] at hF ⊢
  have := Jets.flat_of_normal_jets_abstract (ℓ := EuclideanSpace.proj (0 : Fin n))
    (e := e0 n) (by simp [e0]) hU hF (by simpa [range_modelWithCornersEuclideanHalfSpace] using hn)
  simpa using this

/-- **B2** in the form used for `FlatAgree`: two functions smooth on the half-space near a face
point whose pure normal derivatives agree on the face have equal full jets there. -/
theorem flatAgree_of_normal_jets {F₁ F₂ : E n → V} {U : Set (E n)} (hU : IsOpen U)
    (h₁ : ContDiffOn ℝ ∞ F₁ (range (𝓡∂ n) ∩ U)) (h₂ : ContDiffOn ℝ ∞ F₂ (range (𝓡∂ n) ∩ U))
    (hn : ∀ k : ℕ, ∀ y ∈ U, y 0 = 0 →
      iteratedFDerivWithin ℝ k F₁ (range (𝓡∂ n)) y (fun _ => e0 n) =
        iteratedFDerivWithin ℝ k F₂ (range (𝓡∂ n)) y (fun _ => e0 n)) :
    ∀ y ∈ U, y 0 = 0 → FlatAgree F₁ F₂ y := by
  have hu : UniqueDiffOn ℝ (range (𝓡∂ n)) := (𝓡∂ n).uniqueDiffOn
  have hcd : ∀ {F : E n → V}, ContDiffOn ℝ ∞ F (range (𝓡∂ n) ∩ U) → ∀ y ∈ U, y 0 = 0 →
      ContDiffWithinAt ℝ ∞ F (range (𝓡∂ n)) y := by
    intro F hF y hyU hy0
    have hy : y ∈ range (𝓡∂ n) ∩ U := ⟨by rw [range_modelWithCornersEuclideanHalfSpace]; simp [hy0], hyU⟩
    exact (contDiffWithinAt_inter (hU.mem_nhds hyU)).1 (hF.contDiffWithinAt hy)
  have hmem : ∀ y ∈ U, y 0 = 0 → y ∈ range (𝓡∂ n) := fun y _ hy0 => by
    rw [range_modelWithCornersEuclideanHalfSpace]; simp [hy0]
  have key := flat_of_normal_jets (F := F₁ - F₂) hU (h₁.sub h₂) (by
    intro k y hyU hy0
    rw [iteratedFDerivWithin_sub_apply ((hcd h₁ y hyU hy0).of_le (by simp)) ((hcd h₂ y hyU hy0).of_le (by simp)) hu
      (hmem y hyU hy0)]
    simp [hn k y hyU hy0])
  intro y hyU hy0 m
  have := key m y hyU hy0
  rw [iteratedFDerivWithin_sub_apply ((hcd h₁ y hyU hy0).of_le (by simp)) ((hcd h₂ y hyU hy0).of_le (by simp)) hu
      (hmem y hyU hy0)] at this
  exact sub_eq_zero.1 this

end LocalCalderon.GlobalN1
