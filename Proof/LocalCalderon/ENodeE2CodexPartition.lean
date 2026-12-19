module

public import Proof.LocalCalderon.ENodeE2CodexLocal
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.E2Codex

open Set Filter TopologicalSpace
open scoped ContDiff Topology

variable {n : ℕ}

/-- A tensor of two tests whose supporting open rectangle lies in a prescribed open set. -/
structure RectTest (U : Set (P n)) where
  A : Set (E n)
  B : Set (E n)
  openA : IsOpen A
  openB : IsOpen B
  sub : A ×ˢ B ⊆ U
  left : E n → ℂ
  right : E n → ℂ
  testA : Cross.TestFn A left
  testB : Cross.TestFn B right

def RectTest.eval {U : Set (P n)} (r : RectTest U) (p : P n) : ℂ :=
  r.left p.1 * r.right p.2

def RectTest.mulTensor {U : Set (P n)} (r : RectTest U) {f g : E n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : RectTest U :=
  { r with
    left := fun x => r.left x * f x
    right := fun y => r.right y * g y
    testA := ⟨r.testA.1.mul hf, r.testA.2.1.mul_right,
      tsupport_mul_subset_left.trans r.testA.2.2⟩
    testB := ⟨r.testB.1.mul hg, r.testB.2.1.mul_right,
      tsupport_mul_subset_left.trans r.testB.2.2⟩ }

def RectTest.neg {U : Set (P n)} (r : RectTest U) : RectTest U :=
  { r with
    left := fun x => -r.left x
    testA := ⟨r.testA.1.neg, r.testA.2.1.neg, by simpa using r.testA.2.2⟩ }

@[simp] theorem RectTest.eval_neg {U : Set (P n)} (r : RectTest U) (p : P n) :
    r.neg.eval p = -r.eval p := by simp [RectTest.neg, RectTest.eval]

theorem RectTest.contDiff {U : Set (P n)} (r : RectTest U) : ContDiff ℝ ∞ r.eval :=
  (Cross.testOn_tensor r.testA r.testB).1

theorem exists_rectTest_one {U : Set (P n)} (hU : IsOpen U) {p : P n} (hp : p ∈ U) :
    ∃ r : RectTest U, r.eval =ᶠ[𝓝 p] 1 := by
  obtain ⟨A, B, hAo, hx, hBo, hy, hAB⟩ := mem_nhds_prod_iff'.1 (hU.mem_nhds hp)
  obtain ⟨f, hf, -, hf1, hfc, hfA⟩ :=
    (isCompact_singleton (x := p.1)).exists_contDiff_cutoff_eventuallyEq_one hAo (singleton_subset_iff.2 hx)
  obtain ⟨g, hg, -, hg1, hgc, hgB⟩ :=
    (isCompact_singleton (x := p.2)).exists_contDiff_cutoff_eventuallyEq_one hBo (singleton_subset_iff.2 hy)
  let r : RectTest U := ⟨A, B, hAo, hBo, hAB, fun x => (f x : ℂ), fun y => (g y : ℂ),
    Cross.testFn_ofReal hf hfc hfA, Cross.testFn_ofReal hg hgc hgB⟩
  refine ⟨r, ?_⟩
  have hfe : f =ᶠ[𝓝 p.1] 1 := hf1 p.1 (mem_singleton _)
  have hge : g =ᶠ[𝓝 p.2] 1 := hg1 p.2 (mem_singleton _)
  filter_upwards [hfe.comp_tendsto continuous_fst.continuousAt,
    hge.comp_tendsto continuous_snd.continuousAt] with q hq₁ hq₂
  change f q.1 = 1 at hq₁
  change g q.2 = 1 at hq₂
  simp [r, RectTest.eval, hq₁, hq₂]

def evalList {U : Set (P n)} (l : List (RectTest U)) (p : P n) : ℂ :=
  (l.map fun r => r.eval p).sum

theorem evalList_append {U : Set (P n)} (l k : List (RectTest U)) (p : P n) :
    evalList (l ++ k) p = evalList l p + evalList k p := by simp [evalList]

theorem evalList_mulTensor {U : Set (P n)} (l : List (RectTest U)) {f g : E n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : P n) :
    evalList (l.map fun r => r.mulTensor hf hg) p = evalList l p * (f p.1 * g p.2) := by
  induction l with
  | nil => simp [evalList]
  | cons r l ih =>
    simp only [List.map_cons, evalList, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [RectTest.mulTensor, RectTest.eval]
    ring

theorem evalList_neg {U : Set (P n)} (l : List (RectTest U)) (p : P n) :
    evalList (l.map RectTest.neg) p = -evalList l p := by
  induction l with
  | nil => simp [evalList]
  | cons r l ih =>
    change r.neg.eval p + evalList (l.map RectTest.neg) p = -(r.eval p + evalList l p)
    rw [RectTest.eval_neg, ih, neg_add]

/-- Near a compact subset of an open set, a finite sum of supported tensors equals one. -/
theorem exists_tensor_partition {U D : Set (P n)} (hU : IsOpen U) (hD : IsCompact D)
    (hDU : D ⊆ U) :
    ∃ l : List (RectTest U), ∀ p ∈ D, (fun q => evalList l q) =ᶠ[𝓝 p] 1 := by
  classical
  have hex (p : D) := exists_rectTest_one hU (hDU p.property)
  choose r hr using hex
  let V : D → Set (P n) := fun p => interior ((r p).eval ⁻¹' ({1} : Set ℂ))
  have hV : ∀ p, IsOpen (V p) := fun _ => isOpen_interior
  have hmem : ∀ p : D, (p : P n) ∈ V p :=
    fun p => mem_interior_iff_mem_nhds.2 ((hr p).mono fun _ h => h)
  obtain ⟨t, ht⟩ := hD.elim_finite_subcover V hV
    (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hmem ⟨p, hp⟩⟩)
  have hon (p : D) (q : P n) (hq : q ∈ V p) : (r p).eval =ᶠ[𝓝 q] 1 :=
    (show ∀ᶠ z in 𝓝 q, z ∈ V p from (hV p).mem_nhds hq).mono fun _ h => interior_subset h
  have hfinite : ∀ u : Finset D, ∃ l : List (RectTest U), ∀ (p : D), p ∈ u →
      ∀ q ∈ V p, (fun w => evalList l w) =ᶠ[𝓝 q] 1 := by
    intro u
    induction u using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | @insert p u hpu ih =>
      obtain ⟨l, hl⟩ := ih
      let k := l ++ [r p] ++ (l.map (fun v => (v.mulTensor (r p).testA.1 (r p).testB.1).neg))
      have he q : evalList k q = evalList l q + (r p).eval q -
          evalList l q * (r p).eval q := by
        simp only [k, evalList_append]
        have hmap : (List.map (fun v => (v.mulTensor (r p).testA.1 (r p).testB.1).neg) l) =
            (l.map fun v => v.mulTensor (r p).testA.1 (r p).testB.1).map RectTest.neg := by simp
        rw [hmap, evalList_neg, evalList_mulTensor]
        simp [evalList, RectTest.eval, sub_eq_add_neg]
      refine ⟨k, fun v hv q hq => ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · filter_upwards [hon v q hq] with w hw
        change (r v).eval w = 1 at hw
        change evalList k w = 1
        rw [he, hw]
        ring
      · filter_upwards [hl v hv q hq] with w hw
        change evalList l w = 1 at hw
        change evalList k w = 1
        rw [he, hw]
        ring
  obtain ⟨l, hl⟩ := hfinite t
  refine ⟨l, fun p hp => ?_⟩
  obtain ⟨z, hz⟩ := mem_iUnion.1 (ht hp)
  obtain ⟨hzt, hpz⟩ := mem_iUnion.1 hz
  exact hl z hzt p hpz

#print axioms exists_tensor_partition

end LocalCalderon.Thm21.E2Codex
