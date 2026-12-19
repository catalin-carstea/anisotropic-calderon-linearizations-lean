module

public import Proof.LocalCalderon.ProductUCPEquiv
public import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

/-! Node A2 support: the sum operator `N₁,x + N₂,y` on `E (n+n)` and its transpose action. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PU
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21.IH
open scoped ContDiff Topology

variable {n : ℕ}

/-- Block-diagonal pattern on the sum index. -/
def blkF {α : Type*} [Zero α] (A B : Fin n → Fin n → α) :
    Fin n ⊕ Fin n → Fin n ⊕ Fin n → α
  | Sum.inl i, Sum.inl k => A i k
  | Sum.inr i, Sum.inr k => B i k
  | _, _ => 0

/-- Block-diagonal matrix indexed by `Fin (n+n)`. -/
def blkM {α : Type*} [Zero α] (A B : Matrix (Fin n) (Fin n) α) :
    Matrix (Fin (n + n)) (Fin (n + n)) α :=
  fun I K => blkF (fun i k => A i k) (fun i k => B i k) (finSumFinEquiv.symm I)
    (finSumFinEquiv.symm K)

/-- Concatenated vector indexed by `Fin (n+n)`. -/
def vcat {α : Type*} (u v : Fin n → α) : Fin (n + n) → α :=
  fun I => Sum.elim u v (finSumFinEquiv.symm I)

theorem blkM_apply {α : Type*} [Zero α] (A B : Matrix (Fin n) (Fin n) α) (s t : Fin n ⊕ Fin n) :
    blkM A B (finSumFinEquiv s) (finSumFinEquiv t) = blkF (fun i k => A i k) (fun i k => B i k) s t := by
  simp [blkM]

theorem vcat_apply {α : Type*} (u v : Fin n → α) (s : Fin n ⊕ Fin n) :
    vcat u v (finSumFinEquiv s) = Sum.elim u v s := by
  simp [vcat]

/-- The sum operator `N₁` in the first block and `N₂` in the second block. -/
def SumOp (N₁ N₂ : Op n) : Op (n + n) where
  a w := blkM (N₁.a (proj1 w)) (N₂.a (proj2 w))
  b w := vcat (N₁.b (proj1 w)) (N₂.b (proj2 w))
  c w := N₁.c (proj1 w) + N₂.c (proj2 w)

theorem proj1_pe (p : P n) : proj1 (pe n p) = p.1 := by
  simp [proj1]

theorem proj2_pe (p : P n) : proj2 (pe n p) = p.2 := by
  simp [proj2]

theorem contDiffAt_fst_comp {g : E n → ℂ} {p : P n} (h : ContDiffAt ℝ ∞ g p.1) :
    ContDiffAt ℝ ∞ (fun q : P n => g q.1) p :=
  ContDiffAt.comp p (g := g) (f := Prod.fst) h contDiff_fst.contDiffAt

theorem contDiffAt_snd_comp {g : E n → ℂ} {p : P n} (h : ContDiffAt ℝ ∞ g p.2) :
    ContDiffAt ℝ ∞ (fun q : P n => g q.2) p :=
  ContDiffAt.comp p (g := g) (f := Prod.snd) h contDiff_snd.contDiffAt


theorem pd_zero (s : Fin n ⊕ Fin n) : pd (fun _ : P n => (0 : ℂ)) s = fun _ => 0 := by
  funext q; simp [pd]

theorem sum_appT_zero (N₁ N₂ : Op n) {φ : P n → ℂ} {p : P n} (h : φ =ᶠ[nhds p] 0) :
    (SumOp N₁ N₂).appT (φ ∘ (pe n).symm) (pe n p) = 0 ∧ inX N₁.appT φ p = 0 ∧
      inY N₂.appT φ p = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hc : ContinuousAt (pe n).symm (pe n p) := (pe n).symm.continuous.continuousAt
    have e : (pe n).symm (pe n p) = p := ContinuousLinearEquiv.symm_apply_apply _ _
    have h1 : (φ ∘ (pe n).symm) =ᶠ[nhds (pe n p)] 0 :=
      Filter.Tendsto.eventually (p := fun q => φ q = 0) hc (by rw [e]; exact h)
    exact (app_appT_zero' _ h1).2
  · have hc : ContinuousAt (fun x : E n => (x, p.2)) p.1 := by fun_prop
    have h1 : (fun x => φ (x, p.2)) =ᶠ[nhds p.1] 0 := hc.eventually h
    exact (app_appT_zero' _ h1).2
  · have hc : ContinuousAt (fun y : E n => (p.1, y)) p.2 := by fun_prop
    have h1 : (fun y => φ (p.1, y)) =ᶠ[nhds p.2] 0 := hc.eventually h
    exact (app_appT_zero' _ h1).2

theorem sum_appT_main (N₁ N₂ : Op n) {U₁ U₂ : Set (E n)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (ha₁ : ∀ i k, ContDiffOn ℝ ∞ (fun x => N₁.a x i k) U₁)
    (hb₁ : ∀ i, ContDiffOn ℝ ∞ (fun x => N₁.b x i) U₁)
    (ha₂ : ∀ i k, ContDiffOn ℝ ∞ (fun x => N₂.a x i k) U₂)
    (hb₂ : ∀ i, ContDiffOn ℝ ∞ (fun x => N₂.b x i) U₂)
    {φ : P n → ℂ} (hφ : ContDiff ℝ ∞ φ) {p : P n} (hp1 : p.1 ∈ U₁) (hp2 : p.2 ∈ U₂) :
    (SumOp N₁ N₂).appT (φ ∘ (pe n).symm) (pe n p) = inX N₁.appT φ p + inY N₂.appT φ p := by
  have hsumI : ∀ f : Fin (n + n) → ℂ, ∑ I, f I =
      ∑ i, f (finSumFinEquiv (Sum.inl i)) + ∑ i, f (finSumFinEquiv (Sum.inr i)) := fun f => by
    rw [← Equiv.sum_comp finSumFinEquiv f, Fintype.sum_sum_type]
  have hφp : ContDiffAt ℝ ∞ φ p := hφ.contDiffAt
  -- second order terms
  have hA : ∀ s t, d2 (fun w => (SumOp N₁ N₂).a w (finSumFinEquiv s) (finSumFinEquiv t) *
      (φ ∘ (pe n).symm) w) (finSumFinEquiv s) (finSumFinEquiv t) (pe n p) =
      blkF (fun i k => d2 (fun x => N₁.a x i k * φ (x, p.2)) i k p.1)
        (fun i k => d2 (fun y => N₂.a y i k * φ (p.1, y)) i k p.2) s t := by
    intro s t
    rcases s with i | i <;> rcases t with k | k
    · have hf : (fun w => (SumOp N₁ N₂).a w (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl k)) *
          (φ ∘ (pe n).symm) w) = (fun q : P n => N₁.a q.1 i k * φ q) ∘ (pe n).symm := by
        funext w
        simp only [SumOp, Function.comp_apply]
        rw [blkM_apply]; rfl
      have hc : ContDiffAt ℝ 2 (fun q : P n => N₁.a q.1 i k * φ q) p :=
        ((contDiffAt_fst_comp ((ha₁ i k).contDiffAt (hU₁.mem_nhds hp1))).mul hφp).of_le (by simp)
      rw [hf, d2_comp_pe_symm hc, blkF]
      exact (d2_slice_fst (Φ := fun q : P n => N₁.a q.1 i k * φ q) (x := p.1) (y := p.2) hc i k).symm
    · have hf : (fun w => (SumOp N₁ N₂).a w (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr k)) *
          (φ ∘ (pe n).symm) w) = (fun q : P n => (0 : ℂ)) ∘ (pe n).symm := by
        funext w
        simp only [SumOp, Function.comp_apply]
        rw [blkM_apply]; simp [blkF]
      rw [hf, d2_comp_pe_symm (contDiffAt_const (c := (0 : ℂ))) (Sum.inl i) (Sum.inr k)]
      simp [pd, pd_zero, blkF]
    · have hf : (fun w => (SumOp N₁ N₂).a w (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl k)) *
          (φ ∘ (pe n).symm) w) = (fun q : P n => (0 : ℂ)) ∘ (pe n).symm := by
        funext w
        simp only [SumOp, Function.comp_apply]
        rw [blkM_apply]; simp [blkF]
      rw [hf, d2_comp_pe_symm (contDiffAt_const (c := (0 : ℂ))) (Sum.inr i) (Sum.inl k)]
      simp [pd, pd_zero, blkF]
    · have hf : (fun w => (SumOp N₁ N₂).a w (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr k)) *
          (φ ∘ (pe n).symm) w) = (fun q : P n => N₂.a q.2 i k * φ q) ∘ (pe n).symm := by
        funext w
        simp only [SumOp, Function.comp_apply]
        rw [blkM_apply]; rfl
      have hc : ContDiffAt ℝ 2 (fun q : P n => N₂.a q.2 i k * φ q) p :=
        ((contDiffAt_snd_comp ((ha₂ i k).contDiffAt (hU₂.mem_nhds hp2))).mul hφp).of_le (by simp)
      rw [hf, d2_comp_pe_symm hc, blkF]
      exact (d2_slice_snd (Φ := fun q : P n => N₂.a q.2 i k * φ q) (x := p.1) (y := p.2) hc i k).symm
  -- first order terms
  have hB : ∀ s, d1 (fun w => (SumOp N₁ N₂).b w (finSumFinEquiv s) * (φ ∘ (pe n).symm) w)
      (finSumFinEquiv s) (pe n p) =
      Sum.elim (fun i => d1 (fun x => N₁.b x i * φ (x, p.2)) i p.1)
        (fun i => d1 (fun y => N₂.b y i * φ (p.1, y)) i p.2) s := by
    intro s
    rcases s with i | i
    · have hf : (fun w => (SumOp N₁ N₂).b w (finSumFinEquiv (Sum.inl i)) * (φ ∘ (pe n).symm) w) =
          (fun q : P n => N₁.b q.1 i * φ q) ∘ (pe n).symm := by
        funext w
        simp only [SumOp, Function.comp_apply]
        rw [vcat_apply]; rfl
      have hc : ContDiffAt ℝ 2 (fun q : P n => N₁.b q.1 i * φ q) p :=
        ((contDiffAt_fst_comp ((hb₁ i).contDiffAt (hU₁.mem_nhds hp1))).mul hφp).of_le (by simp)
      rw [hf, d1_comp_pe_symm (hc.differentiableAt (by norm_num))]
      exact (d1_slice_fst (Φ := fun q : P n => N₁.b q.1 i * φ q) (x := p.1) (y := p.2)
        (hc.differentiableAt (by norm_num)) i).symm
    · have hf : (fun w => (SumOp N₁ N₂).b w (finSumFinEquiv (Sum.inr i)) * (φ ∘ (pe n).symm) w) =
          (fun q : P n => N₂.b q.2 i * φ q) ∘ (pe n).symm := by
        funext w
        simp only [SumOp, Function.comp_apply]
        rw [vcat_apply]; rfl
      have hc : ContDiffAt ℝ 2 (fun q : P n => N₂.b q.2 i * φ q) p :=
        ((contDiffAt_snd_comp ((hb₂ i).contDiffAt (hU₂.mem_nhds hp2))).mul hφp).of_le (by simp)
      rw [hf, d1_comp_pe_symm (hc.differentiableAt (by norm_num))]
      exact (d1_slice_snd (Φ := fun q : P n => N₂.b q.2 i * φ q) (x := p.1) (y := p.2)
        (hc.differentiableAt (by norm_num)) i).symm
  have hS2 : ∑ I, ∑ K, d2 (fun w => (SumOp N₁ N₂).a w I K * (φ ∘ (pe n).symm) w) I K (pe n p) =
      ∑ s, ∑ t, d2 (fun w => (SumOp N₁ N₂).a w (finSumFinEquiv s) (finSumFinEquiv t) *
        (φ ∘ (pe n).symm) w) (finSumFinEquiv s) (finSumFinEquiv t) (pe n p) := by
    rw [← Equiv.sum_comp finSumFinEquiv]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Equiv.sum_comp finSumFinEquiv]
  have hS1 : ∑ I, d1 (fun w => (SumOp N₁ N₂).b w I * (φ ∘ (pe n).symm) w) I (pe n p) =
      ∑ s, d1 (fun w => (SumOp N₁ N₂).b w (finSumFinEquiv s) * (φ ∘ (pe n).symm) w)
        (finSumFinEquiv s) (pe n p) := by
    rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Op.appT, inX, inY]
  rw [hS2, hS1]
  simp only [hA, hB, Fintype.sum_sum_type, blkF, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero,
    add_zero, zero_add]
  simp only [SumOp, proj1_pe, proj2_pe, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  ring

end LocalCalderon.Thm21.PU
