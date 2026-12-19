module

public import Proof.LocalCalderon.CollarF1CurrentTransport
public import Proof.LocalCalderon.CollarF1ProductDivergence
import Proof.LocalCalderon.CollarF1Density
import Proof.LocalCalderon.GlobalPatchG5Adm
import Proof.LocalCalderon.PropGermC4Bridge
import Proof.LocalCalderon.CollarD5Dual
import Mathlib

public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set MeasureTheory Filter
open scoped ContDiff Topology
variable {n : ℕ}

theorem collar_h_inv_entry (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (j : Fin 2)
    {x : E n} (hx : x ∈ C.Ωc) (i k : Fin n) :
    ContDiffAt ℝ ∞ (fun y => (C.h m s j y)⁻¹ i k) x :=
  (Global.GP.contDiffOn_inv_entry (collar_h_smoothElliptic C m hs j) i k).contDiffAt
    (C.Ωc.isOpen.mem_nhds hx)

theorem contDiffAt_blockMetric_entry {r : ℕ∞ω} {g₁ g₂ : MetricField n} {p : P n}
    (h₁ : ∀ i j, ContDiffAt ℝ r (fun x => g₁ x i j) p.1)
    (h₂ : ∀ i j, ContDiffAt ℝ r (fun y => g₂ y i j) p.2)
    (a b : Fin (n + n)) :
    ContDiffAt ℝ r (fun z => blockMetric g₁ g₂ z a b) (PU.pe n p) := by
  let e := PU.pe n
  have hx : ContDiffAt ℝ r (fun z => (e.symm z).1) (e p) :=
    contDiff_fst.contDiffAt.comp _ e.symm.contDiff.contDiffAt
  have hy : ContDiffAt ℝ r (fun z => (e.symm z).2) (e p) :=
    contDiff_snd.contDiffAt.comp _ e.symm.contDiff.contDiffAt
  have hh₁ (i j) : ContDiffAt ℝ r (fun z => g₁ (e.symm z).1 i j) (e p) := by
    have hh : ContDiffAt ℝ r (fun x => g₁ x i j) (e.symm (e p)).1 := by simpa using h₁ i j
    exact hh.comp (e p) hx
  have hh₂ (i j) : ContDiffAt ℝ r (fun z => g₂ (e.symm z).2 i j) (e p) := by
    have hh : ContDiffAt ℝ r (fun y => g₂ y i j) (e.symm (e p)).2 := by simpa using h₂ i j
    exact hh.comp (e p) hy
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective b
  rcases i with i | i <;> rcases j with j | j
  · simpa only [blockMetric, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₁] using hh₁ i j
  · simpa only [blockMetric, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] using (contDiffAt_const (c := (0 : ℝ)))
  · simpa only [blockMetric, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using (contDiffAt_const (c := (0 : ℝ)))
  · simpa only [blockMetric, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₂] using hh₂ i j

theorem blockMetric_symm_germ {g₁ g₂ : MetricField n} {p : P n}
    (h₁ : ∀ᶠ x in 𝓝 p.1, (g₁ x).transpose = g₁ x)
    (h₂ : ∀ᶠ y in 𝓝 p.2, (g₂ y).transpose = g₂ y) :
    ∀ᶠ q in 𝓝 (PU.pe n p), (blockMetric g₁ g₂ q).transpose = blockMetric g₁ g₂ q := by
  let e := PU.pe n
  have h1 := (e.symm.continuous.continuousAt.fst (x := e p)).tendsto
  have h2 := (e.symm.continuous.continuousAt.snd (x := e p)).tendsto
  rw [e.symm_apply_apply] at h1 h2
  filter_upwards [h1.eventually h₁, h2.eventually h₂] with q hq₁ hq₂
  have hh := blockMetric_transpose g₁ g₂ (e.symm q) hq₁ hq₂
  change (blockMetric g₁ g₂ (e (e.symm q))).transpose = blockMetric g₁ g₂ (e (e.symm q)) at hh
  simpa only [e.apply_symm_apply] using hh

theorem contDiffAt_blockField_entry {r : ℕ∞ω} {V₁ V₂ : P n → Fin n → ℝ} {p : P n}
    (h₁ : ∀ i, ContDiffAt ℝ r (fun q => V₁ q i) p)
    (h₂ : ∀ i, ContDiffAt ℝ r (fun q => V₂ q i) p) (i : Fin (n + n)) :
    ContDiffAt ℝ r (fun q => blockField V₁ V₂ q i) (PU.pe n p) := by
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
  have hs : ContDiffAt ℝ r ((PU.pe n).symm : E (n+n) → P n) (PU.pe n p) :=
    (PU.pe n).symm.contDiff.contDiffAt
  rcases a with a | a
  · have hh : ContDiffAt ℝ r (fun q => V₁ q a) ((PU.pe n).symm (PU.pe n p)) := by simpa using h₁ a
    simpa only [blockField, Equiv.symm_apply_apply, Sum.elim_inl, Function.comp_def] using hh.comp _ hs
  · have hh : ContDiffAt ℝ r (fun q => V₂ q a) ((PU.pe n).symm (PU.pe n p)) := by simpa using h₂ a
    simpa only [blockField, Equiv.symm_apply_apply, Sum.elim_inr, Function.comp_def] using hh.comp _ hs

theorem coordDiv_weighted_blockField_left {g₁ g₂ : MetricField n} {p : P n}
    {V : P n → Fin n → ℝ}
    (h₁ : (g₁ p.1).PosDef) (h₂ : (g₂ p.2).PosDef)
    (hg₁ : ∀ i j, ContDiffAt ℝ 1 (fun x => g₁ x i j) p.1)
    (hg₂ : ∀ i j, ContDiffAt ℝ 1 (fun y => g₂ y i j) p.2)
    (hs₁ : ∀ᶠ x in 𝓝 p.1, (g₁ x).transpose = g₁ x)
    (hs₂ : ∀ᶠ y in 𝓝 p.2, (g₂ y).transpose = g₂ y)
    (hv : ∀ i, ContDiffAt ℝ 1 (fun q => V q i) p) :
    let g := blockMetric g₁ g₂
    let W := blockField V (fun _ _ => 0)
    coordDiv (fun z i => Jg g z * W z i) (PU.pe n p) =
      (Jg g₁ p.1 * Jg g₂ p.2) * covDiv g₁ (fun x => V (x, p.2)) p.1 := by
  dsimp only
  have hdet : 0 < (blockMetric g₁ g₂ (PU.pe n p)).det := by
    rw [blockMetric_det]
    exact mul_pos h₁.det_pos h₂.det_pos
  have hW (i : Fin (n + n)) : DifferentiableAt ℝ
      (fun q => blockField V (fun _ _ => 0) q i) (PU.pe n p) :=
    (contDiffAt_blockField_entry hv (fun _ => contDiffAt_const (c := (0 : ℝ))) i).differentiableAt
      one_ne_zero
  rw [coordDiv_Jg_mul
    (fun i j => (contDiffAt_blockMetric_entry hg₁ hg₂ i j).differentiableAt one_ne_zero)
    hdet (blockMetric_symm_germ hs₁ hs₂) hW]
  rw [covDiv_blockField g₁ g₂ h₁.det_pos.ne' h₂.det_pos.ne'
    (fun i j => (hg₁ i j).differentiableAt one_ne_zero)
    (fun i j => (hg₂ i j).differentiableAt one_ne_zero)
    (fun i => (hv i).differentiableAt one_ne_zero) (fun _ => differentiableAt_const _),
    blockMetric_density _ _ _ h₁.det_pos.le]
  simp [covDiv, covDerivVec, d1]


theorem dxGrad_contDiffAt {F : P n → ℝ} {p : P n} {g : MetricField n}
    (hg : ∀ i j, ContDiffAt ℝ 1 (fun x => (g x)⁻¹ i j) p.1)
    (hF : ContDiffAt ℝ 2 F p) (i : Fin n) :
    ContDiffAt ℝ 1 (fun q => dxGrad g F q i) p := by
  have hgrad : (fun q => dxGrad g F q i) =ᶠ[nhds p]
      fun q => ∑ j, (g q.1)⁻¹ i j * PG.rx F q j := by
    filter_upwards [hF.eventually (by simp)] with q hq
    simp only [dxGrad, gradVec, rx_fderiv_slice (hq.differentiableAt (by norm_num))]
  refine (ContDiffAt.sum (fun j _ => ?_)).congr_of_eventuallyEq hgrad
  have hr : ContDiffAt ℝ 1 (fun q => PG.rx F q j) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact ((hg i j).comp p contDiffAt_fst).mul hr

theorem dyGrad_contDiffAt {F : P n → ℝ} {p : P n} {g : MetricField n}
    (hg : ∀ i j, ContDiffAt ℝ 1 (fun y => (g y)⁻¹ i j) p.2)
    (hF : ContDiffAt ℝ 2 F p) (i : Fin n) :
    ContDiffAt ℝ 1 (fun q => dyGrad g F q i) p := by
  have hgrad : (fun q => dyGrad g F q i) =ᶠ[nhds p]
      fun q => ∑ j, (g q.2)⁻¹ i j * PG.ry F q j := by
    filter_upwards [hF.eventually (by simp)] with q hq
    simp only [dyGrad, gradVec, ry_fderiv_slice (hq.differentiableAt (by norm_num))]
  refine (ContDiffAt.sum (fun j _ => ?_)).congr_of_eventuallyEq hgrad
  have hr : ContDiffAt ℝ 1 (fun q => PG.ry F q j) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact ((hg i j).comp p contDiffAt_snd).mul hr

theorem coordDot_d1_blockField_left {l : P n → ℝ} {p : P n}
    (hl : DifferentiableAt ℝ l p) (V : P n → Fin n → ℝ) :
    coordDot (fun i => d1 (l ∘ (PU.pe n).symm) i (PU.pe n p))
        (blockField V (fun _ _ => 0) (PU.pe n p)) =
      coordDot (fun i => d1 (fun x => l (x, p.2)) i p.1) (V p) := by
  unfold coordDot
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [blockField, Equiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [d1_comp_pe_symm_real_slice hl]

/-- Regularity of the product density near the short collar. -/
theorem contDiffAt_collar_productDensity (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hx : p.1 ∈ C.Ωc) (hy : p.2 ∈ C.Ωc) :
    ContDiffAt ℝ ∞ (Jg (blockMetric (C.h m s 0) (C.h m s 1))) (PU.pe n p) := by
  let e := PU.pe n
  let h := C.h m s 0
  let g := C.h m s 1
  have hh := collar_h_smoothElliptic C m hs 0
  have hg := collar_h_smoothElliptic C m hs 1
  have h1 := (Thm21.contDiffOn_Jg hh).contDiffAt (C.Ωc.isOpen.mem_nhds hx)
  have h2 := (Thm21.contDiffOn_Jg hg).contDiffAt (C.Ωc.isOpen.mem_nhds hy)
  have hJp : ContDiffAt ℝ ∞ (fun q : P n => Jg h q.1 * Jg g q.2) p :=
    (h1.comp p contDiffAt_fst).mul (h2.comp p contDiffAt_snd)
  have hJq : ContDiffAt ℝ ∞ ((fun q : P n => Jg h q.1 * Jg g q.2) ∘ e.symm) (e p) := by
    have hh' : ContDiffAt ℝ ∞ (fun q : P n => Jg h q.1 * Jg g q.2) (e.symm (e p)) := by simpa
    exact hh'.comp (e p) e.symm.contDiff.contDiffAt
  apply hJq.congr_of_eventuallyEq
  have he₁ : Tendsto (fun q => (e.symm q).1) (𝓝 (e p)) (𝓝 p.1) := by
    have hh := (e.symm.continuous.continuousAt.fst (x := e p)).tendsto
    rwa [e.symm_apply_apply] at hh
  filter_upwards [he₁.eventually (C.Ωc.isOpen.mem_nhds hx)] with q hq
  have he := blockMetric_density h g (e.symm q) (hh.2 _ hq).det_pos.le
  change Jg (blockMetric h g) (e (e.symm q)) = _ at he
  simpa only [e.apply_symm_apply, Function.comp_apply, h, g] using he

end LocalCalderon.Thm21.Geom.Energy
