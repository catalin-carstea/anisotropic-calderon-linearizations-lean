module

public import Proof.LocalCalderon.CollarF1CurrentGeometry
public import Proof.LocalCalderon.CollarF1PerturbationCaller
import Proof.LocalCalderon.CollarF1BoundaryFlux
import Proof.LocalCalderon.CollarF1CovDiv
import Proof.LocalCalderon.CollarF1CurrentTest
import Proof.LocalCalderon.CollarF1TangentialIdentity
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set Filter MeasureTheory
open scoped ContDiff Topology
variable {n : ℕ}

def tangentCurrent (h g : MetricField n) (k : ℝ) (l u : P n → ℝ)
    (z : E (n + n)) (i : Fin (n + n)) : ℝ :=
  let A := tangentialA h g l
  let fl := l ∘ (PU.pe n).symm
  let fu := u ∘ (PU.pe n).symm
  Jg (blockMetric h g) z *
    rellichCurrent A (fun y j => fl y ^ (k - 1) * energyFlux A fl y j) fu z i

private theorem tangentialAlpha_contDiffAt {g : MetricField n} {l : P n → ℝ} {p : P n}
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun y => g y i j) p.2)
    (hI : ∀ i j, ContDiffAt ℝ 1 (fun y => (g y)⁻¹ i j) p.2)
    (hl : ContDiffAt ℝ 2 l p) : ContDiffAt ℝ 1 (tangentialAlpha g l) p := by
  unfold tangentialAlpha gInner
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact (((hG i j).comp p contDiffAt_snd).mul
    (dyGrad_contDiffAt hI hl i)).mul (dyGrad_contDiffAt hI hl j)

private theorem tangentialA_contDiffAt {h g : MetricField n} {l : P n → ℝ} {p : P n}
    (hI : ∀ i j, ContDiffAt ℝ 1 (fun x => (h x)⁻¹ i j) p.1)
    (gG : ∀ i j, ContDiffAt ℝ 1 (fun y => g y i j) p.2)
    (gI : ∀ i j, ContDiffAt ℝ 1 (fun y => (g y)⁻¹ i j) p.2)
    (hl : ContDiffAt ℝ 2 l p) (i j : Fin (n + n)) :
    ContDiffAt ℝ 1 (fun q => tangentialA h g l q i j) (PU.pe n p) := by
  let e := PU.pe n
  have hA := tangentialAlpha_contDiffAt gG gI hl
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  have hcomp {f : P n → ℝ} (hf : ContDiffAt ℝ 1 f p) :
      ContDiffAt ℝ 1 (fun z => f (e.symm z)) (e p) := by
    have hh : ContDiffAt ℝ 1 f (e.symm (e p)) := by simpa using hf
    exact hh.comp _ e.symm.contDiff.contDiffAt
  rcases i with i | i <;> rcases j with j | j
  · simpa only [tangentialA, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul, Function.comp_apply, e] using
      hcomp (hA.mul ((hI i j).comp p contDiffAt_fst))
  · simpa only [tangentialA, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] using (contDiffAt_const (c := (0 : ℝ)))
  · simpa only [tangentialA, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using (contDiffAt_const (c := (0 : ℝ)))
  · simpa only [tangentialA, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Function.comp_apply, e] using hcomp (((gI i j).comp p contDiffAt_snd).neg)

private theorem tangentialA_symm_at {h g : MetricField n} {l : P n → ℝ} {p : P n}
    (hS : (h p.1).transpose = h p.1) (gS : (g p.2).transpose = g p.2) (i j : Fin (n+n)) :
    tangentialA h g l (PU.pe n p) i j = tangentialA h g l (PU.pe n p) j i := by
  have hI : ((h p.1)⁻¹).transpose = (h p.1)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS]
  have gI : ((g p.2)⁻¹).transpose = (g p.2)⁻¹ := by rw [Matrix.transpose_nonsing_inv, gS]
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [tangentialA_entries, tangentialA_entries]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, Matrix.neg_apply]
  · exact congrArg (fun z => tangentialAlpha g l p • z) (congrFun (congrFun hI j) i)
  · exact congrArg Neg.neg (congrFun (congrFun gI j) i)

private theorem contDiffAt_flat {f : P n → ℝ} {p : P n} {d : ℕ∞ω}
    (hf : ContDiffAt ℝ d f p) : ContDiffAt ℝ d (f ∘ (PU.pe n).symm) (PU.pe n p) := by
  have hh : ContDiffAt ℝ d f ((PU.pe n).symm (PU.pe n p)) := by simpa using hf
  exact hh.comp _ (PU.pe n).symm.contDiff.contDiffAt

private theorem contDiffAt_energyFlux {d : ℕ} {A : E d → Matrix (Fin d) (Fin d) ℝ}
    {f : E d → ℝ} {z : E d} (hA : ∀ i j, ContDiffAt ℝ 1 (fun q => A q i j) z)
    (hf : ContDiffAt ℝ 2 f z) (i : Fin d) :
    ContDiffAt ℝ 1 (fun q => energyFlux A f q i) z := by
  unfold energyFlux
  refine ContDiffAt.sum fun j _ => (hA i j).mul ?_
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem contDiffAt_rellichCurrent {d : ℕ} {A : E d → Matrix (Fin d) (Fin d) ℝ}
    {f : E d → ℝ} {X : E d → Fin d → ℝ} {z : E d}
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun q => A q i j) z) (hf : ContDiffAt ℝ 2 f z)
    (hX : ∀ i, ContDiffAt ℝ 1 (fun q => X q i) z) (i : Fin d) :
    ContDiffAt ℝ 1 (fun q => rellichCurrent A X f q i) z := by
  unfold rellichCurrent coordDot fluxEnergy
  have hd (j) : ContDiffAt ℝ 1 (d1 f j) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact ((contDiffAt_const.mul (ContDiffAt.sum fun j _ => (hX j).mul (hd j))).mul
    (contDiffAt_energyFlux hA hf i)).sub
      ((hX i).mul (ContDiffAt.sum fun j _ => (hd j).mul (contDiffAt_energyFlux hA hf j)))

private theorem collar_tangentialA_contDiffAt (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hx : p.1 ∈ C.Ωc) (hy : p.2 ∈ C.Ωc)
    (hl : ContDiffAt ℝ 2 (C.ell m s) p) (i j) :
    ContDiffAt ℝ 1 (fun z => tangentialA (C.h m s 0) (C.h m s 1) (C.ell m s) z i j)
      (PU.pe n p) :=
  tangentialA_contDiffAt
    (fun i j => (collar_h_inv_entry C m hs 0 hx i j).of_le (by simp))
    (fun i j => (((collar_h_smoothElliptic C m hs 1).1 i j).contDiffAt
      (C.Ωc.isOpen.mem_nhds hy)).of_le (by simp))
    (fun i j => (collar_h_inv_entry C m hs 1 hy i j).of_le (by simp)) hl i j

theorem tangentCurrent_contDiffAt (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hx : p.1 ∈ C.Ωc) (hy : p.2 ∈ C.Ωc) (hL : 0 < C.ell m s p)
    (hl : ContDiffAt ℝ 2 (C.ell m s) p) {u : P n → ℝ} (hu : ContDiffAt ℝ 2 u p)
    (k : ℝ) (i : Fin (n+n)) :
    ContDiffAt ℝ 1 (fun z => tangentCurrent (C.h m s 0) (C.h m s 1) k (C.ell m s) u z i)
      (PU.pe n p) := by
  have hfl := contDiffAt_flat hl
  have hfu := contDiffAt_flat hu
  have hLp : 0 < (C.ell m s ∘ (PU.pe n).symm) (PU.pe n p) := by simpa using hL
  have hw : ContDiffAt ℝ 1 (fun z => (C.ell m s ∘ (PU.pe n).symm) z ^ (k - 1)) (PU.pe n p) :=
    (Real.contDiffAt_rpow_const_of_ne hLp.ne').comp _ (hfl.of_le (by norm_num))
  exact ((contDiffAt_collar_productDensity C m hs hx hy).of_le (by simp)).mul
    (contDiffAt_rellichCurrent (collar_tangentialA_contDiffAt C m hs hx hy hl) hfu
      (fun j => hw.mul (contDiffAt_energyFlux (collar_tangentialA_contDiffAt C m hs hx hy hl) hfl j)) i)

theorem tangentCurrent_flux (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hx : p.1 ∈ C.Ωc) (hy : p.2 ∈ C.Ωc) (hL : 0 < C.ell m s p)
    (hl : DifferentiableAt ℝ (C.ell m s) p)
    (heik : let X := dxGrad (C.h m s 0) (C.ell m s) p
            gInner (C.h m s 0) p.1 X X = 1)
    (u : P n → ℝ) (k : ℝ) :
    0 ≤ coordDot (fun i => d1 (C.ell m s ∘ (PU.pe n).symm) i (PU.pe n p))
      (tangentCurrent (C.h m s 0) (C.h m s 1) k (C.ell m s) u (PU.pe n p)) := by
  let h := C.h m s 0
  let g := C.h m s 1
  let l := C.ell m s
  let q := PU.pe n p
  let A := tangentialA h g l
  let fl := l ∘ (PU.pe n).symm
  let fu := u ∘ (PU.pe n).symm
  let V := fun z i => fl z ^ (k - 1) * energyFlux A fl z i
  have hLq : 0 < fl q := by simpa [fl, q, l] using hL
  have hh := (collar_h_smoothElliptic C m hs 0).2 _ hx
  have hg := (collar_h_smoothElliptic C m hs 1).2 _ hy
  have hS := tangentialA_symm_at (l := l) (hh.isHermitian.isSymm.eq) (hg.isHermitian.isSymm.eq)
  have ht : coordDot (fun i => d1 fl i q) (V q) = 0 := by
    have ht0 := tangentialA_exact h g hl hh hg heik
    change coordDot (fun i => d1 fl i q) (energyFlux A fl q) = 0 at ht0
    simp only [V, coordDot, mul_left_comm (d1 _ _ _), ← Finset.mul_sum]
    change fl q ^ (k - 1) * coordDot (fun i => d1 fl i q) (energyFlux A fl q) = 0
    rw [ht0, mul_zero]
  have hf := tangential_cutoff_flux (u := fu) (V := V) (w := fl q ^ (k - 1)) (c := 1)
    hS (χ := fl) (fun i => (one_mul _).symm) (fun _ => rfl) ht
  change 0 ≤ coordDot (fun i => d1 fl i q)
    (fun i => Jg (blockMetric h g) q * rellichCurrent A V fu q i)
  simp only [coordDot, mul_left_comm (d1 _ _ _), ← Finset.mul_sum]
  change 0 ≤ Jg (blockMetric h g) q *
    coordDot (fun i => d1 fl i q) (rellichCurrent A V fu q)
  rw [hf]
  have hw : 0 ≤ fl q ^ (k - 1) := Real.rpow_nonneg hLq.le _
  have hJ : 0 ≤ Jg (blockMetric h g) q := Real.sqrt_nonneg _
  positivity

theorem tangentCurrent_divergence (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hx : p.1 ∈ C.Ωc) (hy : p.2 ∈ C.Ωc) (hL : 0 < C.ell m s p)
    (hl : ContDiffAt ℝ 2 (C.ell m s) p) {u : P n → ℝ} (hu : ContDiffAt ℝ 2 u p)
    (heik : let X := dxGrad (C.h m s 0) (C.ell m s) p
            gInner (C.h m s 0) p.1 X X = 1) (k : ℝ) :
    let h := C.h m s 0
    let g := C.h m s 1
    let l := C.ell m s
    let q := PU.pe n p
    let A := tangentialA h g l
    let fl := l ∘ (PU.pe n).symm
    let fu := u ∘ (PU.pe n).symm
    let ρ := Jg h p.1 * Jg g p.2
    let v := coordDot (energyFlux A fl q) (fun i => d1 fu i q)
    let Pu := covDiv (blockMetric h g) (energyFlux A fu) q
    coordDiv (tangentCurrent h g k l u) q =
      ρ * (l p ^ (k - 2) * (2 * l p * v * Pu + tangentialBulk k h g l u p)) := by
  dsimp only
  let h := C.h m s 0
  let g := C.h m s 1
  let l := C.ell m s
  let q := PU.pe n p
  let A := tangentialA h g l
  let fl := l ∘ (PU.pe n).symm
  let fu := u ∘ (PU.pe n).symm
  let w := fun z => fl z ^ (k - 1)
  let V := fun z i => w z * energyFlux A fl z i
  let G := blockMetric h g
  have hfl := contDiffAt_flat hl
  have hfu := contDiffAt_flat hu
  have hLq : 0 < fl q := by simpa [fl, q, l] using hL
  have hA := collar_tangentialA_contDiffAt C m hs hx hy hl
  have hA' (i j) : DifferentiableAt ℝ (fun z => A z i j) q :=
    (hA i j).differentiableAt one_ne_zero
  have hw1 : ContDiffAt ℝ 1 w q :=
    (Real.contDiffAt_rpow_const_of_ne hLq.ne').comp _ (hfl.of_le (by norm_num))
  have hw' (i) : d1 w i q = ((k - 1) * fl q ^ (k - 2)) * d1 fl i q := by
    have hw'' : k - 1 - 1 = k - 2 := by ring
    unfold d1 w
    rw [((hfl.differentiableAt (by norm_num)).hasFDerivAt.rpow_const
      (Or.inl hLq.ne') (p := k - 1)).fderiv, hw'']
    rfl
  have hh := (collar_h_smoothElliptic C m hs 0).2 _ hx
  have hg := (collar_h_smoothElliptic C m hs 1).2 _ hy
  have hS₁ := collar_h_symm_germ C m hs 0 hx
  have hS₂ := collar_h_symm_germ C m hs 1 hy
  have hG₁ (i j) : ContDiffAt ℝ 1 (fun z => h z i j) p.1 :=
    (((collar_h_smoothElliptic C m hs 0).1 i j).contDiffAt
      (C.Ωc.isOpen.mem_nhds hx)).of_le (by simp)
  have hG₂ (i j) : ContDiffAt ℝ 1 (fun z => g z i j) p.2 :=
    (((collar_h_smoothElliptic C m hs 1).1 i j).contDiffAt
      (C.Ωc.isOpen.mem_nhds hy)).of_le (by simp)
  have hG' (i j) : DifferentiableAt ℝ (fun z => G z i j) q :=
    (contDiffAt_blockMetric_entry hG₁ hG₂ i j).differentiableAt one_ne_zero
  have hdet : 0 < (G q).det := by
    change 0 < (blockMetric h g (PU.pe n p)).det
    rw [blockMetric_det]
    exact mul_pos hh.det_pos hg.det_pos
  have hV (i) : DifferentiableAt ℝ (fun z => rellichCurrent A V fu z i) q :=
    (contDiffAt_rellichCurrent hA hfu (fun j => hw1.mul (contDiffAt_energyFlux hA hfl j)) i).differentiableAt one_ne_zero
  have ht : coordDot (fun i => d1 fl i q) (energyFlux A fl q) = 0 :=
    tangentialA_exact h g (hl.differentiableAt (by norm_num)) hh hg heik
  have hR := weighted_gradient_covRellich hA'
    (tangentialA_symm_at (l := l) hS₁.self_of_nhds hS₂.self_of_nhds)
    (blockMetric_symm_germ hS₁ hS₂) (hw1.differentiableAt one_ne_zero) hfl hfu hw'
  change coordDiv (fun z i => Jg G z * rellichCurrent A V fu z i) q = _
  rw [coordDiv_Jg_mul hG' hdet (blockMetric_symm_germ hS₁ hS₂) hV, blockMetric_density _ _ _ hh.det_pos.le]
  dsimp only at hR
  rw [hR]
  rw [ht, mul_zero, zero_add]
  have hwq : w q = l p ^ (k - 2) * l p := by
    change fl q ^ (k - 1) = l p ^ (k - 2) * l p
    rw [show fl q = l p by simp [fl, q], show k - 1 = k - 2 + 1 by ring,
      Real.rpow_add hL, Real.rpow_one]
  rw [hwq]
  simp only [tangentialBulk]
  rw [show fl q = l p by simp [fl, q]]
  change (Jg h p.1 * Jg g p.2) * _ = (Jg h p.1 * Jg g p.2) * _
  congr 1
  ring

end LocalCalderon.Thm21.Geom.Energy
