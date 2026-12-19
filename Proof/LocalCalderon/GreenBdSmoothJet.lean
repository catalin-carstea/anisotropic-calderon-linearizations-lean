module

public import Proof.LocalCalderon.Thm21Defs
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB.SM

open MeasureTheory TopologicalSpace Metric Set Filter
open scoped ContDiff

variable {n : ℕ}

/-- The component of the `m`-th derivative of `w` along the coordinate directions `p`. -/
def jet (w : E n → ℂ) (m : ℕ) (p : Fin m → Fin n) (z : E n) : ℂ :=
  iteratedFDeriv ℝ m w z (fun j => axis (p j))

theorem axis_cons (a : Fin n) {m : ℕ} (p : Fin m → Fin n) :
    (fun j => axis ((Fin.cons a p : Fin (m + 1) → Fin n) j)) =
      Fin.cons (axis a) (fun j => axis (p j)) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem jet_hasFDerivAt {w : E n → ℂ} {m : ℕ} {z : E n} (hw : ContDiffAt ℝ (m + 1 : ℕ) w z)
    (p : Fin m → Fin n) :
    HasFDerivAt (jet w m p)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E n) ℂ (fun j => axis (p j))).comp
        (fderiv ℝ (iteratedFDeriv ℝ m w) z)) z := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m w) z :=
    hw.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E n) ℂ
    (fun j => axis (p j))).hasFDerivAt.comp z hd.hasFDerivAt

theorem jet_fderiv_apply {w : E n → ℂ} {m : ℕ} {z : E n} (hw : ContDiffAt ℝ (m + 1 : ℕ) w z)
    (p : Fin m → Fin n) (a : Fin n) :
    fderiv ℝ (jet w m p) z (axis a) = jet w (m + 1) (Fin.cons a p) z := by
  rw [(jet_hasFDerivAt hw p).fderiv]
  change (fderiv ℝ (iteratedFDeriv ℝ m w) z (axis a)) (fun j => axis (p j)) = _
  unfold jet
  rw [axis_cons, iteratedFDeriv_succ_apply_left]
  simp

theorem contDiffAt_jet {w : E n → ℂ} {z : E n} (hw : ContDiffAt ℝ ∞ w z) (m : ℕ)
    (p : Fin m → Fin n) : ContDiffAt ℝ ∞ (jet w m p) z := by
  have h1 : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ m w) z := by
    exact hw.iteratedFDeriv_right (i := m) (m := ∞) (by simp)
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E n) ℂ
    (fun j => axis (p j))).contDiff.comp_contDiffAt z h1)

theorem cd_nat {w : E n → ℂ} {z : E n} (hw : ContDiffAt ℝ ∞ w z) (k : ℕ) :
    ContDiffAt ℝ (k : ℕ) w z :=
  hw.of_le (by exact_mod_cast le_top)

/-- Second derivatives of a jet component. -/
theorem jet_two {w : E n → ℂ} {S : Set (E n)} (hS : IsOpen S) (hw : ContDiffOn ℝ ∞ w S)
    {z : E n} (hz : z ∈ S) (m : ℕ) (p : Fin m → Fin n) (c b : Fin n) :
    jet w (m + 2) (Fin.cons c (Fin.cons b p)) z =
      fderiv ℝ (fderiv ℝ (jet w m p)) z (axis c) (axis b) := by
  have hwz : ∀ y ∈ S, ContDiffAt ℝ ∞ w y := fun y hy => hw.contDiffAt (hS.mem_nhds hy)
  set g := jet w m p with hg
  have hgd : ContDiffAt ℝ ∞ g z := contDiffAt_jet (hwz z hz) m p
  have hfun (b : Fin n) : ∀ y ∈ S, jet w (m + 1) (Fin.cons b p) y = fderiv ℝ g y (axis b) :=
    fun y hy => (jet_fderiv_apply ((hwz y hy).of_le (by exact_mod_cast le_top)) p b).symm
  have h1 := jet_fderiv_apply (w := w) (m := m + 1) (z := z)
    ((hwz z hz).of_le (by exact_mod_cast le_top)) (Fin.cons b p) c
  rw [← h1]
  have hev : (jet w (m + 1) (Fin.cons b p)) =ᶠ[nhds z] fun y => fderiv ℝ g y (axis b) :=
    Filter.eventuallyEq_of_mem (hS.mem_nhds hz) (hfun b)
  rw [hev.fderiv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hgd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have := (ContinuousLinearMap.apply ℝ ℂ (axis b : E n)).hasFDerivAt.comp z hd.hasFDerivAt
  have h2 : fderiv ℝ (fun y => fderiv ℝ g y (axis b)) z =
      (ContinuousLinearMap.apply ℝ ℂ (axis b : E n)).comp (fderiv ℝ (fderiv ℝ g) z) :=
    this.fderiv
  rw [h2]
  rfl

/-- Mixed second derivatives of the jet components commute. -/
theorem jet_swap {w : E n → ℂ} {S : Set (E n)} (hS : IsOpen S) (hw : ContDiffOn ℝ ∞ w S)
    {z : E n} (hz : z ∈ S) (m : ℕ) (p : Fin m → Fin n) (a i : Fin n) :
    jet w (m + 2) (Fin.cons a (Fin.cons i p)) z = jet w (m + 2) (Fin.cons i (Fin.cons a p)) z := by
  have hgd : ContDiffAt ℝ ∞ (jet w m p) z := contDiffAt_jet (hw.contDiffAt (hS.mem_nhds hz)) m p
  rw [jet_two hS hw hz, jet_two hS hw hz]
  exact ((hgd.isSymmSndFDerivAt (by simp)) _ _).symm

/-- Swapping the second and third directions. -/
theorem jet_swap_deep {w : E n → ℂ} {S : Set (E n)} (hS : IsOpen S) (hw : ContDiffOn ℝ ∞ w S)
    {z : E n} (hz : z ∈ S) (m : ℕ) (p : Fin m → Fin n) (c a i : Fin n) :
    jet w (m + 3) (Fin.cons c (Fin.cons a (Fin.cons i p))) z =
      jet w (m + 3) (Fin.cons c (Fin.cons i (Fin.cons a p))) z := by
  have hwz : ∀ y ∈ S, ContDiffAt ℝ ∞ w y := fun y hy => hw.contDiffAt (hS.mem_nhds hy)
  have h1 := jet_fderiv_apply (w := w) (m := m + 2) (z := z)
    (cd_nat (hwz z hz) (m + 2 + 1)) (Fin.cons a (Fin.cons i p)) c
  have h2 := jet_fderiv_apply (w := w) (m := m + 2) (z := z)
    (cd_nat (hwz z hz) (m + 2 + 1)) (Fin.cons i (Fin.cons a p)) c
  have e : jet w (m + 2) (Fin.cons a (Fin.cons i p)) =ᶠ[nhds z]
      jet w (m + 2) (Fin.cons i (Fin.cons a p)) :=
    Filter.eventuallyEq_of_mem (hS.mem_nhds hz) fun y hy => jet_swap hS hw hy m p a i
  have e3 : m + 2 + 1 = m + 3 := rfl
  rw [show jet w (m + 3) (Fin.cons c (Fin.cons a (Fin.cons i p))) z =
      jet w (m + 2 + 1) (Fin.cons c (Fin.cons a (Fin.cons i p))) z from rfl, ← h1,
    show jet w (m + 3) (Fin.cons c (Fin.cons i (Fin.cons a p))) z =
      jet w (m + 2 + 1) (Fin.cons c (Fin.cons i (Fin.cons a p))) z from rfl, ← h2, e.fderiv_eq]

end LocalCalderon.Thm21.GB.SM
