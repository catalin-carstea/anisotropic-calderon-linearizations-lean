module

public import Proof.LocalCalderon.GlobalN1SignedNormalReads
public import Proof.LocalCalderon.GlobalN1WeightedSlices
public import Proof.LocalCalderon.GlobalN1Bulk
import Mathlib

/-! # Weighted reads in normalized signed coordinates -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Matrix LocalCalderon.Global.Cap
open scoped ContDiff Manifold

variable {m : ℕ}

def weightedNormalBlock (J : ℂ) (G : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  fun i => Fin.cases (Fin.cases J fun _ => 0) (fun a => Fin.cases 0 (G a)) i

@[simp] theorem weightedNormalBlock_zero_zero (J : ℂ) (G : Matrix (Fin m) (Fin m) ℂ) :
    weightedNormalBlock J G 0 0 = J := rfl

@[simp] theorem weightedNormalBlock_zero_succ (J : ℂ) (G : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) :
    weightedNormalBlock J G 0 j.succ = 0 := rfl

@[simp] theorem weightedNormalBlock_succ_zero (J : ℂ) (G : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    weightedNormalBlock J G i.succ 0 = 0 := rfl

@[simp] theorem weightedNormalBlock_succ_succ (J : ℂ) (G : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    weightedNormalBlock J G i.succ j.succ = G i j := rfl

@[simp] theorem normalMagneticBlock_zero (a : Fin m → ℂ) : normalMagneticBlock a 0 = 0 := rfl

@[simp] theorem normalMagneticBlock_succ (a : Fin m → ℂ) (i : Fin m) :
    normalMagneticBlock a i.succ = a i := rfl

namespace SignedNormalCollar

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  {D : ProductBoundaryChart (m + 1) M} {g : Metric (m + 1) M}
  {A : Form (m + 1) M} {q : M → ℂ}

theorem reads_magnetic {center : E (m + 1)} (S : SignedNormalCollar D g A q center)
    (z : E m) (t : ℝ) :
    S.reads.magnetic (euclideanCollar m (z, t)) = normalMagneticBlock (S.collar.a z.ofLp t) := by
  let p : (Fin m → ℝ) × ℝ := (z.ofLp, t)
  change normalMagneticBlock (S.collar.a ((plainCollar m).symm (plainCollar m p)).1
    ((plainCollar m).symm (plainCollar m p)).2) = _
  rw [(plainCollar m).symm_apply_apply]

theorem reads_potential {center : E (m + 1)} (S : SignedNormalCollar D g A q center)
    (z : E m) (t : ℝ) :
    S.reads.potential (euclideanCollar m (z, t)) = S.collar.q z.ofLp t := by
  let p : (Fin m → ℝ) × ℝ := (z.ofLp, t)
  change S.collar.q ((plainCollar m).symm (plainCollar m p)).1
    ((plainCollar m).symm (plainCollar m p)).2 = _
  rw [(plainCollar m).symm_apply_apply]

theorem reads_weightedInverse {center : E (m + 1)} (S : SignedNormalCollar D g A q center)
    (z : E m) (t : ℝ) :
    S.reads.weightedInverse (euclideanCollar m (z, t)) = weightedNormalBlock
      (WeightedJet.normalDensity (S.collar.h z.ofLp t) : ℂ)
      ((WeightedJet.tangentialDensity (S.collar.h z.ofLp t)).map (Complex.ofReal : ℝ → ℂ)) := by
  let p : (Fin m → ℝ) × ℝ := (z.ofLp, t)
  change S.reads.weightedInverse (plainCollar m p) = _
  ext i j
  unfold SignedMagneticReads.weightedInverse
  simp only [Matrix.of_apply]
  rw [S.reads_density, S.reads_inverse]
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ j <;> simp [p]
  · intro i'
    refine Fin.cases ?_ ?_ j
    · simp
    · intro j'
      simp [p, WeightedJet.tangentialDensity, Complex.ofReal_mul]

theorem reads_weightedMagnetic {center : E (m + 1)} (S : SignedNormalCollar D g A q center)
    (z : E m) (t : ℝ) :
    weightedMagnetic (S.reads.weightedInverse (euclideanCollar m (z, t)))
      (S.reads.magnetic (euclideanCollar m (z, t))) =
      normalMagneticBlock (fun j => S.collar.weightedMagneticSlice z.ofLp j t) := by
  rw [S.reads_weightedInverse, S.reads_magnetic]
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [weightedMagnetic, Fin.sum_univ_succ]
  · intro j'
    simp [weightedMagnetic, Fin.sum_univ_succ, Collar.weightedMagneticSlice]

theorem reads_weightedElectric {center : E (m + 1)} (S : SignedNormalCollar D g A q center)
    (z : E m) (t : ℝ) :
    weightedElectric (S.reads.weightedInverse (euclideanCollar m (z, t)))
      (S.reads.magnetic (euclideanCollar m (z, t)))
      ((S.reads.density (euclideanCollar m (z, t)) : ℂ) * S.reads.potential (euclideanCollar m (z, t))) =
      S.collar.weightedElectricSlice z.ofLp t := by
  rw [S.reads_weightedInverse, S.reads_magnetic, S.reads_potential]
  have hJ := S.reads_density ((z.ofLp, t) : (Fin m → ℝ) × ℝ)
  change S.reads.density (euclideanCollar m (z, t)) = _ at hJ
  rw [hJ]
  simp [weightedElectric, Fin.sum_univ_succ, Collar.weightedElectricSlice,
    Collar.weightedPotentialSlice, Collar.quadraticMagneticSlice]

end SignedNormalCollar
end LocalCalderon.GlobalN1
