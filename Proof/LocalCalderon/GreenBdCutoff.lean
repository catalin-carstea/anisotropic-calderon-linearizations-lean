module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.GreenB0Bound
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.InteriorH2Calc
import Proof.LocalCalderon.GreenBdGreenOperator
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open scoped ContDiff

variable {n : ℕ}

/-- The cutoff commutator only contains the zeroth and first jets of the
function being localized. In particular the bounded potential cancels. -/
theorem app_mul_cutoff (L : Op n) {χ u : E n → ℂ} {x : E n}
    (hχ : ContDiffAt ℝ 2 χ x) (hu : ContDiffAt ℝ 2 u x) :
    L.app (fun z => χ z * u z) x = χ x * L.app u x +
      (-(∑ i, ∑ j, L.a x i j *
        (d2 χ i j x * u x + d1 χ j x * d1 u i x + d1 χ i x * d1 u j x)) +
        ∑ i, L.b x i * (d1 χ i x * u x)) := by
  rw [PU.Op.app_eq_d L (hχ.mul hu), PU.Op.app_eq_d L hu]
  simp only [PU.d2_mul hχ hu,
    IH.d1_mul (hχ.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num)),
    mul_add, mul_neg, Finset.mul_sum, Finset.sum_add_distrib]
  have hmain : (∑ i, ∑ j, L.a x i j * (χ x * d2 u i j x)) =
      ∑ i, ∑ j, χ x * (L.a x i j * d2 u i j x) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hdrift : (∑ i, L.b x i * (χ x * d1 u i x)) =
      ∑ i, χ x * (L.b x i * d1 u i x) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hmain, hdrift]
  ring

open MeasureTheory Filter Set TopologicalSpace

/-- Exact localization identity for the supplied kernel. The global operator
is applied to the commutator datum, so the comparison retains the harmonic
correction to a choice of local inverse. -/
theorem green_localization_identity {L : Op n} {U : Opens (E n)} {G : P n → ℂ}
    (hG : GreenKernel L U G) {A : Set (E n)} (hA : IsCompact A) (hAU : A ⊆ U)
    {v f e : E n → ℂ} {dv : E n → E n →L[ℝ] ℂ} {ddv : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hv : H2Loc U v dv ddv) (hvc : HasCompactSupport v) (hvs : tsupport v ⊆ U)
    (hfe : GK0.AdmD A f) (hee : GK0.AdmD A e)
    (heq : L.jet v dv ddv =ᵐ[volume.restrict (U : Set (E n))] f + e) :
    kernelOp U G f =ᵐ[volume.restrict (U : Set (E n))] v - kernelOp U G e := by
  have he' : GK0.AdmD A (f + e) :=
    ⟨hfe.1.add hee.1, fun y hy => by simp [hfe.2 y hy, hee.2 y hy]⟩
  have hcongr : kernelOp U G (L.jet v dv ddv) = kernelOp U G (f + e) := by
    funext x
    exact integral_congr_ae (heq.mono fun y hy => congrArg (G (x, y) * ·) hy)
  have hleft := hG.left_inv v dv ddv hv hvc hvs
  rw [hcongr] at hleft
  have hlin := (green_solOp hG hA hAU).lin f e hfe hee 1
  simp only [one_smul] at hlin
  filter_upwards [hleft, hlin] with y hy₁ hy₂
  change kernelOp U G f y = v y - kernelOp U G e y
  rw [← hy₁, hy₂, Pi.add_apply, add_sub_cancel_right]

end LocalCalderon.Thm21.GB
