module

public import Proof.LocalCalderon.Geometry
import Mathlib
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Derivatives of complex-valued products and inverses on a manifold -/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
namespace LocalCalderon
open Set
open scoped ContDiff Manifold Topology

section Deriv

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

theorem mfderiv_mul_C {f g : M → ℂ} {x : M} (hf : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℂ) g x) (v : TangentSpace (𝓡∂ n) x) :
    (show ℂ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℂ) (fun z => f z * g z) x v) =
      f x * (show ℂ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℂ) g x v) +
        g x * (show ℂ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℂ) f x v) := by
  have h := congrArg (fun L => L v) (TauCeti.mvfderiv_smul_algebra (𝕜 := ℝ) (I := 𝓡∂ n)
    (F := ℂ) (𝕜' := ℂ) (a := f) (g := g) (x := x) hf hg)
  have h2 : (show ℂ from mvfderiv (𝓡∂ n) (fun z => f z * g z) x v) =
      f x * (show ℂ from mvfderiv (𝓡∂ n) g x v) + (show ℂ from mvfderiv (𝓡∂ n) f x v) * g x := h
  rw [mul_comm (show ℂ from mvfderiv (𝓡∂ n) f x v)] at h2
  exact h2

theorem contMDiff_inv_C {f : M → ℂ} {k : ℕ∞}
    (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) k f) (h0 : ∀ x, f x ≠ 0) :
    ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) k (fun x => (f x)⁻¹) := by
  intro x
  have h1 : ContDiffAt ℂ k (fun z : ℂ => z⁻¹) (f x) := contDiffAt_inv ℂ (h0 x)
  have : ContDiffAt ℝ k (fun z : ℂ => z⁻¹) (f x) := h1.restrict_scalars ℝ
  exact (this.contMDiffAt).comp x (hf x)

theorem contMDiff_mul_C {f g : M → ℂ} {k : ℕ∞}
    (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) k f) (hg : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) k g) :
    ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) k (fun x => f x * g x) := by
  have h : ContDiff ℝ k (fun p : ℂ × ℂ => p.1 * p.2) :=
    (contDiff_fst.mul contDiff_snd)
  exact h.contMDiff.comp (hf.prodMk_space hg)

theorem contMDiff_ofReal_C {c : M → ℝ} {k : ℕ∞}
    (hc : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) k c) :
    ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) k (fun x => ((c x : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.contMDiff.comp hc

theorem mfderiv_ofReal_C {c : M → ℝ} {x : M} (hc : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) c x)
    (v : TangentSpace (𝓡∂ n) x) :
    (show ℂ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℂ) (fun z => ((c z : ℝ) : ℂ)) x v) =
      ((show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) c x v : ℝ) : ℂ) := by
  have := ContinuousLinearMap.mvfderiv_comp_apply Complex.ofRealCLM hc v
  exact this

theorem mfderiv_inv_C {f : M → ℂ} {x : M} (hf : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℂ) f x)
    (hfi : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℂ) (fun z => (f z)⁻¹) x)
    (hfx : f x ≠ 0) (v : TangentSpace (𝓡∂ n) x) :
    (show ℂ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℂ) (fun z => (f z)⁻¹) x v) =
      -((f x)⁻¹ * (f x)⁻¹ * (show ℂ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℂ) f x v)) := by
  have hev : (f * fun z => (f z)⁻¹) =ᶠ[nhds x] 1 :=
    (hf.continuousAt.eventually_ne hfx).mono fun z hz => mul_inv_cancel₀ hz
  have := TauCeti.mvfderiv_apply_eq_neg_mul_mul_of_mul_eq_one (I := 𝓡∂ n) (𝕜 := ℝ) (A := ℂ)
    hf hfi hev (inv_mul_cancel₀ hfx) v
  have e : ∀ a b : ℂ, a * a * b = a * b * a := fun a b => by ring
  rw [e]
  exact this

end Deriv
end LocalCalderon
