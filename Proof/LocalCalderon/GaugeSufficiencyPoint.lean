module

public import Proof.LocalCalderon.Magnetic
public import Proof.LocalCalderon.TransportDefs
public import Proof.LocalCalderon.GaugeSufficiencyAlg
public import Proof.LocalCalderon.GaugeSufficiencyDeriv
public import Proof.LocalCalderon.GaugeSufficiencyLaplace
import Mathlib

/-! # The pointwise gauge identity for the Green integrand -/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Bundle Set MeasureTheory Matrix
open scoped ContDiff Manifold Topology

section Point

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (m + 1)) N]
  [IsManifold (𝓡∂ (m + 1)) ∞ N]

/-- The derivative of the inverse diffeomorphism undoes the derivative. -/
theorem mfderiv_symm_apply_mfderiv (Φ : M ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ N) (x : M)
    (v : TangentSpace (𝓡∂ (m + 1)) x) :
    mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ.symm (Φ x)
      (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v) = v := by
  have h1 : MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x :=
    Φ.mdifferentiable (by simp) x
  have h2 : MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ.symm (Φ x) :=
    Φ.symm.mdifferentiable (by simp) _
  have := mfderiv_comp x h2 h1
  have hid : (Φ.symm ∘ Φ) = id := by funext z; simp
  rw [hid, mfderiv_id] at this
  exact (congrArg (fun L => L v) this).symm

theorem transportForm_apply (Φ : M ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ N) (ρ u : M → ℂ)
    (Du : Form (m + 1) M) (x : M) (v : TangentSpace (𝓡∂ (m + 1)) x) :
    transportForm Φ ρ u Du (Φ x) (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v) =
      ρ x * Du x v + u x * (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ρ x v) := by
  have hs : Φ.symm (Φ x) = x := Φ.symm_apply_apply x
  unfold transportForm
  simp only [ContinuousLinearMap.comp_apply, mfderiv_symm_apply_mfderiv]
  rw [hs]
  simp
  rfl

/-- The Green integrand of `(u, Du)` against `v`. -/
def gI (g : Metric (m + 1) M) (A : Form (m + 1) M) (q u : M → ℂ) (Du : Form (m + 1) M)
    (v : M → ℂ) (x : M) : ℂ :=
  (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((gram g x)⁻¹ i j : ℝ) : ℂ) *
    (Du x (basisAt x i) + Complex.I * A x (basisAt x i) * u x) *
    ((show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v x (basisAt x j)) -
      Complex.I * A x (basisAt x j) * v x)) + q x * u x * v x

theorem greenPair_eq_integral [MeasurableSpace M] (g : Metric (m + 1) M) (μ : Measure M)
    (A : Form (m + 1) M) (q u : M → ℂ) (Du : Form (m + 1) M) (v : M → ℂ) :
    greenPair g μ A q u Du v = ∫ x, gI g A q u Du v x ∂μ := rfl

/-- Contracting a form with `d c` is the form applied to the gradient. -/
theorem Bm_grad (g : Metric (m + 1) M) (c : M → ℝ) (x : M)
    (γ : TangentSpace (𝓡∂ (m + 1)) x →L[ℝ] ℂ) :
    Bm (gram g x)⁻¹ (fun i => γ (basisAt x i))
        (fun j => ((show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c x (basisAt x j) : ℝ) : ℂ)) =
      γ (grad g c x) := by
  rw [Bm_inv_eq_sum]
  unfold grad
  simp only [map_sum, map_smul, Complex.real_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    have hm := Complex.ofReal_mul ((gram g x)⁻¹ i j)
      ((mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c x) (basisAt x j))
    rw [hm]; ring

theorem alg_alpha (ci ki uu dk dc d av : ℂ) (hI : Complex.I * Complex.I = -1) :
    ci * ki * d + uu * (-(ci * ki * (ci * dc + ki * dk))) +
      Complex.I * (ci * ki * uu) * (av - Complex.I * ki * dk) =
    ci * ki * (d + Complex.I * uu * av - uu * ci * dc) := by
  linear_combination (-(ci * ki * ki * uu * dk)) * hI

theorem alg_beta (ci k ki ww dk dc dw av : ℂ) (hI : Complex.I * Complex.I = -1)
    (hk : k * ki = 1) :
    (ci * k) * dw + ww * (ci * dk - ci * ci * k * dc) -
      (Complex.I * ((ci * k) * ww)) * (av - Complex.I * ki * dk) =
    (ci * k) * (dw - Complex.I * ww * av - ww * ci * dc) := by
  linear_combination (-(ci * ww * dk)) * hk + (ci * ww * dk * k * ki) * hI

theorem alg_final (lam cc kk w u B DX AX q Lp dwX dcX : ℂ) (hlam : lam ≠ 0) (hcc : cc ≠ 0)
    (hk : kk ≠ 0) :
    (lam * cc ^ 2) * (lam⁻¹ * (cc⁻¹ * kk⁻¹ * (cc⁻¹ * kk) *
        (B - w / cc * (DX + Complex.I * u * AX) - u / cc * (dwX - Complex.I * w * AX) +
          u / cc * (w / cc) * dcX)) +
      (cc / (lam * cc ^ 2)) * (-Lp + q * cc) * (cc⁻¹ * kk⁻¹ * u) * (cc⁻¹ * kk * w)) =
    B + q * u * w - (cc⁻¹ * w * DX + u * ((cc⁻¹ * dwX - cc⁻¹ * cc⁻¹ * w * dcX) + cc⁻¹ * w * Lp)) := by
  field_simp
  ring_nf

/-- Derivative data at a point for the gauge change. -/
theorem gauge_derivs {c : M → ℝ} {κ : M → ℂ}
    (hc : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ c) (hκ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ κ)
    (hcpos : ∀ x, 0 < c x) (hκne : ∀ x, κ x ≠ 0) {w : M → ℂ}
    (hw : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ w) (x : M) (v : TangentSpace (𝓡∂ (m + 1)) x) :
    let cc : ℂ := ((c x : ℝ) : ℂ)
    let dc : ℂ := ((show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c x v : ℝ) : ℂ)
    let dk : ℂ := show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) κ x v
    let dw : ℂ := show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) w x v
    (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) (fun z => ((c z : ℝ) : ℂ)⁻¹ * (κ z)⁻¹) x v) =
        -(cc⁻¹ * (κ x)⁻¹ * (cc⁻¹ * dc + (κ x)⁻¹ * dk)) ∧
    (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) (fun z => ((c z : ℝ) : ℂ)⁻¹ * κ z) x v) =
        cc⁻¹ * dk - cc⁻¹ * cc⁻¹ * κ x * dc ∧
    (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) (fun z => ((c z : ℝ) : ℂ)⁻¹ * w z) x v) =
        cc⁻¹ * dw - cc⁻¹ * cc⁻¹ * w x * dc := by
  intro cc dc dk dw
  have hcC : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ (fun z => ((c z : ℝ) : ℂ)) :=
    contMDiff_ofReal_C hc
  have hcne : ∀ z, ((c z : ℝ) : ℂ) ≠ 0 := fun z => by exact_mod_cast (hcpos z).ne'
  have hci := contMDiff_inv_C hcC hcne
  have hki := contMDiff_inv_C hκ hκne
  have hdc : (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) (fun z => ((c z : ℝ) : ℂ)⁻¹) x v) =
      -(cc⁻¹ * cc⁻¹ * dc) := by
    rw [mfderiv_inv_C (hcC.mdifferentiableAt (by simp)) (hci.mdifferentiableAt (by simp)) (hcne x)]
    rw [mfderiv_ofReal_C (hc.mdifferentiableAt (by simp))]
  have hdk : (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) (fun z => (κ z)⁻¹) x v) =
      -((κ x)⁻¹ * (κ x)⁻¹ * dk) :=
    mfderiv_inv_C (hκ.mdifferentiableAt (by simp)) (hki.mdifferentiableAt (by simp)) (hκne x) v
  refine ⟨?_, ?_, ?_⟩
  · rw [mfderiv_mul_C (hci.mdifferentiableAt (by simp)) (hki.mdifferentiableAt (by simp)), hdc, hdk]
    ring
  · rw [mfderiv_mul_C (hci.mdifferentiableAt (by simp)) (hκ.mdifferentiableAt (by simp)), hdc]
    ring
  · rw [mfderiv_mul_C (hci.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp)), hdc]
    ring

theorem pointwise_gauge (hn : 3 ≤ m + 1)
    (g : Metric (m + 1) M) (g' : Metric (m + 1) N)
    (Φ : M ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ N) {c : M → ℝ} {κ : M → ℂ}
    (hc : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ c) (hκ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ κ)
    (hcpos : ∀ x, 0 < c x) (hκne : ∀ x, κ x ≠ 0)
    (conf : ∀ x (v w : TangentSpace (𝓡∂ (m + 1)) x),
      g'.inner (Φ x) (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v)
        (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x w) =
        c x ^ (4 / (((m + 1 : ℕ) : ℝ) - 2)) * g.inner x v w)
    {A : Form (m + 1) M} {A' : Form (m + 1) N}
    (gA : ∀ x (v : TangentSpace (𝓡∂ (m + 1)) x),
      A' (Φ x) (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v) =
        A x v - Complex.I * (κ x)⁻¹ * (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) κ x v))
    {q : M → ℂ} {q' : N → ℂ}
    (pq : ∀ x, q' (Φ x) = ((c x ^ (-(((m + 1 : ℕ) : ℝ) + 2) / (((m + 1 : ℕ) : ℝ) - 2)) : ℝ) : ℂ) *
        (-(laplace g c x : ℂ) + q x * c x))
    (u : M → ℂ) (Du : Form (m + 1) M) {w : M → ℂ} {w' : N → ℂ}
    (hw : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ w) (hw' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ w')
    (hww : ∀ z, w' (Φ z) = (((c z : ℝ) : ℂ)⁻¹ * κ z) * w z) (x : M) :
    ((c x ^ (2 * ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 2)) : ℝ) : ℂ) *
      gI g' A' q' (fun y => (((c (Φ.symm y) : ℝ) : ℂ)⁻¹ * (κ (Φ.symm y))⁻¹) * u (Φ.symm y))
        (transportForm Φ (fun z => ((c z : ℝ) : ℂ)⁻¹ * (κ z)⁻¹) u Du) w' (Φ x) =
    gI g A q u Du w x - ((((c x : ℝ) : ℂ)⁻¹ * w x) * Du x (grad g c x) +
      u x * ((show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) (fun z => ((c z : ℝ) : ℂ)⁻¹ * w z) x
          (grad g c x)) + (((c x : ℝ) : ℂ)⁻¹ * w x) * (laplace g c x : ℂ))) := by
  set ρ : M → ℂ := fun z => ((c z : ℝ) : ℂ)⁻¹ * (κ z)⁻¹ with hρ
  set vf : N → ℂ := fun y => ρ (Φ.symm y) * u (Φ.symm y) with hvf
  set s : ℝ := ((m + 1 : ℕ) : ℝ) - 2 with hs
  have hspos : 0 < s := by
    have : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    rw [hs]; linarith
  set lam : ℝ := c x ^ (4 / s) with hlamdef
  have hlam : 0 < lam := Real.rpow_pos_of_pos (hcpos x) _
  have hvx : vf (Φ x) = ρ x * u x := by simp [hvf]
  have hcc : ((c x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hcpos x).ne'
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hρx : ρ x = ((c x : ℝ) : ℂ)⁻¹ * (κ x)⁻¹ := rfl
  have hwx : w' (Φ x) = (((c x : ℝ) : ℂ)⁻¹ * κ x) * w x := hww x
  let α' : TangentSpace (𝓡∂ (m + 1)) (Φ x) →L[ℝ] ℂ :=
    transportForm Φ ρ u Du (Φ x) + (Complex.I * vf (Φ x)) • A' (Φ x)
  let β' : TangentSpace (𝓡∂ (m + 1)) (Φ x) →L[ℝ] ℂ :=
    (show TangentSpace (𝓡∂ (m + 1)) (Φ x) →L[ℝ] ℂ from
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) w' (Φ x)) - (Complex.I * w' (Φ x)) • A' (Φ x)
  have hα : ∀ v : TangentSpace (𝓡∂ (m + 1)) x, α' (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v) =
      ρ x * (Du x v + Complex.I * u x * A x v - u x * ((c x : ℝ) : ℂ)⁻¹ *
        ((show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c x v : ℝ) : ℂ)) := by
    intro v
    obtain ⟨h1, -, -⟩ := gauge_derivs hc hκ hcpos hκne hw x v
    have h2 := transportForm_apply Φ ρ u Du x v
    have h3 := gA x v
    have e : α' (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v) =
        transportForm Φ ρ u Du (Φ x) (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v) +
          (Complex.I * vf (Φ x)) * A' (Φ x) (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v) := rfl
    rw [e]
    rw [h2, hvx, h3]
    change ρ x * Du x v + u x * (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ρ x v) + _ = _
    rw [h1]
    simp only [hρx]
    exact alg_alpha _ _ _ _ _ _ _ hI
  have hβ : ∀ v : TangentSpace (𝓡∂ (m + 1)) x, β' (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v) =
      (((c x : ℝ) : ℂ)⁻¹ * κ x) * ((show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) w x v) -
        Complex.I * w x * A x v - w x * ((c x : ℝ) : ℂ)⁻¹ *
        ((show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c x v : ℝ) : ℂ)) := by
    intro v
    obtain ⟨-, h2, -⟩ := gauge_derivs hc hκ hcpos hκne hw x v
    have hcomp : (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) w' (Φ x)
        (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v)) =
        show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) (fun z => ((c z : ℝ) : ℂ)⁻¹ * κ z * w z) x v := by
      have hfun : (fun z => ((c z : ℝ) : ℂ)⁻¹ * κ z * w z) = w' ∘ Φ := by
        funext z; exact (hww z).symm
      rw [hfun]
      have := mfderiv_comp x (hw'.mdifferentiableAt (by simp) : MDifferentiableAt _ _ w' (Φ x))
        (Φ.mdifferentiable (by simp) x)
      rw [this]; rfl
    have hΛ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ (fun z => ((c z : ℝ) : ℂ)⁻¹ * κ z) :=
      contMDiff_mul_C (contMDiff_inv_C (contMDiff_ofReal_C hc)
        (fun z => by exact_mod_cast (hcpos z).ne')) hκ
    have e : β' (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v) =
        (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) w' (Φ x)
          (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v)) -
          (Complex.I * w' (Φ x)) * A' (Φ x) (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v) := rfl
    rw [e, hcomp, mfderiv_mul_C (hΛ.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp)),
      h2, hwx, gA x v]
    exact alg_beta _ _ _ _ _ _ _ _ hI (mul_inv_cancel₀ (hκne x))
  -- Step 1: the primed integrand as a contraction.
  have hg1 : gI g' A' q' vf (transportForm Φ ρ u Du) w' (Φ x) =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((gram g' (Φ x))⁻¹ i j : ℝ) : ℂ) *
        α' (basisAt (Φ x) i) * β' (basisAt (Φ x) j)) + q' (Φ x) * vf (Φ x) * w' (Φ x) := by
    unfold gI
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ha : α' (basisAt (Φ x) i) = transportForm Φ ρ u Du (Φ x) (basisAt (Φ x) i) +
        (Complex.I * vf (Φ x)) * A' (Φ x) (basisAt (Φ x) i) := rfl
    have hb : β' (basisAt (Φ x) j) = (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) w' (Φ x)
        (basisAt (Φ x) j)) - (Complex.I * w' (Φ x)) * A' (Φ x) (basisAt (Φ x) j) := rfl
    rw [ha, hb]; ring
  have hg2 := contraction_conformal g g' x (Φ x)
    (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x) lam hlam (fun v w => by rw [conf x v w]) α' β'
  set G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := gram g x with hG
  have hGs : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hG, gram_symm]
  let av : Fin (m + 1) → ℂ := fun i => Du x (basisAt x i)
  let Av : Fin (m + 1) → ℂ := fun i => A x (basisAt x i)
  let dv : Fin (m + 1) → ℂ := fun i =>
    ((show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c x (basisAt x i) : ℝ) : ℂ)
  let bv : Fin (m + 1) → ℂ := fun j =>
    show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) w x (basisAt x j)
  have hS : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((G)⁻¹ i j : ℝ) : ℂ) *
        (α'.comp (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x)) (basisAt x i) *
        (β'.comp (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x)) (basisAt x j)) =
      (ρ x * ((((c x : ℝ) : ℂ)⁻¹ * κ x))) *
        Bm G⁻¹ (fun i => av i + (Complex.I * u x) * Av i - (u x / ((c x : ℝ) : ℂ)) * dv i)
          (fun j => bv j - (Complex.I * w x) * Av j - (w x / ((c x : ℝ) : ℂ)) * dv j) := by
    rw [Bm_inv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := hα (basisAt x i)
    have hb := hβ (basisAt x j)
    have ha' : (α'.comp (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x)) (basisAt x i) =
        α' (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x (basisAt x i)) := rfl
    have hb' : (β'.comp (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x)) (basisAt x j) =
        β' (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x (basisAt x j)) := rfl
    rw [ha', hb', ha, hb]
    simp only [av, Av, dv, bv]
    ring
  have hcore := alg_core G⁻¹ hGs av Av dv bv (u x) (w x) ((c x : ℝ) : ℂ)
  have e1 : (fun i => av i + (Complex.I * u x) * Av i - (u x / ((c x : ℝ) : ℂ)) * dv i) =
      av + (Complex.I * u x) • Av - (u x / ((c x : ℝ) : ℂ)) • dv := by
    funext i; simp
  have e2 : (fun j => bv j - (Complex.I * w x) * Av j - (w x / ((c x : ℝ) : ℂ)) * dv j) =
      bv - (Complex.I * w x) • Av - (w x / ((c x : ℝ) : ℂ)) • dv := by
    funext i; simp
  rw [e1, e2] at hS
  -- Step 3: evaluate the contractions against the gradient.
  have hT1 : Bm G⁻¹ (av + (Complex.I * u x) • Av) dv =
      Du x (grad g c x) + Complex.I * u x * A x (grad g c x) := by
    have := Bm_grad g c x (Du x + (Complex.I * u x) • A x)
    rw [← hG] at this
    have e : (fun i => (Du x + (Complex.I * u x) • A x) (basisAt x i)) =
        av + (Complex.I * u x) • Av := by funext i; simp [av, Av]
    rw [e] at this
    rw [this]; simp
  have hT2 : Bm G⁻¹ (bv - (Complex.I * w x) • Av) dv =
      (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) w x (grad g c x)) -
        Complex.I * w x * A x (grad g c x) := by
    let dwc : TangentSpace (𝓡∂ (m + 1)) x →L[ℝ] ℂ := mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) w x
    have := Bm_grad g c x (dwc - (Complex.I * w x) • A x)
    rw [← hG] at this
    have e : (fun i => (dwc - (Complex.I * w x) • A x)
        (basisAt x i)) = bv - (Complex.I * w x) • Av := by funext i; rfl
    rw [e] at this
    rw [this]; rfl
  have hT3 : Bm G⁻¹ dv dv =
      ((show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c x (grad g c x) : ℝ) : ℂ) := by
    have := Bm_grad g c x (Complex.ofRealCLM.comp (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c x))
    rw [← hG] at this
    exact this
  have hS0 : gI g A q u Du w x = Bm G⁻¹ (av + (Complex.I * u x) • Av) (bv - (Complex.I * w x) • Av)
      + q x * u x * w x := by
    unfold gI
    congr 1
    rw [Bm_inv_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ha : (av + (Complex.I * u x) • Av) i = av i + Complex.I * u x * Av i := rfl
    have hb : (bv - (Complex.I * w x) • Av) j = bv j - Complex.I * w x * Av j := rfl
    rw [ha, hb]
    simp only [av, Av, bv, hG]
    ring
  -- Step 4: powers of `c`.
  have hN : ((m + 1 : ℕ) : ℝ) = s + 2 := by rw [hs]; ring
  have hsne : s ≠ 0 := hspos.ne'
  have hcx := hcpos x
  have P1 : c x ^ (2 * ((m + 1 : ℕ) : ℝ) / s) = lam * c x ^ 2 := by
    have : 2 * ((m + 1 : ℕ) : ℝ) / s = 4 / s + (2 : ℕ) := by
      rw [hN]; field_simp; ring
    rw [this, Real.rpow_add hcx, Real.rpow_natCast]
  have P2 : c x ^ (2 * ((m + 1 : ℕ) : ℝ) / s) * c x ^ (-(((m + 1 : ℕ) : ℝ) + 2) / s) = c x := by
    rw [← Real.rpow_add hcx]
    have : 2 * ((m + 1 : ℕ) : ℝ) / s + -(((m + 1 : ℕ) : ℝ) + 2) / s = 1 := by
      rw [hN]; field_simp; ring
    rw [this, Real.rpow_one]
  have hlamC : ((lam : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have hV : ((c x ^ (2 * ((m + 1 : ℕ) : ℝ) / s) : ℝ) : ℂ) = ((lam : ℝ) : ℂ) * ((c x : ℝ) : ℂ) ^ 2 := by
    rw [P1]; push_cast; ring
  have hVQ : ((c x ^ (2 * ((m + 1 : ℕ) : ℝ) / s) : ℝ) : ℂ) *
      ((c x ^ (-(((m + 1 : ℕ) : ℝ) + 2) / s) : ℝ) : ℂ) = ((c x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, P2]
  have hdφ := (gauge_derivs hc hκ hcpos hκne hw x (grad g c x)).2.2
  have hq := pq x
  change ((c x ^ (2 * ((m + 1 : ℕ) : ℝ) / s) : ℝ) : ℂ) *
      gI g' A' q' vf (transportForm Φ ρ u Du) w' (Φ x) = _
  rw [hg1, hg2, hS, hcore, hT1, hT2, hT3, hS0, hq, hvx, hwx, hρx]
  dsimp only at hdφ
  rw [hdφ]
  dsimp only
  have hccne : ((c x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcx.ne'
  have hκx := hκne x
  rw [hV] at hVQ ⊢
  have hQ3 : ((c x ^ (-(((m + 1 : ℕ) : ℝ) + 2) / s) : ℝ) : ℂ) =
      ((c x : ℝ) : ℂ) / (((lam : ℝ) : ℂ) * ((c x : ℝ) : ℂ) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hlamC (pow_ne_zero 2 hccne))]
    linear_combination hVQ
  rw [hQ3]
  exact alg_final _ _ _ _ _ _ _ _ _ _ _ _ hlamC hccne hκx

end Point
end LocalCalderon
