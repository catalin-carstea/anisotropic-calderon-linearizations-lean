module

public import Proof.LocalCalderon.InhomGarding
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal ComplexConjugate

variable {n : ℕ} {B : Set (E n)} (hB : volume B ≠ ⊤)

theorem integral_coord_sq (u : euclidH10 B hB) (i : Option (Fin n)) :
    (∫ x in B, ‖u.val x i‖ ^ 2) = ‖euclidCoord hB i u‖ ^ 2 := by
  rw [L2_norm_sq]
  exact integral_congr_ae ((ae_euclidCoord hB i u).symm.mono fun x hx =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

theorem integrable_coord_sq (u : euclidH10 B hB) (i : Option (Fin n)) :
    Integrable (fun x => ‖u.val x i‖ ^ 2) (volume.restrict B) :=
  (integrable_norm_sq (euclidCoord hB i u)).congr ((ae_euclidCoord hB i u).mono fun x hx =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

theorem jet_norm_sq (u : euclidH10 B hB) :
    ‖u‖ ^ 2 = ‖euclidCoord hB none u‖ ^ 2 + ∑ i, ‖euclidCoord hB (some i) u‖ ^ 2 := by
  change ‖u.val‖ ^ 2 = _
  rw [L2_norm_sq]
  simp_rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  rw [integral_add (integrable_coord_sq hB u none)
    (integrable_finsetSum Finset.univ fun i _ => integrable_coord_sq hB u (some i)),
    integral_finsetSum Finset.univ (fun i _ => integrable_coord_sq hB u (some i))]
  simp_rw [integral_coord_sq]

theorem garding_formOperator (a : E n → Matrix (Fin n) (Fin n) ℝ) (b : E n → Fin n → ℂ)
    (c : E n → ℂ)
    (ha : ∀ i k, MemLp (fun x => (a x i k : ℂ)) ⊤ (volume.restrict B))
    (hb : ∀ i, MemLp (fun x => b x i) ⊤ (volume.restrict B))
    (hc : MemLp c ⊤ (volume.restrict B)) {lam M Q : ℝ} (hlam : 0 < lam)
    (hae : ∀ᵐ x ∂volume.restrict B, ∀ ξ : Fin n → ℝ,
      lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ k, ξ i * a x i k * ξ k)
    (hbe : ∀ᵐ x ∂volume.restrict B, ∀ i, ‖b x i‖ ≤ M)
    (hce : ∀ᵐ x ∂volume.restrict B, ‖c x‖ ≤ Q)
    (u : euclidH10 B hB) :
    lam / 2 * (∑ i, ‖euclidCoord hB (some i) u‖ ^ 2) ≤
      (⟪u, formOperator hB a b c ha hb hc u⟫_ℂ).re +
        ((n : ℝ) * (M ^ 2 / (2 * lam)) + Q) * ‖euclidCoord hB none u‖ ^ 2 := by
  let C := (n : ℝ) * (M ^ 2 / (2 * lam)) + Q
  let D : E n → ℝ := fun x => ∑ i, ‖u.val x (some i)‖ ^ 2
  let F : E n → ℂ := fun x =>
    (∑ i, ∑ k, conj (u.val x (some i)) * ((a x i k : ℂ) * u.val x (some k))) +
    (∑ i, conj (u.val x (some i)) * (b x i * u.val x none)) +
    conj (u.val x none) * (c x * u.val x none)
  have hD : Integrable D (volume.restrict B) :=
    integrable_finsetSum Finset.univ fun i _ => integrable_coord_sq hB u (some i)
  have hF : Integrable F (volume.restrict B) :=
    ((integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun k _ =>
      integrable_formTerm hB (some i) (some k) (ha i k) u u).add
      (integrable_finsetSum Finset.univ fun i _ =>
        integrable_formTerm hB (some i) none (hb i) u u)).add
      (integrable_formTerm hB none none hc u u)
  have hL : Integrable (fun x => lam / 2 * D x) (volume.restrict B) := hD.const_mul _
  have hR : Integrable (fun x => (F x).re + C * ‖u.val x none‖ ^ 2) (volume.restrict B) :=
    hF.re.add ((integrable_coord_sq hB u none).const_mul C)
  have hI := integral_mono_ae hL hR (by
    filter_upwards [hae, hbe, hce] with x hax hbx hcx
    exact pointwise_garding hlam hbx hcx hax (u.val x))
  change (∫ x in B, lam / 2 * D x) ≤ (∫ x in B, (RCLike.re : ℂ → ℝ) (F x) +
    C * ‖u.val x none‖ ^ 2) at hI
  rw [integral_const_mul, integral_add hF.re ((integrable_coord_sq hB u none).const_mul C),
    integral_re hF, integral_const_mul, integral_coord_sq] at hI
  have hID : (∫ x in B, D x) = ∑ i, ‖euclidCoord hB (some i) u‖ ^ 2 := by
    unfold D
    rw [integral_finsetSum Finset.univ (fun i _ => integrable_coord_sq hB u (some i))]
    simp_rw [integral_coord_sq]
  have hFform : ⟪u, formOperator hB a b c ha hb hc u⟫_ℂ = ∫ x in B, F x :=
    inner_formOperator hB a b c ha hb hc u u
  rw [hID, ← hFform] at hI
  exact hI

end LocalCalderon.Thm21.Inhom
