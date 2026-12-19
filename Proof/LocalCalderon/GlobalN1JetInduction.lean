module

public import Proof.LocalCalderon.GlobalN1WeightedJetCaller
public import Proof.LocalCalderon.GlobalN1Model
import Mathlib

/-! # Recovery of every normal derivative from the collar coefficient identities -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Matrix
open scoped ContDiff Matrix.Norms.Operator

variable {m : ℕ}

namespace Collar

/-- At order `k` the metric, magnetic and electric derivatives enter at orders
`k`, `k - 1`, and `k - 2`, respectively. -/
def JetsBelow (C D : Collar m) (k : ℕ) (x : Fin m → ℝ) : Prop :=
  (∀ j < k, iteratedDeriv j (C.h x) 0 = iteratedDeriv j (D.h x) 0) ∧
  (∀ j < k - 1, iteratedDeriv j (C.a x) 0 = iteratedDeriv j (D.a x) 0) ∧
  (∀ j < k - 2, iteratedDeriv j (C.q x) 0 = iteratedDeriv j (D.q x) 0)

/-- The first possible coefficient of the scaled bilinear-form difference,
with the common boundary density and a common Laplace moment divided out. -/
def leadingMoment (C D : Collar m) (k : ℕ) (x ξ : Fin m → ℝ) : ℂ :=
  let ρ := Real.sqrt (ξ ⬝ᵥ ((C.h x 0)⁻¹ *ᵥ ξ))
  let J := WeightedJet.normalDensity (C.h x 0)
  let ΔN := iteratedDeriv k (WeightedJet.normalDensity ∘ C.h x) 0 -
    iteratedDeriv k (WeightedJet.normalDensity ∘ D.h x) 0
  let ΔG := iteratedDeriv k (WeightedJet.tangentialDensity ∘ C.h x) 0 -
    iteratedDeriv k (WeightedJet.tangentialDensity ∘ D.h x) 0
  let ΔA := iteratedDeriv (k - 1)
      (fun t => 2 * ∑ i, C.a x t i * ((WeightedJet.tangentialDensity (C.h x t) *ᵥ ξ) i : ℝ)) 0 -
    iteratedDeriv (k - 1)
      (fun t => 2 * ∑ i, D.a x t i * ((WeightedJet.tangentialDensity (D.h x t) *ᵥ ξ) i : ℝ)) 0
  let Δq := if 2 ≤ k then
    iteratedDeriv (k - 2) (fun t => (WeightedJet.normalDensity (C.h x t) : ℂ) * C.q x t) 0 -
      iteratedDeriv (k - 2) (fun t => (WeightedJet.normalDensity (D.h x t) : ℂ) * D.q x t) 0
    else 0
  ((ρ ^ 2 * ΔN + ξ ⬝ᵥ (ΔG *ᵥ ξ) : ℝ) : ℂ) / (4 * (ρ : ℂ) ^ 2 * (J : ℂ)) +
    ΔA / (2 * (ρ : ℂ) * (J : ℂ)) + Δq / (J : ℂ)

theorem contDiff_h (C : Collar m) :
    ContDiff ℝ ∞ (fun p : (Fin m → ℝ) × ℝ => C.h p.1 p.2) := by
  let L : (Fin m → Fin m → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ := {
    toFun := Matrix.of
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => C.h_smooth i j)

theorem contDiff_h_slice (C : Collar m) (x : Fin m → ℝ) : ContDiff ℝ ∞ (C.h x) :=
  C.contDiff_h.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_a_slice (C : Collar m) (x : Fin m → ℝ) : ContDiff ℝ ∞ (C.a x) :=
  (contDiff_pi.mpr C.a_smooth).comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_q_slice (C : Collar m) (x : Fin m → ℝ) : ContDiff ℝ ∞ (C.q x) :=
  C.q_smooth.comp (contDiff_const.prodMk contDiff_id)

private theorem iteratedDeriv_isSymm {u : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hu : ContDiff ℝ ∞ u) (hs : ∀ t, (u t).IsSymm) (k : ℕ) :
    (iteratedDeriv k u 0).IsSymm := by
  let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    (Matrix.transposeLinearEquiv (R := ℝ) (m := Fin m) (n := Fin m) (α := ℝ)).toLinearMap.toContinuousLinearMap
  have he : L ∘ u = u := funext hs
  change L (iteratedDeriv k u 0) = iteratedDeriv k u 0
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  have hu' : ContDiffAt ℝ (k : ℕ∞ω) u 0 := hu.contDiffAt.of_le (by simp)
  have h := L.iteratedFDeriv_comp_left hu' (n := k) le_rfl
  calc
    _ = iteratedFDeriv ℝ k (L ∘ u) 0 (fun _ => 1) :=
      (congrArg (fun D => D (fun _ => (1 : ℝ))) h).symm
    _ = _ := congrArg (fun f => iteratedFDeriv ℝ k f 0 (fun _ => 1)) he

theorem jetsBelow_succ_of_leadingMoment (hm : 2 ≤ m) {C D : Collar m}
    {k : ℕ} (hk : 0 < k) {x : Fin m → ℝ} (h : C.JetsBelow D k x)
    (hC : ∀ t, (C.h x t).IsSymm) (hD : ∀ t, (D.h x t).IsSymm)
    (hCr : ∀ j, (iteratedDeriv j (C.q x) 0).re = 0)
    (hDr : ∀ j, (iteratedDeriv j (D.q x) 0).re = 0)
    (hzero : ∀ ξ ≠ 0, C.leadingMoment D k x ξ = 0) : C.JetsBelow D (k + 1) x := by
  let qC : ℝ → ℂ := if 2 ≤ k then C.q x else 0
  let qD : ℝ → ℂ := if 2 ≤ k then D.q x else 0
  let H := iteratedDeriv k (C.h x) 0 - iteratedDeriv k (D.h x) 0
  let A := iteratedDeriv (k - 1) (C.a x) 0 - iteratedDeriv (k - 1) (D.a x) 0
  let Q := iteratedDeriv (k - 2) qC 0 - iteratedDeriv (k - 2) qD 0
  have hp := C.h_pos x 0 le_rfl
  have Hsym : H.IsSymm := by
    change (iteratedDeriv k (C.h x) 0 - iteratedDeriv k (D.h x) 0).transpose = _
    rw [Matrix.transpose_sub, iteratedDeriv_isSymm (C.contDiff_h_slice x) hC k,
      iteratedDeriv_isSymm (D.contDiff_h_slice x) hD k]
  have hQr : Q.re = 0 := by
    by_cases he : 2 ≤ k <;> simp [Q, qC, qD, he, Complex.sub_re, hCr, hDr]
  have hqc : ContDiff ℝ ∞ qC := by
    by_cases he : 2 ≤ k <;> simp only [qC, he, ite_true, ite_false]
    · exact C.contDiff_q_slice x
    · exact contDiff_const
  have hqd : ContDiff ℝ ∞ qD := by
    by_cases he : 2 ≤ k <;> simp only [qD, he, ite_true, ite_false]
    · exact D.contDiff_q_slice x
    · exact contDiff_const
  have hqe : ∀ j < k - 2, iteratedDeriv j qC 0 = iteratedDeriv j qD 0 := by
    intro j hj
    simpa only [qC, qD, ite_eq_left (show 2 ≤ k by omega)] using h.2.2 j hj
  obtain ⟨hH, hA, hQ⟩ := jet_step_algebra hm hp Hsym A Q hQr (by
    intro ξ hξ
    have hpos := hp.inv.dotProduct_mulVec_pos hξ
    have hlead := WeightedJet.leading_boundary_coefficient_of_slices hk
      ((C.contDiff_h_slice x).contDiffAt.of_le (by simp))
      ((D.contDiff_h_slice x).contDiffAt.of_le (by simp)) hp.det_pos h.1
      ((C.contDiff_a_slice x).contDiffAt.of_le (by simp))
      ((D.contDiff_a_slice x).contDiffAt.of_le (by simp))
      (hqc.contDiffAt.of_le (by simp)) (hqd.contDiffAt.of_le (by simp)) h.2.1 hqe ξ hpos
    rw [← hlead]
    by_cases he : 2 ≤ k <;> simpa [leadingMoment, qC, qD, he] using hzero ξ hξ)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact h.1 j hj'
    · exact sub_eq_zero.mp hH
  · intro j hj
    by_cases hj' : j < k - 1
    · exact h.2.1 j hj'
    · have hje : j = k - 1 := by omega
      simpa only [hje] using sub_eq_zero.mp hA
  · intro j hj
    by_cases hj' : j < k - 2
    · exact h.2.2 j hj'
    · have hje : j = k - 2 := by omega
      simpa only [hje, qC, qD, ite_eq_left (show 2 ≤ k by omega)] using sub_eq_zero.mp hQ

/-- Recover every normal jet on the open face on which the coefficient
identities are tested. The identities may depend on equality everywhere on that face. -/
theorem all_normal_jets (hm : 2 ≤ m) {C D : Collar m} {U : Set (Fin m → ℝ)}
    (h0 : ∀ x ∈ U, C.h x 0 = D.h x 0)
    (hC : ∀ x ∈ U, ∀ t, (C.h x t).IsSymm) (hD : ∀ x ∈ U, ∀ t, (D.h x t).IsSymm)
    (hCr : ∀ x ∈ U, ∀ j, (iteratedDeriv j (C.q x) 0).re = 0)
    (hDr : ∀ x ∈ U, ∀ j, (iteratedDeriv j (D.q x) 0).re = 0)
    (hzero : ∀ k, 0 < k → (∀ x ∈ U, C.JetsBelow D k x) →
      ∀ x ∈ U, ∀ ξ ≠ 0, C.leadingMoment D k x ξ = 0) :
    ∀ k x, x ∈ U → iteratedDeriv k (C.h x) 0 = iteratedDeriv k (D.h x) 0 ∧
      iteratedDeriv k (C.a x) 0 = iteratedDeriv k (D.a x) 0 ∧
      iteratedDeriv k (C.q x) 0 = iteratedDeriv k (D.q x) 0 := by
  have step (k : ℕ) : ∀ x ∈ U, C.JetsBelow D (k + 1) x := by
    induction k with
    | zero =>
      intro x hx
      refine ⟨?_, by omega, by omega⟩
      intro j hj
      obtain rfl : j = 0 := by omega
      simpa using h0 x hx
    | succ k ih =>
      intro x hx
      exact jetsBelow_succ_of_leadingMoment hm (by omega) (ih x hx) (hC x hx) (hD x hx)
        (hCr x hx) (hDr x hx) (hzero (k + 1) (by omega) ih x hx)
  intro k x hx
  exact ⟨(step (k + 2) x hx).1 k (by omega), (step (k + 2) x hx).2.1 k (by omega),
    (step (k + 2) x hx).2.2 k (by omega)⟩

end Collar
end LocalCalderon.GlobalN1
