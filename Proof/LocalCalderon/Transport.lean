module

public import Proof.LocalCalderon.TransportDefs
public import Proof.LocalCalderon.TransportBridge
public import Proof.LocalCalderon.TransportChart
import Mathlib

/-! **Transport of `H2Trace` data** by a diffeomorphism and a smooth multiplier. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology

theorem clm_identity_aux {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (r u h : ℂ) (Du dh dρ : V →L[ℝ] ℂ)
    (B : W →L[ℝ] V) (v : W) :
    ((r • (Du - dh) + (u - h) • dρ).comp B) v =
      ((r • Du + u • dρ).comp B - (r • dh.comp B + h • dρ.comp B)) v := by
  simp
  ring

section Main

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (m + 1)) N]
  [IsManifold (𝓡∂ (m + 1)) ∞ N]
local notation "J" => 𝓡∂ (m + 1)
local notation "C" => 𝓘(ℝ, ℂ)

theorem h2traceTransport_aux (Φ : M ≃ₘ⟮J, J⟯ N) : H2TraceTransport Φ := by
  intro ρ hρ u Du h hh hu
  have hZ := hu.ztm hh
  have hM := ztm_mul hρ hZ
  have hT := ztm_transport Φ hM
  have hρ' : ContMDiff J C ∞ (fun y => ρ (Φ.symm y)) := hρ.comp Φ.symm.contMDiff
  have hh' : ContMDiff J C ∞ (fun y => h (Φ.symm y)) := hh.comp Φ.symm.contMDiff
  have hhh : ContMDiff J C ∞ (fun y => ρ (Φ.symm y) * h (Φ.symm y)) := (contDiff_mul (𝕜 := ℝ) (n := ∞) (𝔸 := ℂ)).contMDiff.comp (hρ'.prodMk_space hh')
  refine H2Trace.of_ztm hhh (ztm_congr (fun y => ?_) (fun y => ?_) hT)
  · show ρ (Φ.symm y) * (u (Φ.symm y) - h (Φ.symm y)) =
      ρ (Φ.symm y) * u (Φ.symm y) - ρ (Φ.symm y) * h (Φ.symm y)
    ring
  · have hB : MDifferentiableAt J J Φ.symm y := Φ.symm.contMDiff.mdifferentiableAt (by simp)
    have hρd : MDifferentiableAt J C ρ (Φ.symm y) := hρ.mdifferentiableAt (by simp)
    have hhd : MDifferentiableAt J C h (Φ.symm y) := hh.mdifferentiableAt (by simp)
    have c1 : (show TangentSpace J y →L[ℝ] ℂ from mfderiv J C (fun y => ρ (Φ.symm y)) y) =
        (show TangentSpace J (Φ.symm y) →L[ℝ] ℂ from mfderiv J C ρ (Φ.symm y)).comp
          (mfderiv J J Φ.symm y) := mfderiv_comp y hρd hB
    have c2 : (show TangentSpace J y →L[ℝ] ℂ from mfderiv J C (fun y => h (Φ.symm y)) y) =
        (show TangentSpace J (Φ.symm y) →L[ℝ] ℂ from mfderiv J C h (Φ.symm y)).comp
          (mfderiv J J Φ.symm y) := mfderiv_comp y hhd hB
    have pr := mfderiv_mul' (hρ'.mdifferentiableAt (x := y) (by simp))
      (hh'.mdifferentiableAt (x := y) (by simp))
    have key : (show TangentSpace J y →L[ℝ] ℂ from
        mfderiv J C (fun y => ρ (Φ.symm y) * h (Φ.symm y)) y) =
        ρ (Φ.symm y) • (show TangentSpace J (Φ.symm y) →L[ℝ] ℂ from mfderiv J C h (Φ.symm y)).comp
          (mfderiv J J Φ.symm y) +
        h (Φ.symm y) • (show TangentSpace J (Φ.symm y) →L[ℝ] ℂ from mfderiv J C ρ (Φ.symm y)).comp
          (mfderiv J J Φ.symm y) := by
      rw [pr, c2, c1]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [key]
    simp only [transportForm]
    simp only [ContinuousLinearMap.comp_apply]
    change ρ (Φ.symm y) * (Du (Φ.symm y) (mfderiv J J Φ.symm y v) -
        (show ℂ from mfderiv J C h (Φ.symm y) (mfderiv J J Φ.symm y v))) +
      (u (Φ.symm y) - h (Φ.symm y)) * (show ℂ from mfderiv J C ρ (Φ.symm y) (mfderiv J J Φ.symm y v)) =
      (ρ (Φ.symm y) * Du (Φ.symm y) (mfderiv J J Φ.symm y v) +
        u (Φ.symm y) * (show ℂ from mfderiv J C ρ (Φ.symm y) (mfderiv J J Φ.symm y v))) -
      (ρ (Φ.symm y) * (show ℂ from mfderiv J C h (Φ.symm y) (mfderiv J J Φ.symm y v)) +
        h (Φ.symm y) * (show ℂ from mfderiv J C ρ (Φ.symm y) (mfderiv J J Φ.symm y v)))
    ring

/-- Smooth multipliers preserve `H2Trace` data. -/
theorem h2trace_mul {ρ : M → ℂ} (hρ : ContMDiff J C ∞ ρ) {u : M → ℂ} {Du : Form (m + 1) M}
    {h : M → ℂ} (hh : ContMDiff J C ∞ h) (hu : H2Trace u Du h) :
    H2Trace (fun x => ρ x * u x)
      (fun x => ρ x • Du x + u x • (show TangentSpace J x →L[ℝ] ℂ from mfderiv J C ρ x))
      (fun x => ρ x * h x) := by
  have hhh : ContMDiff J C ∞ (fun x => ρ x * h x) :=
    (contDiff_mul (𝕜 := ℝ) (n := ∞) (𝔸 := ℂ)).contMDiff.comp (hρ.prodMk_space hh)
  have hM := ztm_mul hρ (hu.ztm hh)
  refine H2Trace.of_ztm hhh (ztm_congr (fun y => ?_) (fun y => ?_) hM)
  · show ρ y * (u y - h y) = ρ y * u y - ρ y * h y
    ring
  · have hρd : MDifferentiableAt J C ρ y := hρ.mdifferentiableAt (by simp)
    have hhd : MDifferentiableAt J C h y := hh.mdifferentiableAt (by simp)
    have pr := mfderiv_mul' hρd hhd
    refine ContinuousLinearMap.ext fun v => ?_
    rw [pr]
    change ρ y * (Du y v - (show ℂ from mfderiv J C h y v)) + (u y - h y) * (show ℂ from mfderiv J C ρ y v) =
      (ρ y * Du y v + u y * (show ℂ from mfderiv J C ρ y v)) -
        (ρ y * (show ℂ from mfderiv J C h y v) + h y * (show ℂ from mfderiv J C ρ y v))
    ring

/-- **Pure change of chart** (`ρ = 1`): `H2Trace` data are carried by a diffeomorphism. -/
theorem h2trace_comp_symm (Φ : M ≃ₘ⟮J, J⟯ N) {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ}
    (hh : ContMDiff J C ∞ h) (hu : H2Trace u Du h) :
    H2Trace (fun y => u (Φ.symm y))
      (fun y => (Du (Φ.symm y)).comp (mfderiv J J Φ.symm y)) (fun y => h (Φ.symm y)) := by
  have key := h2traceTransport_aux Φ (fun _ => (1 : ℂ)) contMDiff_const u Du h hh hu
  have e1 : (fun y => (1 : ℂ) * u (Φ.symm y)) = fun y => u (Φ.symm y) :=
    funext fun _ => one_mul _
  have e3 : (fun y => (1 : ℂ) * h (Φ.symm y)) = fun y => h (Φ.symm y) :=
    funext fun _ => one_mul _
  have e2 : transportForm Φ (fun _ => (1 : ℂ)) u Du =
      fun y => (Du (Φ.symm y)).comp (mfderiv J J Φ.symm y) := by
    funext y
    have : (show TangentSpace J (Φ.symm y) →L[ℝ] ℂ from mfderiv J C (fun _ : M => (1 : ℂ)) (Φ.symm y)) = 0 :=
      mfderiv_const
    simp only [transportForm, this]
    refine ContinuousLinearMap.ext fun v => ?_
    change (1 : ℂ) * Du (Φ.symm y) (mfderiv J J Φ.symm y v) + u (Φ.symm y) * 0 = _
    simp
  rw [e1, e2, e3] at key
  exact key

end Main

section Final

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

/-- **Transport of `H2Trace` data** by a diffeomorphism and a smooth multiplier. -/
theorem h2traceTransport (Φ : M ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ N) : H2TraceTransport Φ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact h2traceTransport_aux Φ

end Final

end LocalCalderon
