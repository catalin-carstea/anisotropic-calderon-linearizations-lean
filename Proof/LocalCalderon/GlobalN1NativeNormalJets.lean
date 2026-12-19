module

public import Proof.LocalCalderon.GlobalN1SignedCollar
public import Proof.LocalCalderon.GlobalN1BFlat
import Mathlib

/-! # Normal derivatives of signed extensions and native boundary jets -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Filter
open LocalCalderon.Global LocalCalderon.Global.Cap
open scoped ContDiff Manifold Topology

variable {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "X" => ((Fin m → ℝ) × ℝ)

theorem plainCollar_normal (t : ℝ) : plainCollar m ((0 : Fin m → ℝ), t) = t • e0 (m + 1) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [e0]
  · simp [e0, Fin.succ_ne_zero]

theorem iteratedFDeriv_native_normal_line {f : F → V} (hf : ContDiff ℝ ∞ f)
    (x : Fin m → ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k f (plainCollar m (x, 0)) (fun _ => e0 (m + 1)) =
      iteratedDeriv k (fun t => f (plainCollar m (x, t))) 0 := by
  let y := plainCollar m (x, 0)
  let ℓ : ℝ →L[ℝ] F := (plainCollar m).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Fin m → ℝ) ℝ)
  let g : F → V := fun z => f (y + z)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun t => f (plainCollar m (x, t))) = g ∘ ℓ := by
    funext t
    change f (plainCollar m (x, t)) = f (plainCollar m (x, 0) + plainCollar m (0, t))
    rw [← map_add]
    simp
  have hℓ : ℓ (1 : ℝ) = e0 (m + 1) := by
    change plainCollar m (0, 1) = _
    rw [plainCollar_normal, one_smul]
  have hh := ℓ.iteratedFDerivWithin_comp_right
    (show ContDiffOn ℝ ∞ g (univ : Set F) from hg.contDiffOn)
    uniqueDiffOn_univ (by simpa only [preimage_univ] using uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ))
    (x := (0 : ℝ)) (mem_univ _) (i := k) (by simp)
  simp only [preimage_univ, iteratedFDerivWithin_univ, ℓ.map_zero] at hh
  have hshift : iteratedFDeriv ℝ k g 0 = iteratedFDeriv ℝ k f y := by
    exact (iteratedFDeriv_comp_add_left k y 0).trans (congrArg (iteratedFDeriv ℝ k f) (add_zero y))
  rw [hshift] at hh
  have hv := congrArg (fun D : ℝ [×k]→L[ℝ] V => D (fun _ => (1 : ℝ))) hh
  simpa only [he, iteratedDeriv_eq_iteratedFDeriv, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    Function.comp_apply, hℓ] using hv.symm

/-- Derivative of a native read obtained by differentiating a smooth extension
along the line through the face point. -/
theorem native_normal_jet_of_signed {f : F → V} {w : X → V} (hw : ContDiff ℝ ∞ w)
    {U : Set F} (hU : IsOpen U) (he : EqOn f (w ∘ (plainCollar m).symm) (U ∩ range J))
    {y : F} (hy : y ∈ U) (hy₀ : y 0 = 0) (k : ℕ) :
    iteratedFDerivWithin ℝ k f (range J) y (fun _ => e0 (m + 1)) =
      iteratedDeriv k (fun t => w (((plainCollar m).symm y).1, t)) 0 := by
  let φ := plainCollar m
  let g := w ∘ φ.symm
  let x := (φ.symm y).1
  have hyJ : y ∈ range J := mem_range_iff.2 hy₀.ge
  have hg : ContDiff ℝ ∞ g := hw.comp φ.symm.contDiff
  have he' : f =ᶠ[𝓝[range J] y] g := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hy), self_mem_nhdsWithin]
      with z hzU hzJ
    exact he ⟨hzU, hzJ⟩
  have hyy : φ (x, 0) = y := by
    have h : (φ.symm y).2 = 0 := by
      rw [← plainCollar_height, show plainCollar m (φ.symm y) = y from φ.apply_symm_apply y, hy₀]
    rw [show (x, (0 : ℝ)) = φ.symm y from Prod.ext rfl h.symm, φ.apply_symm_apply]
  rw [he'.iteratedFDerivWithin_eq (he ⟨hy, hyJ⟩) k,
    iteratedFDerivWithin_eq_iteratedFDeriv (J).uniqueDiffOn (hg.contDiffAt.of_le (by simp)) hyJ]
  calc
    _ = iteratedFDeriv ℝ k g (φ (x, 0)) (fun _ => e0 (m + 1)) := by rw [hyy]
    _ = iteratedDeriv k (fun t => g (φ (x, t))) 0 := iteratedFDeriv_native_normal_line hg x k
    _ = _ := by
      have hline : (fun t => g (φ (x, t))) = (fun t => w (x, t)) := by
        funext t
        change w (φ.symm (φ (x, t))) = _
        rw [φ.symm_apply_apply]
      rw [hline]

/-- Equality of the signed normal slices across an open face implies equality
of the native full jets. -/
theorem flatAgree_of_signed_normal_jets {f₁ f₂ : F → V} {w₁ w₂ : X → V}
    (hw₁ : ContDiff ℝ ∞ w₁) (hw₂ : ContDiff ℝ ∞ w₂) {U : Set F} (hU : IsOpen U)
    (he₁ : EqOn f₁ (w₁ ∘ (plainCollar m).symm) (U ∩ range J))
    (he₂ : EqOn f₂ (w₂ ∘ (plainCollar m).symm) (U ∩ range J))
    (hjet : ∀ k x, plainCollar m (x, 0) ∈ U →
      iteratedDeriv k (fun t => w₁ (x, t)) 0 = iteratedDeriv k (fun t => w₂ (x, t)) 0) :
    ∀ y ∈ U, y 0 = 0 → FlatAgree f₁ f₂ y := by
  have contDiff_read {f : F → V} {w : X → V} (hw : ContDiff ℝ ∞ w)
      (he : EqOn f (w ∘ (plainCollar m).symm) (U ∩ range J)) :
      ContDiffOn ℝ ∞ f (range J ∩ U) := by
    rw [inter_comm]
    exact (hw.comp (plainCollar m).symm.contDiff).contDiffOn.congr he
  refine flatAgree_of_normal_jets hU (contDiff_read hw₁ he₁) (contDiff_read hw₂ he₂) ?_
  intro k y hy hy₀
  rw [native_normal_jet_of_signed hw₁ hU he₁ hy hy₀ k,
    native_normal_jet_of_signed hw₂ hU he₂ hy hy₀ k]
  apply hjet
  have h : ((plainCollar m).symm y).2 = 0 := by
    rw [← plainCollar_height, (plainCollar m).apply_symm_apply, hy₀]
  simpa only [← h, Prod.mk.eta, (plainCollar m).apply_symm_apply] using hy

end LocalCalderon.GlobalN1
