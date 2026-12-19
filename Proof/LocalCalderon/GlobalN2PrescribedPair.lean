module

public import Proof.LocalCalderon.GlobalN2ReadTransport
public import Proof.LocalCalderon.GlobalN2FieldGlue
import Mathlib

/-! # N2: realize the signed coefficient extensions as common local cap fields -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N2

open Filter Set Cap
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

variable {Γ : Set M} {Δ : Set N} {p : M} {Θ : M → N} {O : Set M}
variable (D : CommonProductCharts (n := n) Γ Δ p Θ O)

theorem read_native_left (Pb : PullOp n V) (s : M → V) {x : M}
    (hx : x ∈ D.D₁.coord.source) :
    Pb.P (mfderiv J Ie (nativeRead D.D₁) x) (fieldRep Pb s p (nativeRead D.D₁ x)) = s x := by
  rw [nativeRead_preferred D]
  exact pull_fieldRep Pb s p (D.native_source hx)

theorem read_native_right (Pb : PullOp n V) (s : N → V) (hO : IsOpen O)
    (hΘ : ContMDiffOn J J ∞ Θ O) {y : N} (hy : y ∈ D.D₂.coord.source) :
    Pb.P (mfderiv J Ie (nativeRead D.D₂) y)
      (fieldRep Pb (manifoldPull Pb s Θ) p (nativeRead D.D₂ y)) = s y := by
  rw [D.source_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hχ : nativeRead D.D₂ (Θ x) = nativeRead D.D₁ x := by
    rw [← capMap_eq D hx, nativeRead_comp_capMap D hx]
  let L : E n →L[ℝ] E n := mfderiv J J Θ x
  let R : E n →L[ℝ] E n := mfderiv J Ie (nativeRead D.D₂) (Θ x)
  let A : E n →L[ℝ] E n := mfderiv J Ie (nativeRead D.D₁) x
  have he : R.comp L = A := nativeRead_comp_Θ_deriv D hO hΘ hx
  have hL : Function.Injective L := by
    intro a b hab
    apply nativeRead_deriv_injective D.D₁ hx
    exact (congrArg (fun r : E n →L[ℝ] E n => r a) he).symm.trans
      ((congrArg R hab).trans (congrArg (fun r : E n →L[ℝ] E n => r b) he))
  let β := fieldRep Pb (manifoldPull Pb s Θ) p (nativeRead D.D₁ x)
  rw [hχ]
  change Pb.P R β = s (Θ x)
  apply pullOp_injective Pb hL
  rw [← Pb.comp, he]
  exact read_native_left D Pb (manifoldPull Pb s Θ) hx

theorem signed_pull_emb (Pb : PullOp n V)
    {A : ProductBoundaryChart n M} {b : Zt n → ℝ} {e : (Zt n × ℝ) ≃ (Zt n × ℝ)}
    {z₀ : Zt n} {r : ℝ} (C : ShiftedCapChart A Γ b e z₀ r)
    (he : ContDiff ℝ ∞ e.symm) {β : E n → V} {s : M → V}
    (h : ∀ x ∈ A.coord.source, Pb.P (mfderiv J Ie (nativeRead A) x) (β (nativeRead A x)) = s x)
    {x : M} (hx : C.cap.emb x ∈ A.coord.source) :
    Pb.P (mfderiv J J C.cap.emb x) (pullField Pb β (signedRead A e) (C.cap.emb x)) = s x := by
  have hx' := (C.emb_mem x).1 hx
  let L : E n →L[ℝ] E n := mfderiv J J C.cap.emb x
  let A' : E n →L[ℝ] E n := mfderiv J Ie (signedRead A e) (C.cap.emb x)
  have hh : A'.comp L = (mfderiv J Ie (nativeRead A) x : E n →L[ℝ] E n) :=
    signedRead_emb_deriv C he hx'
  change Pb.P L (Pb.P A' (β (signedRead A e (C.cap.emb x)))) = s x
  rw [← Pb.comp, hh, signedRead_emb C hx']
  exact h x hx'

variable {z₀ : Zt n} (P : PairedCaps D.D₁ D.D₂ Γ Δ z₀)

theorem signed_pull_agree (Pb : PullOp n V) {β₁ β₂ : E n → V}
    (h : EqOn β₁ β₂ (coeffDomain D.D₁ ∩ (range J)ᶜ)) {x : M} (hx : x ∈ P.left.cap.E) :
    Pb.P (mfderiv J J (capMap D) x)
      (pullField Pb β₂ (signedRead D.D₂ P.push) (capMap D x)) =
      pullField Pb β₁ (signedRead D.D₁ P.push) x := by
  have hxs := P.left.closure_sub (subset_closure hx)
  have hA : signedRead D.D₂ P.push (capMap D x) = signedRead D.D₁ P.push x := by
    change (splitL n).symm (P.push.symm (D.D₂.coord (capMap D x))) =
      (splitL n).symm (P.push.symm (D.D₁.coord x))
    rw [capMap_coords D hxs]
  have hh : signedRead D.D₁ P.push x ∈ coeffDomain D.D₁ ∩ (range J)ᶜ :=
    ⟨signedRead_mem D.D₁ P.box_sub₁ P.push_fixed hxs,
      signedRead_cap_exterior P.left P.height_bound P.height_support P.box_sub₁
        P.push_tangential P.push_seam P.push_mono hx⟩
  let A : E n →L[ℝ] E n := mfderiv J Ie (signedRead D.D₂ P.push) (capMap D x)
  let B : E n →L[ℝ] E n := mfderiv J J (capMap D) x
  let C : E n →L[ℝ] E n := mfderiv J Ie (signedRead D.D₁ P.push) x
  have hD : A.comp B = C := signedRead_comp_capMap_deriv D P.push P.smooth_inv hxs
  change Pb.P B (Pb.P A (β₂ (signedRead D.D₂ P.push (capMap D x)))) =
    Pb.P C (β₁ (signedRead D.D₁ P.push x))
  rw [← Pb.comp, hD, hA, h hh]

end LocalCalderon.Global.N2
