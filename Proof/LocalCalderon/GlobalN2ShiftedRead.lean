module

public import Proof.LocalCalderon.GlobalN2Identification
public import Proof.LocalCalderon.GlobalN2FieldRead
import Mathlib

/-! # N2: signed coordinates after moving the old boundary -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N2

open Filter Set Cap
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "K" => 𝓘(ℝ, Zt n × ℝ)
local notation "Ie" => 𝓘(ℝ, E n)

def nativeRead (D : ProductBoundaryChart n M) : M → E n :=
  (splitL n).symm ∘ D.coord

def signedRead (D : ProductBoundaryChart n M) (e : (Zt n × ℝ) ≃ (Zt n × ℝ)) : M → E n :=
  (splitL n).symm ∘ e.symm ∘ D.coord

theorem nativeRead_smooth (D : ProductBoundaryChart n M) :
    ContMDiffOn J Ie ∞ (nativeRead D) D.coord.source :=
  ((splitL n).symm.contDiff.contMDiff).comp_contMDiffOn D.smooth

theorem signedRead_smooth (D : ProductBoundaryChart n M) {e : (Zt n × ℝ) ≃ (Zt n × ℝ)}
    (he : ContDiff ℝ ∞ e.symm) : ContMDiffOn J Ie ∞ (signedRead D e) D.coord.source :=
  ((splitL n).symm.contDiff.contMDiff).comp_contMDiffOn (he.contMDiff.comp_contMDiffOn D.smooth)

theorem chart_deriv_injective (D : ProductBoundaryChart n M) {x : M} (hx : x ∈ D.coord.source) :
    Function.Injective (mfderiv J K D.coord x) := by
  have hd := (D.smooth.contMDiffAt (D.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hi := (D.smooth_inverse (D.coord x) (D.coord.map_source hx)).mdifferentiableWithinAt (by simp)
  have hChain := HasMFDerivWithinAt.comp x hi.hasMFDerivWithinAt
    (hd.hasMFDerivAt.hasMFDerivWithinAt (s := D.coord.source)) (fun _ hz => D.coord.map_source hz)
  have hEq : D.coord.symm ∘ D.coord =ᶠ[𝓝 x] id :=
    mem_of_superset (D.open_source.mem_nhds hx) (fun y hy => D.coord.left_inv hy)
  have hD := ((hasMFDerivAt_id (I := J) x).congr_of_eventuallyEq hEq).hasMFDerivWithinAt
    (s := D.coord.source)
  have h := (D.open_source.uniqueMDiffWithinAt hx).eq hChain hD
  intro v w he
  have hv := congrArg (fun L => L v) h
  have hw := congrArg (fun L => L w) h
  change (mfderivWithin K J D.coord.symm D.coord.target (D.coord x)) (mfderiv J K D.coord x v) = v at hv
  change (mfderivWithin K J D.coord.symm D.coord.target (D.coord x)) (mfderiv J K D.coord x w) = w at hw
  rw [he] at hv
  exact hv.symm.trans hw

private theorem fderiv_symm_injective {e : (Zt n × ℝ) ≃ (Zt n × ℝ)}
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (y : Zt n × ℝ) :
    Function.Injective (fderiv ℝ e.symm y) := by
  have h := fderiv_comp y (he.differentiable (by simp) (e.symm y)) (hei.differentiable (by simp) y)
  rw [show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply, fderiv_id] at h
  intro v w hvw
  have hv := congrArg (fun L : (Zt n × ℝ) →L[ℝ] (Zt n × ℝ) => L v) h
  have hw := congrArg (fun L : (Zt n × ℝ) →L[ℝ] (Zt n × ℝ) => L w) h
  change v = fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y v) at hv
  change w = fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y w) at hw
  rw [hvw] at hv
  exact hv.trans hw.symm

private theorem model_mfderiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (x : X) :
    (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, Y) f x : X →L[ℝ] Y) = fderiv ℝ f x := by
  ext v
  rw [mfderiv_eq_fderiv]
  rfl

theorem nativeRead_deriv_injective (D : ProductBoundaryChart n M) {x : M} (hx : x ∈ D.coord.source) :
    Function.Injective (mfderiv J Ie (nativeRead D) x) := by
  have hd := (D.smooth.contMDiffAt (D.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h₁ := (splitL n).symm.contDiff.contMDiff.contMDiffAt.mdifferentiableAt
    (x := D.coord x) (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hh := mfderiv_comp x h₁ hd
  change (mfderiv J Ie (nativeRead D) x : E n →L[ℝ] E n) =
    (mfderiv K Ie (splitL n).symm (D.coord x) : (Zt n × ℝ) →L[ℝ] E n).comp
      (mfderiv J K D.coord x : E n →L[ℝ] (Zt n × ℝ)) at hh
  change Function.Injective (mfderiv J Ie (nativeRead D) x : E n →L[ℝ] E n)
  rw [hh, model_mfderiv, (splitL n).symm.hasFDerivAt.fderiv]
  exact (splitL n).symm.injective.comp (chart_deriv_injective D hx)

theorem signedRead_deriv_injective (D : ProductBoundaryChart n M)
    {e : (Zt n × ℝ) ≃ (Zt n × ℝ)} (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    {x : M} (hx : x ∈ D.coord.source) :
    Function.Injective (mfderiv J Ie (signedRead D e) x) := by
  have hd := (D.smooth.contMDiffAt (D.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hi := hei.contMDiff.contMDiffAt.mdifferentiableAt (x := D.coord x) (by simp : (∞ : ℕ∞ω) ≠ 0)
  have h₁ := (splitL n).symm.contDiff.contMDiff.contMDiffAt.mdifferentiableAt
    (x := e.symm (D.coord x)) (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hh := mfderiv_comp x h₁ (hi.comp x hd)
  have hh' := mfderiv_comp x hi hd
  change (mfderiv J Ie (signedRead D e) x : E n →L[ℝ] E n) =
    (mfderiv K Ie (splitL n).symm (e.symm (D.coord x)) : (Zt n × ℝ) →L[ℝ] E n).comp
      (mfderiv J K (e.symm ∘ D.coord) x : E n →L[ℝ] (Zt n × ℝ)) at hh
  change (mfderiv J K (e.symm ∘ D.coord) x : E n →L[ℝ] (Zt n × ℝ)) =
    (mfderiv K K e.symm (D.coord x) : (Zt n × ℝ) →L[ℝ] (Zt n × ℝ)).comp
      (mfderiv J K D.coord x : E n →L[ℝ] (Zt n × ℝ)) at hh'
  change Function.Injective (mfderiv J Ie (signedRead D e) x : E n →L[ℝ] E n)
  rw [hh, hh', model_mfderiv, model_mfderiv, (splitL n).symm.hasFDerivAt.fderiv]
  exact (splitL n).symm.injective.comp ((fderiv_symm_injective he hei (D.coord x)).comp
    (chart_deriv_injective D hx))

theorem signedRead_emb {Γ : Set M} {D : ProductBoundaryChart n M} {b : Zt n → ℝ}
    {e : (Zt n × ℝ) ≃ (Zt n × ℝ)} {z₀ : Zt n} {r : ℝ} (C : ShiftedCapChart D Γ b e z₀ r)
    {x : M} (hx : x ∈ D.coord.source) : signedRead D e (C.cap.emb x) = nativeRead D x := by
  change (splitL n).symm (e.symm (D.coord (C.cap.emb x))) = (splitL n).symm (D.coord x)
  rw [C.emb_coord x hx, e.symm_apply_apply]

theorem signedRead_emb_deriv {Γ : Set M} {D : ProductBoundaryChart n M} {b : Zt n → ℝ}
    {e : (Zt n × ℝ) ≃ (Zt n × ℝ)} {z₀ : Zt n} {r : ℝ} (C : ShiftedCapChart D Γ b e z₀ r)
    (he : ContDiff ℝ ∞ e.symm) {x : M} (hx : x ∈ D.coord.source) :
    (mfderiv J Ie (signedRead D e) (C.cap.emb x)).comp (mfderiv J J C.cap.emb x) =
      mfderiv J Ie (nativeRead D) x := by
  have hD := ((signedRead_smooth D he).contMDiffAt
    (D.open_source.mem_nhds ((C.emb_mem x).2 hx))).mdifferentiableAt (by simp)
  have heq : signedRead D e ∘ C.cap.emb =ᶠ[𝓝 x] nativeRead D :=
    mem_of_superset (D.open_source.mem_nhds hx) (fun _ hy => signedRead_emb C hy)
  have hh := heq.mfderiv_eq (I := J) (I' := Ie)
  ext v
  have he := congrArg (fun L : E n →L[ℝ] E n => L v) hh
  rw [mfderiv_comp x hD (C.cap.smooth.mdifferentiableAt (by simp))] at he
  exact he

end LocalCalderon.Global.N2
