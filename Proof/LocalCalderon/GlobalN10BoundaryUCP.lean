module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalT14BoundaryUCP
import Proof.LocalCalderon.GlobalPatchG3IbpMag
import Proof.LocalCalderon.GlobalPatchG5
import Proof.LocalCalderon.GlobalPatchG5Ucp
import Proof.LocalCalderon.GlobalPatchG5Adm
import Proof.LocalCalderon.TransportGhost
import Proof.LocalCalderon.WeakGreenHalf
import Mathlib

/-! # N8: magnetic unique continuation after zero extension across the face -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set MeasureTheory TopologicalSpace LocalCalderon.Thm21
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n : ℕ} [NeZero n]

def chartPair (g : E n → Matrix (Fin n) (Fin n) ℝ) (A : E n → Fin n → ℂ)
    (q w : E n → ℂ) (D : Fin n → E n → ℂ) (ψ : E n → ℂ) (x : E n) : ℂ :=
    (∑ j, ∑ k, (Dg g x j k : ℂ) * (D j x + Complex.I * A x j * w x) *
      (fderiv ℝ ψ x (axis k) - Complex.I * A x k * ψ x)) +
        (Jg g x : ℂ) * q x * w x * ψ x

/-- A solution whose trace and magnetic boundary pairing vanish continues by zero
across the face. The proof uses the same ambient zero extension as the harmonic case. -/
theorem magnetic_boundary_ucp_half {O : Opens (E n)} (hc : IsConnected (O : Set (E n)))
    {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : SmoothElliptic O g)
    {A : E n → Fin n → ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) O)
    {q : E n → ℂ} (hq : LInfLoc O q)
    {w : E n → ℂ} {D : Fin n → E n → ℂ}
    (hw : LocalL2 ((O : Set (E n)) ∩ range (𝓡∂ n)) w)
    (hD : ∀ i, WeakPartial ((O : Set (E n)) ∩ range (𝓡∂ n)) i w (D i))
    (hzero : ByParts ((O : Set (E n)) ∩ range (𝓡∂ n)) 0 w (D 0))
    (hflux : ∀ ψ : E n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
      (∫ x in (O : Set (E n)) ∩ range (𝓡∂ n), chartPair g A q w D ψ x) = 0)
    {V : Set (E n)} (hV : IsOpen V) (hVne : V.Nonempty) (hVO : V ⊆ O)
    (hVzero : (((O : Set (E n)) ∩ range (𝓡∂ n)).indicator w) =ᵐ[volume.restrict V] 0) :
    w =ᵐ[volume.restrict ((O : Set (E n)) ∩ range (𝓡∂ n))] 0 := by
  let S := (O : Set (E n)) ∩ range (𝓡∂ n)
  have hSm : MeasurableSet S := O.isOpen.measurableSet.inter isClosed_range_J.measurableSet
  have hWeak i : TauCeti.HasWeakLineDerivOn volume O (S.indicator w)
      (S.indicator (D i)) (axis i) := by
    have hb : ByParts S i w (D i) := by
      by_cases hi : i = 0
      · subst i
        exact hzero
      · exact byParts_tangential ⟨O, O.isOpen, rfl⟩ hi hw (hD i).1 (hD i).2
    exact (hasWeakLineDerivOn_ghost O.isOpen hw (hD i).1 hb).mono fun x hx => Or.inl hx
  have hL2 : L2Loc O (S.indicator w) := by
    intro K hKO hK
    refine (memLp_indicator_iff_restrict hSm.nullMeasurableSet).2 ?_
    rw [Measure.restrict_restrict hSm]
    refine hw _ ?_ ?_
    · exact inter_subset_left
    · have he : S ∩ K = K ∩ range (𝓡∂ n) := by
        ext x
        exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hKO hx.1, hx.2⟩, hx.1⟩⟩
      rw [he]
      exact hK.inter_right isClosed_range_J
  have hLoc : LocallyIntegrableOn (S.indicator w) O volume :=
    (locallyIntegrableOn_ghost O.isOpen hw).mono_set fun x hx => Or.inl hx
  have he : (S.indicator w) =ᵐ[volume.restrict (O : Set (E n))] 0 := by
    refine GP.ucp_op O hc _ (GP.magOp_admissible O.isOpen hg hA hq)
      _ hL2 ?_ V hV hVne hVO hVzero
    intro ψ hψ hψc hψO
    have hqw : LocallyIntegrableOn (fun x => q x * S.indicator w x) O volume := by
      refine (locallyIntegrableOn_iff O.isOpen.isLocallyClosed).2 fun K hKO hK => ?_
      haveI : IsFiniteMeasure ((volume : Measure (E n)).restrict K) :=
        ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hK.measure_lt_top⟩
      have hLp : MemLp (fun x => q x * S.indicator w x) 2 (volume.restrict K) :=
        (hq K hKO hK).mul (hL2 K hKO hK)
      exact memLp_one_iff_integrable.1 (hLp.mono_exponent (by norm_num))
    change (∫ x, S.indicator w x * (magOp g A q).appT ψ x) = 0
    rw [GP.ibp_magOp O hg hA hWeak hLoc hqw hψ hψc hψO]
    have heq : (fun x => chartPair g A q (S.indicator w)
          (fun i => S.indicator (D i)) ψ x) =
        S.indicator (chartPair g A q w D ψ) := by
      funext x
      by_cases hx : x ∈ S <;> simp [chartPair, hx]
    change (∫ x, chartPair g A q (S.indicator w) (fun i => S.indicator (D i)) ψ x) = 0
    rw [heq, integral_indicator hSm]
    exact hflux ψ hψ hψc hψO
  filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
    ae_restrict_mem hSm] with x hx hxS
  exact (indicator_of_mem (show x ∈ S from hxS) w).symm.trans hx


end LocalCalderon.Global.N10
