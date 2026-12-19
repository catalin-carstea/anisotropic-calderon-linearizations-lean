module

public import Proof.LocalCalderon.GlobalPatchG3Green
public import Proof.LocalCalderon.GlobalPatchG3IbpMag
public import Proof.LocalCalderon.GlobalPatchG3Weak
public import Proof.LocalCalderon.GlobalPatchVolume
public import Proof.LocalCalderon.GlobalPatchReg
public import Proof.LocalCalderon.GlobalPatchMetric
import Mathlib

/-! # G3 : a weak equation on `M` is a very weak equation for `J · P` in every patch -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Bundle Set MeasureTheory Filter TopologicalSpace Matrix
open scoped ContDiff Manifold Topology ENNReal

section G3

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem veryWeakSol_patch : veryWeakSol_patchStmt n M := by
  intro _ _ _ _ _ _ g μ hμ A hA q hq Ω u Du F h c hc
  obtain ⟨hH, hW⟩ := h
  have hUo : IsOpen (c.U : Set (E n)) := c.U.isOpen
  have hl2 := GP.l2Loc_patch g c hc hH
  refine ⟨hl2, ?_⟩
  intro ψ hψ hcs hs
  have hv := GP.contMDiff_testFn c hψ hcs hs
  have hsupp : tsupport (GP.testFn c ψ) ⊆ Ω ∩ (J).interior M := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := GP.tsupport_testFn c hcs hs hx
    exact ⟨hc ⟨y, hs hy, rfl⟩, c.image_interior ⟨y, hs hy, rfl⟩⟩
  have hE := hW _ hv hsupp
  set v := GP.testFn c ψ with hvdef
  have hS : MeasurableSet (c.φ '' (c.U : Set (E n))) := c.isOpen_image.measurableSet
  have hnS : ∀ x, x ∉ c.φ '' (c.U : Set (E n)) → x ∉ tsupport v := fun x hx hxt => by
    obtain ⟨y, hy, rfl⟩ := GP.tsupport_testFn c hcs hs hxt
    exact hx ⟨y, hs hy, rfl⟩
  have hv0 : ∀ x, x ∉ c.φ '' (c.U : Set (E n)) → v x = 0 ∧ mfderiv J Cc v x = 0 := fun x hx => by
    have hev : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (hnS x hx)
    refine ⟨hev.eq_of_nhds, ?_⟩
    rw [hev.mfderiv_eq]
    show mfderiv J Cc (fun _ : M => (0 : ℂ)) x = 0
    exact mfderiv_const
  have hG0 : ∀ x, x ∉ c.φ '' (c.U : Set (E n)) → GP.greenIntegrand g A q u Du v x = 0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hv0 x hx
    simp only [GP.greenIntegrand, h1, h2]
    simp only [mul_zero, add_zero]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    exact mul_eq_zero_of_right _ (sub_self _)
  have hF0 : ∀ x, x ∉ c.φ '' (c.U : Set (E n)) → F x * v x = 0 := fun x hx => by
    rw [(hv0 x hx).1, mul_zero]
  -- right-hand side
  have hR : ∫ x, F x * v x ∂μ = ∫ x, (Thm21.Jg (pullMetric g c.φ) x : ℂ) * F (c.φ x) * ψ x := by
    have h1 : ∫ x in (c.U : Set (E n)), (Thm21.Jg (pullMetric g c.φ) x : ℂ) * F (c.φ x) * ψ x =
        ∫ x, (Thm21.Jg (pullMetric g c.φ) x : ℂ) * F (c.φ x) * ψ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]; simp)
    rw [← h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero hF0,
      integral_patch n M hμ c (fun x => F x * v x)]
    refine setIntegral_congr_fun hUo.measurableSet fun y hy => ?_
    simp only [hvdef, GP.testFn_apply c ψ hy]
    ring
  -- left-hand side
  have hAc : ∀ i, ContDiffOn ℝ ∞ (fun x => pullForm A c.φ x i) (c.U : Set (E n)) :=
    fun i => GP.pullForm_contDiffOn c hA i
  have hg : SmoothElliptic (c.U : Set (E n)) (pullMetric g c.φ) :=
    ⟨fun i k => GP.pullMetric_contDiffOn g c i k, fun y hy => GP.pullMetric_posDef g c hy⟩
  have hD : ∀ k, TauCeti.HasWeakLineDerivOn volume c.U (u ∘ c.φ)
      (fun y => Du (c.φ y) (mfderiv Ie J c.φ y (axis k))) (axis k) :=
    fun k => GP.weak_patch g c hc hH k
  have hqw : LocallyIntegrableOn (fun x => (q ∘ c.φ) x * (u ∘ c.φ) x) (c.U : Set (E n)) volume := by
    rw [locallyIntegrableOn_iff hUo.isLocallyClosed]
    intro K hK hKc
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
    have h1 : Integrable (u ∘ c.φ) (volume.restrict K) := (hl2 K hK hKc).integrable one_le_two
    exact (h1.mul_of_top_left (GP.lInfLoc hμ c hq K hK hKc)).congr
      (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hI := GP.ibp_magOp c.U hg hAc (q := q ∘ c.φ) (w := u ∘ c.φ) hD
    (hD 0).locallyIntegrableOn hqw hψ hcs hs
  have hL : greenPair g μ A q u Du v =
      ∫ x, (∑ j, ∑ k, ((Thm21.Dg (pullMetric g c.φ) x j k : ℝ) : ℂ) *
        (Du (c.φ x) (mfderiv Ie J c.φ x (axis j)) + Complex.I * pullForm A c.φ x j * (u ∘ c.φ) x) *
        (fderiv ℝ ψ x (axis k) - Complex.I * pullForm A c.φ x k * ψ x)) +
        (Thm21.Jg (pullMetric g c.φ) x : ℂ) * (q ∘ c.φ) x * (u ∘ c.φ) x * ψ x := by
    have h1 : ∫ x in (c.U : Set (E n)), (∑ j, ∑ k, ((Thm21.Dg (pullMetric g c.φ) x j k : ℝ) : ℂ) *
        (Du (c.φ x) (mfderiv Ie J c.φ x (axis j)) + Complex.I * pullForm A c.φ x j * (u ∘ c.φ) x) *
        (fderiv ℝ ψ x (axis k) - Complex.I * pullForm A c.φ x k * ψ x)) +
        (Thm21.Jg (pullMetric g c.φ) x : ℂ) * (q ∘ c.φ) x * (u ∘ c.φ) x * ψ x =
        ∫ x, (∑ j, ∑ k, ((Thm21.Dg (pullMetric g c.φ) x j k : ℝ) : ℂ) *
        (Du (c.φ x) (mfderiv Ie J c.φ x (axis j)) + Complex.I * pullForm A c.φ x j * (u ∘ c.φ) x) *
        (fderiv ℝ ψ x (axis k) - Complex.I * pullForm A c.φ x k * ψ x)) +
        (Thm21.Jg (pullMetric g c.φ) x : ℂ) * (q ∘ c.φ) x * (u ∘ c.φ) x * ψ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have h1 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
        have h2 : fderiv ℝ ψ x = 0 := by
          have : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))
          rw [this.fderiv_eq]; simp
        simp [h1, h2])
    rw [← h1, GP.greenPair_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero hG0,
      integral_patch n M hμ c (GP.greenIntegrand g A q u Du v)]
    exact setIntegral_congr_fun hUo.measurableSet fun y hy =>
      GP.greenIntegrand_patch g c A q u Du hψ hcs hs hy
  show ∫ x, (u ∘ c.φ) x * (Thm21.magOp (pullMetric g c.φ) (pullForm A c.φ) (q ∘ c.φ)).appT ψ x = _
  rw [hI, ← hL, hE, hR]

end G3

end LocalCalderon.Global
