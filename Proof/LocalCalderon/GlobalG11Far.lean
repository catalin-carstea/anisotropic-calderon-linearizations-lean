module

public import Proof.LocalCalderon.GlobalG11Interior
public import Proof.LocalCalderon.GlobalG11Riesz
import Proof.LocalCalderon.GlobalG10
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem exists_far_block (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q)
    (c : CoordPatch n M) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E n)))
    {S : Set M} (hS : MeasurableSet S) (hsep : Disjoint S (c.φ '' (c.U : Set (E n)))) :
    ∃ G : M × M → ℂ, MemLp G 2 ((μ.restrict (c.φ '' K)).prod (μ.restrict S)) ∧
      ∀ (F : M → ℂ), MemLp F 2 (μ.restrict S) → ∀ u Du,
      WeakDirichlet g μ A q u Du (S.indicator F) →
        ∀ᵐ x ∂μ.restrict (c.φ '' K), u x = ∫ y in S, G (x, y) * F y ∂μ := by
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  let out := c.φ '' K
  let X := TauCeti.extendByZeroRestrict (p := 2) (F := ℂ) ℂ μ hS.nullMeasurableSet
  let P := LpToLpRestrictCLM M ℂ ℂ μ 2 out
  obtain ⟨_, hsolv, _⟩ := dirichlet_solvable (n := n) (M := M) hμ hA hq hinj
  obtain ⟨R, hR⟩ := exists_dirichletInverse hμ hA hq hinj
  let T := P.comp (R.comp X.toContinuousLinearMap)
  obtain ⟨B, hB, hest⟩ := dirichlet_interior_bound hn hμ hA hq c hK hKU
  let C := B * ‖R‖
  have hc : 0 ≤ C := by positivity
  have hTb : ∀ f, ∀ᵐ x ∂μ.restrict out, ‖T f x‖ ≤ C * ‖f‖ := by
    intro f
    let F := X f
    obtain ⟨u, Du, hu⟩ := hsolv F (Lp.memLp F)
    have hF0 : (F : M → ℂ) =ᵐ[μ.restrict (c.φ '' (c.U : Set (E n)))] 0 := by
      filter_upwards [ae_restrict_of_ae (TauCeti.coeFn_extendByZeroRestrict ℂ hS.nullMeasurableSet f),
        ae_restrict_mem c.isOpen_image.measurableSet] with x hx hxU
      rw [hx, indicator_of_notMem (fun hxS => Set.disjoint_left.mp hsep hxS hxU)]
      rfl
    have huR : (R F : M → ℂ) =ᵐ[μ] u := by
      simpa only [Lp.toLp_coeFn] using hR F (Lp.memLp F) u Du hu
    have hT : (T f : M → ℂ) =ᵐ[μ.restrict out] u :=
      (LpToLpRestrictCLM_coeFn ℂ out (R F)).trans (ae_restrict_of_ae huR)
    have huN : (eLpNorm u 2 μ).toReal = ‖R F‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae huR]
    have hnorm : ‖R F‖ ≤ ‖R‖ * ‖f‖ := by
      calc
        _ ≤ ‖R‖ * ‖F‖ := R.le_opNorm _
        _ = ‖R‖ * ‖f‖ := by rw [X.norm_map]
    filter_upwards [hT, hest u Du F hu hF0] with x hx hux
    rw [hx]
    exact (hux.trans_eq (by rw [huN])).trans
      ((mul_le_mul_of_nonneg_left hnorm hB).trans_eq (by simp only [C, mul_assoc]))
  obtain ⟨G, hG, hg⟩ := exists_l2_kernel_of_ae_bound T hc hTb
  refine ⟨G, hG, fun F hF u Du hu => ?_⟩
  let f := hF.toLp F
  have hSF : MemLp (S.indicator F) 2 μ := (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hF
  have hXF : X f = hSF.toLp (S.indicator F) := by
    apply Lp.ext
    have h1 := TauCeti.coeFn_extendByZeroRestrict ℂ hS.nullMeasurableSet f
    have h2 := hF.coeFn_toLp
    filter_upwards [h1, (ae_restrict_iff' hS).1 h2, hSF.coeFn_toLp] with x hx hxS hz
    rw [hx, hz]
    by_cases ht : x ∈ S
    · simpa [ht, f] using hxS ht
    · simp [ht]
  have hT : (T f : M → ℂ) =ᵐ[μ.restrict out] u := by
    refine (LpToLpRestrictCLM_coeFn ℂ out (R (X f))).trans (ae_restrict_of_ae ?_)
    rw [hXF]
    exact hR _ hSF u Du hu
  filter_upwards [hT, hg f] with x h1 h2
  rw [← h1, h2]
  exact integral_congr_ae (hF.coeFn_toLp.mono fun y hy => congrArg (G (x, y) * ·) hy)

end LocalCalderon.Global.G11
