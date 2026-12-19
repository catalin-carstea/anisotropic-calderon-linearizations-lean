module

public import Proof.LocalCalderon.GlobalG11Near
public import Proof.LocalCalderon.GlobalG11Inverse
import Proof.LocalCalderon.GreenBdWeakEvaluation
import Proof.LocalCalderon.InhomUniform
import Proof.LocalCalderon.GlobalPatchG3
import TauCeti.MeasureTheory.Function.Lp.Norm

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal NNReal
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem interior_homogeneous_bound (hn : 2 ≤ n) {L : Thm21.Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ (U : Set (E n))) :
    ∃ S : Set (E n), IsCompact S ∧ S ⊆ (U : Set (E n)) ∧ ∃ B ≥ (0 : ℝ),
      ∀ u, Thm21.VeryWeakSol L U u 0 →
        ∀ᵐ x ∂volume.restrict K, ‖u x‖ ≤ B * (eLpNorm u 2 (volume.restrict S)).toReal := by
  obtain ⟨S, hS, hSU, d, hd, hball⟩ := Thm21.Inhom.compact_ball_neighborhood hK hKU
  obtain ⟨R, hR, C, hC, hb⟩ := Thm21.GB.veryWeak_compact_evaluation hn hL hK hKU
  let r := min d (R / 2)
  have hr : 0 < r := lt_min hd (by positivity)
  have hrR : r < R := (min_le_right _ _).trans_lt (by linarith)
  have hrd : r ≤ d := min_le_left _ _
  refine ⟨S, hS, hSU, C * r ^ (-(n : ℝ) / 2), by positivity, fun u hu => ?_⟩
  have hUS := hu.1 S hSU hS
  let v := hUS.toLp u
  have hnorm : ∫ y in S, ‖u y‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hUS.coeFn_toLp.mono fun y hy => by
      change ‖u y‖ ^ 2 = ‖hUS.toLp u y‖ ^ 2
      rw [hy])
  let p : ℝ≥0 := (n + 1 : ℕ)
  have hp : 2 ≤ p := by dsimp [p]; exact_mod_cast (show 2 ≤ n + 1 by omega)
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast ((by norm_num : (1 : ℝ≥0) ≤ 2).trans hp)⟩
  have hnp : (n : ℝ≥0∞) < p := by dsimp [p]; exact_mod_cast Nat.lt_succ_self n
  obtain ⟨_, hae⟩ := Thm21.GB.prep_contDiffOn hn hL hu (fun _ _ _ => MemLp.zero)
    (W := U) Subset.rfl hp hnp (fun _ _ _ => MemLp.zero)
  filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae_restrict_of_subset hKU hae] with x hx ex
  have hcl : _root_.Metric.closedBall x r ⊆ S :=
    (_root_.Metric.closedBall_subset_closedBall hrd).trans (hball x hx)
  have hux := hb x hx r ⟨hr, hrR⟩ (V := U) le_rfl (hcl.trans hSU) hu
  have hI : Integrable (fun y => ‖u y‖ ^ 2) (volume.restrict S) :=
    (memLp_two_iff_integrable_sq_norm hUS.aestronglyMeasurable).1 hUS
  have hle : ∫ y in _root_.Metric.ball x r, ‖u y‖ ^ 2 ≤ ∫ y in S, ‖u y‖ ^ 2 :=
    setIntegral_mono_set hI (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall fun y hy => hcl (_root_.Metric.ball_subset_closedBall hy))
  have hsqrt : Real.sqrt (∫ y in S, ‖u y‖ ^ 2) = (eLpNorm u 2 (volume.restrict S)).toReal := by
    rw [hnorm, Real.sqrt_sq (norm_nonneg _), Lp.norm_def, eLpNorm_congr_ae hUS.coeFn_toLp]
  rw [ex]
  calc
    _ ≤ ‖Thm21.GK0.prep u x‖ + r * ‖fderiv ℝ (Thm21.GK0.prep u) x‖ := le_add_of_nonneg_right (by positivity)
    _ ≤ _ := hux
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hle).trans_eq hsqrt) (by positivity)

theorem patch_eq_zero_of_source_zero {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (c : CoordPatch n M) {u F : M → ℂ} {Du : Form n M}
    (hu : WeakDirichlet g μ A q u Du F) (hF : F =ᵐ[μ.restrict (c.φ '' (c.U : Set (E n)))] 0) :
    Thm21.VeryWeakSol (patchOp c g A q) c.U (u ∘ c.φ) 0 := by
  have h := veryWeakSol_patch (n := n) (M := M) hμ hA hq (weakEqOn_univ hu)
    c (subset_univ _)
  have hFa := (ae_patch n M hμ c _).mp hF
  refine ⟨h.1, fun ψ hψ hψc hψs => ?_⟩
  rw [h.2 ψ hψ hψc hψs]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' c.U.isOpen.measurableSet).1 hFa] with x hx
  by_cases hxU : x ∈ (c.U : Set (E n))
  · simp [hx hxU]
  · simp [image_eq_zero_of_notMem_tsupport (fun h => hxU (hψs h))]

theorem dirichlet_interior_bound (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (c : CoordPatch n M) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E n))) :
    ∃ B ≥ (0 : ℝ), ∀ u Du F, WeakDirichlet g μ A q u Du F →
      F =ᵐ[μ.restrict (c.φ '' (c.U : Set (E n)))] 0 →
        ∀ᵐ x ∂μ.restrict (c.φ '' K), ‖u x‖ ≤ B * (eLpNorm u 2 μ).toReal := by
  obtain ⟨S, hS, hSU, B, hB, hest⟩ := interior_homogeneous_bound hn (patchOp_admissible hμ c hA hq) hK hKU
  obtain ⟨b, hb, hcomp⟩ := comp_bound hμ c hS hSU
  refine ⟨B * b, mul_nonneg hB hb, fun u Du F hu hF => ?_⟩
  have huL2 := h1Zero_memLp hμ hu.1
  have hbnd : (eLpNorm (u ∘ c.φ) 2 (volume.restrict S)).toReal ≤ b * (eLpNorm u 2 μ).toReal := by
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top huL2.eLpNorm_ne_top)
      (hcomp u huL2.aestronglyMeasurable)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at he
  have hpatch := hest (u ∘ c.φ) (patch_eq_zero_of_source_zero hμ hA hq c hu hF)
  have h' : ∀ᵐ x ∂volume.restrict K, ‖u (c.φ x)‖ ≤ B * b * (eLpNorm u 2 μ).toReal := by
    filter_upwards [hpatch] with x hx
    calc
      _ ≤ B * (eLpNorm (u ∘ c.φ) 2 (volume.restrict S)).toReal := hx
      _ ≤ B * (b * (eLpNorm u 2 μ).toReal) := mul_le_mul_of_nonneg_left hbnd hB
      _ = _ := (mul_assoc _ _ _).symm
  have hK' : ∀ᵐ x ∂(GP.patchMeasure g c).restrict K, ‖u (c.φ x)‖ ≤ B * b * (eLpNorm u 2 μ).toReal := by
    rw [GP.patchMeasure, restrict_withDensity hK.measurableSet,
      Measure.restrict_restrict hK.measurableSet, inter_eq_left.2 hKU]
    exact (withDensity_absolutelyContinuous _ _).ae_le h'
  let ρ := (GP.patchMeasure g c).restrict K
  have hmap : ρ.map c.φ = μ.restrict (c.φ '' K) := patchMeasure_restrict_map hμ c hK hKU
  let v := huL2.aestronglyMeasurable.mk u
  have hvm : Measurable v := huL2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have huve : u =ᵐ[ρ.map c.φ] v := by
    rw [hmap]
    exact ae_restrict_of_ae huL2.aestronglyMeasurable.ae_eq_mk
  have hφ : AEMeasurable c.φ ρ := (GP.aemeasurable_phi g c).mono_measure Measure.restrict_le_self
  have hm : MeasurableSet {x | ‖v x‖ ≤ B * b * (eLpNorm u 2 μ).toReal} :=
    measurableSet_le hvm.norm measurable_const
  have hv : ∀ᵐ x ∂ρ.map c.φ, ‖v x‖ ≤ B * b * (eLpNorm u 2 μ).toReal := by
    refine (ae_map_iff hφ hm).2 ?_
    filter_upwards [hK', (Measure.tendsto_ae_map hφ).eventually huve] with x hx ex
    rw [← ex]
    exact hx
  rw [← hmap]
  filter_upwards [hv, huve] with x hx ex
  rw [ex]
  exact hx

end LocalCalderon.Global.G11
