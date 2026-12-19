module

public import Proof.LocalCalderon.GlobalG11K0Source
import Proof.LocalCalderon.GlobalG11ProductLp
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal ContDiff Manifold
set_option linter.style.haveILetI false

/-- A measurable L²-valued field has a jointly measurable representative. -/
theorem exists_joint_rep_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [SeparableSpace (Lp ℂ 2 ν)] {b : X → Lp ℂ 2 ν} (hb : AEStronglyMeasurable b μ) :
    ∃ a : X × Y → ℂ, AEStronglyMeasurable a (μ.prod ν) ∧
      ∀ᵐ x ∂μ, (fun y => a (x, y)) =ᵐ[ν] b x := by
  let r (x : X) : ℂ := ((1 + ‖b x‖ : ℝ) : ℂ)
  have hr (x) : r x ≠ 0 := by
    dsimp [r]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hrm : AEStronglyMeasurable r μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_const.add hb.norm)
  let c : X → Lp ℂ 2 ν := fun x => (r x)⁻¹ • b x
  have hc : MemLp c 2 μ := (memLp_top_of_bound (hrm.inv₀.smul hb) 1 (Eventually.of_forall fun x => by
    change ‖(r x)⁻¹ • b x‖ ≤ 1
    simp only [c, norm_smul, norm_inv, r, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 + ‖b x‖), inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith)).mono_exponent le_top
  obtain ⟨a, ha, he⟩ := exists_joint_rep hc
  refine ⟨fun z => r z.1 * a z, hrm.comp_fst.mul ha.aestronglyMeasurable, ?_⟩
  filter_upwards [he] with x hx
  filter_upwards [hx, Lp.coeFn_smul (r x)⁻¹ (b x)] with y hy hy'
  change r x * a (x, y) = b x y
  rw [hy, show c x y = (r x)⁻¹ * b x y from hy', ← mul_assoc, mul_inv_cancel₀ (hr x), one_mul]

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- Construct the joint kernel whose row at (x) is the transpose resolvent of
the source (f(cdot)G₁(x,cdot)). It is defined on the open zero set of (f). -/
theorem exists_k0_rows {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {G : M × M → ℂ} {f : M → ℂ} {O : Set M} (hO : IsOpen O)
    (hsrc : ∀ K ⊆ O, IsCompact K → MemLp (fun z => f z.2 * G z) 2 ((μ.restrict K).prod μ))
    {R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} :
    ∃ K₀ : M × M → ℂ,
      (∀ K ⊆ O, IsCompact K → MemLp K₀ 2 ((μ.restrict K).prod μ)) ∧
      ∀ᵐ x ∂μ.restrict O, (fun y => K₀ (x, y)) =ᵐ[μ]
        R (inhomCurryLp 2 μ (fun z => f z.2 * G z) x) := by
  classical
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  let b : M → Lp ℂ 2 μ := fun x => R (inhomCurryLp 2 μ (fun z => f z.2 * G z) x)
  have hbK (K : Set M) (hKO : K ⊆ O) (hK : IsCompact K) : MemLp b 2 (μ.restrict K) := by
    exact R.comp_memLp' ((hsrc K hKO hK).memLp_inhomCurryLp (by norm_num))
  have hloc (x : M) (hx : x ∈ O) : ∃ K : Set M, K ∈ 𝓝 x ∧ IsCompact K ∧ K ⊆ O := by
    obtain ⟨K, hk, hKO, hK⟩ := local_compact_nhds (hO.mem_nhds hx)
    exact ⟨K, hk, hK, hKO⟩
  choose! K hKn hK hKO using hloc
  obtain ⟨s, hsO, hsc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := O) (f := K)
    (fun x hx => mem_nhdsWithin_of_mem_nhds (hKn x hx))
  have : Countable s := hsc.to_subtype
  have hcover : O = ⋃ x : s, K x.val := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion.2 ⟨⟨z, hz⟩, hxz⟩
    · exact iUnion_subset fun x => hKO x (hsO x.2)
  have hb : AEStronglyMeasurable b (μ.restrict O) := by
    rw [hcover, aestronglyMeasurable_iUnion_iff]
    exact fun x => (hbK (K x) (hKO x (hsO x.2)) (hK x (hsO x.2))).aestronglyMeasurable
  obtain ⟨a, ha, he⟩ := exists_joint_rep_ae hb
  refine ⟨a, fun L hLO hL => ?_, he⟩
  have hle : μ.restrict L ≤ μ.restrict O := Measure.restrict_mono hLO le_rfl
  exact (lp_of_rows (ha.mono_measure (Measure.prod_mono hle le_rfl)) (hbK L hLO hL)
    (he.filter_mono (ae_mono hle))).choose

end LocalCalderon.Global.G11
