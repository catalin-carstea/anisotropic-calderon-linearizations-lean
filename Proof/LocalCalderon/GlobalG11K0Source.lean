module

public import Proof.LocalCalderon.GlobalG11Weighted
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalG11Forward
import TauCeti.MeasureTheory.Function.Lp.Indicator

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal ContDiff Manifold
set_option linter.style.haveILetI false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- In the E4 composition, (f(y)G₁(x,y)) is square-integrable for (x) in any
compact subset of the open zero set of (f). -/
theorem k0_source_memLp {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q) {G : M × M → ℂ} (hG : IsGreen g μ A q G)
    {f : M → ℂ} (hf : MemLp f 2 μ) {O K : Set M} (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hfO : f =ᵐ[μ.restrict O] 0) :
    MemLp (fun z : M × M => f z.2 * G z) 2 ((μ.restrict K).prod μ) := by
  classical
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  let S := Oᶜ
  have hS : IsCompact S := hO.isClosed_compl.isCompact
  have hSK : Disjoint S K := disjoint_left.2 fun x hx hxK => hx (hKO hxK)
  have hA' : SmoothForm (-A) := fun p i => (hA p i).neg
  obtain ⟨hinj', _, hsolv⟩ := dirichlet_solvable (n := n) (M := M) hμ hA hq hinj
  obtain ⟨R, hR⟩ := exists_dirichletInverse hμ hA' hq hinj'
  obtain ⟨B, hB, hbound⟩ := inverse_compact_bound hμ hA' hq hinj' hR hS hK hSK
  let H : M × M → ℂ := G ∘ Prod.swap
  have hH : MemLp H 2 ((μ.restrict S).prod (μ.restrict K)) :=
    (hG.separated K S hK hS hSK.symm).comp_measurePreserving Measure.measurePreserving_swap
  have hb (a : Lp ℂ 2 (μ.restrict K)) : ∀ᵐ y ∂μ.restrict S,
      ‖∫ x in K, H (y, x) * a x ∂μ‖ ≤ B * ‖a‖ := by
    let X := TauCeti.extendByZeroRestrict (p := 2) (F := ℂ) ℂ μ hK.measurableSet.nullMeasurableSet
    let F := X a
    obtain ⟨u, Du, hu⟩ := hsolv F (Lp.memLp F)
    have hRF : (R F : M → ℂ) =ᵐ[μ] u := by
      simpa only [Lp.toLp_coeFn] using hR F (Lp.memLp F) u Du hu
    have hXF := TauCeti.coeFn_extendByZeroRestrict ℂ hK.measurableSet.nullMeasurableSet a
    filter_upwards [hbound a, ae_restrict_of_ae hRF,
      ae_restrict_of_ae (hG.transpose F (Lp.memLp F) u Du hu)] with y hy hRy huy
    have he : ∫ x in K, H (y, x) * a x ∂μ = u y := by
      rw [huy, ← integral_indicator hK.measurableSet]
      apply integral_congr_ae
      filter_upwards [hXF] with x hx
      change K.indicator (fun x => H (y, x) * a x) x = G (x, y) * F x
      rw [show F x = K.indicator (⇑a) x from hx]
      by_cases hxK : x ∈ K <;> simp [H, hxK]
    rw [he, ← hRy]
    exact hy
  have hw := weighted_rows_memLp hH (hf.mono_measure Measure.restrict_le_self) hB (row_norm_le hH hB hb)
  have hw' : MemLp (fun z : M × M => f z.2 * G z) 2 ((μ.restrict K).prod (μ.restrict S)) :=
    hw.comp_measurePreserving Measure.measurePreserving_swap
  let T := (univ : Set M) ×ˢ S
  have hT : MeasurableSet T := MeasurableSet.univ.prod hS.measurableSet
  have hwm : MemLp (T.indicator fun z : M × M => f z.2 * G z) 2 ((μ.restrict K).prod μ) := by
    apply (memLp_indicator_iff_restrict hT.nullMeasurableSet).2
    rw [show T = univ ×ˢ S from rfl, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hw'
  refine hwm.ae_eq ?_
  have hm : ∀ᵐ y ∂μ, y ∈ O → f y = 0 := (ae_restrict_iff' hO.measurableSet).1 hfO
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hm] with z hz
  by_cases hy : z.2 ∈ O <;> simp [T, S, hy, hz]

end LocalCalderon.Global.G11
