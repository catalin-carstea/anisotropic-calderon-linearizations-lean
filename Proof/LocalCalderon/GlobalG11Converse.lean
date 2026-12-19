module

public import Proof.LocalCalderon.GlobalG11Step2
import Proof.LocalCalderon.GreenB0
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import Proof.LocalCalderon.TransportChart

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

/-- The pushforward of patch differential data, extended by zero off its image. -/
def patchForm (c : CoordPatch n M) (D : E n → E n →L[ℝ] ℂ) : Form n M := by
  classical
  exact fun x =>
    if x ∈ c.φ '' (c.U : Set (E n)) then
      (D (c.ψ x)).comp (mfderiv J Ie c.ψ x)
    else 0

theorem patchForm_pull (c : CoordPatch n M) (D : E n → E n →L[ℝ] ℂ)
    {y : E n} (hy : y ∈ (c.U : Set (E n))) (v : TangentSpace Ie y) :
    patchForm c D (c.φ y) (mfderiv Ie J c.φ y v) = D y v := by
  have himg : c.φ y ∈ c.φ '' (c.U : Set (E n)) := ⟨y, hy, rfl⟩
  have hψ : MDifferentiableAt J Ie c.ψ (c.φ y) :=
    ((c.inv_smooth _ himg).contMDiffAt (c.isOpen_image.mem_nhds himg)).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt Ie J c.φ y :=
    ((c.smooth _ hy).contMDiffAt (c.U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcomp : mfderiv Ie Ie (c.ψ ∘ c.φ) y = ContinuousLinearMap.id ℝ _ := by
    have he : (c.ψ ∘ c.φ) =ᶠ[𝓝 y] id := by
      filter_upwards [c.U.isOpen.mem_nhds hy] with z hz using c.left_inv z hz
    rw [he.mfderiv_eq]; exact mfderiv_id
  rw [mfderiv_comp y hψ hφ] at hcomp
  have hv := DFunLike.congr_fun hcomp v
  simp only [ContinuousLinearMap.comp_apply] at hv
  simp only [patchForm, ite_eq_left himg]
  change D (c.ψ (c.φ y)) (mfderiv J Ie c.ψ (c.φ y) (mfderiv Ie J c.φ y v)) = D y v
  rw [hv, c.left_inv y hy]
  rfl

theorem patchForm_indicator_eq_zero (c : CoordPatch n M) (D : E n → E n →L[ℝ] ℂ)
    (K : Set (E n)) {x : M} (hx : x ∉ c.φ '' K) :
    patchForm c (K.indicator D) x = 0 := by
  by_cases h : x ∈ c.φ '' (c.U : Set (E n))
  · obtain ⟨y, hy, rfl⟩ := h
    have hyK : y ∉ K := fun hyK => hx ⟨y, hyK, rfl⟩
    simp [patchForm, show c.φ y ∈ c.φ '' (c.U : Set (E n)) from ⟨y, hy, rfl⟩,
      c.left_inv y hy, hyK]
    ext v
    rfl
  · simp [patchForm, h]

/-- A weak derivative extends across the edge of an open set when both fields vanish
outside a closed subset of the open set. -/
theorem hasWeakFDerivOn_top_of_closed_support {E' F : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ν : Measure E'} [ν.IsAddHaarMeasure] {U : TopologicalSpace.Opens E'}
    {K : Set E'} (hK : IsClosed K) (hKU : K ⊆ (U : Set E'))
    {u : E' → F} {Du : E' → E' →L[ℝ] F}
    (h : TauCeti.HasWeakFDerivOn ν U u Du)
    (hu : ∀ x ∉ K, u x = 0) (hDu : ∀ x ∉ K, Du x = 0) :
    TauCeti.HasWeakFDerivOn ν ⊤ u Du := by
  apply TauCeti.hasWeakFDerivOn_iff_locally.2
  intro x _
  by_cases hx : x ∈ K
  · exact ⟨U, hKU hx, h⟩
  · let V : TopologicalSpace.Opens E' := ⟨Kᶜ, hK.isOpen_compl⟩
    refine ⟨V, hx, ((TauCeti.hasWeakFDerivOn_zero (μ := ν) (Ω := V)).congr_ae ?_).congr_ae_deriv ?_⟩
    exacts [ae_restrict_of_forall_mem V.isOpen.measurableSet fun y hy => (hu y hy).symm,
      ae_restrict_of_forall_mem V.isOpen.measurableSet fun y hy => (hDu y hy).symm]

theorem zero_trace_chart_of_local {V : Set (E n)} (hV : RelOpen V)
    {w : E n → ℂ} {d : Fin n → E n → ℂ}
    (hLw : LocalL2 V w) (hLd : ∀ i, LocalL2 V (d i))
    (h : ∀ y ∈ V, ∃ r > 0, ∀ i,
      TauCeti.HasWeakLineDerivOn volume
        ⟨_root_.Metric.ball y r, _root_.Metric.isOpen_ball⟩ (V.indicator w) (V.indicator (d i)) (axis i)) :
    LocalL2 V w ∧ (∀ i, WeakPartial V i w (d i)) ∧ ByParts V 0 w (d 0) := by
  have hb : ∀ i, ByParts V i w (d i) := fun i =>
    byParts_of_local hV fun y hy => by
      obtain ⟨r, hr, hweak⟩ := h y hy
      exact ⟨r, hr, hweak i⟩
  exact ⟨hLw, fun i => weakPartial_of_byParts hV hLw (hLd i) (hb i), hb 0⟩

theorem compact_jet_memLp {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (c : CoordPatch n M) {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ}
    {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hH : H2Loc c.U u Du D2u) (huc : HasCompactSupport u)
    (hs : tsupport u ⊆ (c.U : Set (E n))) :
    MemLp (Fsrc g c ((patchOp c g A q).jet u ((tsupport u).indicator Du)
      ((tsupport u).indicator D2u))) 2 μ := by
  obtain ⟨_, _, hz, hL2⟩ := Thm21.GK0.jet_trunc (patchOp_admissible hμ c hA hq) hH huc hs
  have hsub : Function.support ((patchOp c g A q).jet u ((tsupport u).indicator Du)
      ((tsupport u).indicator D2u)) ⊆ tsupport u :=
    fun x hx => by_contra fun hn => hx (hz x hn)
  exact Fsrc_memLp hμ c hL2 (HasCompactSupport.intro huc hz)
    ((closure_minimal hsub (isClosed_tsupport u)).trans hs)

end LocalCalderon.Global.G11
