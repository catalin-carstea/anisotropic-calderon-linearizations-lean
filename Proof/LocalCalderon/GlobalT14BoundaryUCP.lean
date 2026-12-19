module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalPatchG5Ucp
import Proof.LocalCalderon.GlobalPatchG5Adm
import Proof.LocalCalderon.GlobalPatchG3IbpMag
import Proof.LocalCalderon.TransportGhost
import Proof.LocalCalderon.WeakGreenHalf
import Proof.LocalCalderon.GlobalN1C1
import TauCeti.Analysis.Matrix.PosDef
public import Proof.LocalCalderon.GlobalT14BoundaryTests
public import Proof.LocalCalderon.GlobalT14WeakPairing
import Proof.LocalCalderon.GlobalG11G8Transport
import Proof.LocalCalderon.GlobalPatchTopology
import Proof.LocalCalderon.GlobalPatchG5
import Proof.LocalCalderon.GlobalG2
import Mathlib

public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]

/-- Zero Cauchy data on a half-neighborhood give a vanishing solution there.
The coefficient matrix is a smooth positive extension to both sides of the face. -/
theorem ucp_half_from_open_zero {O : Opens (E n)} (hc : IsConnected (O : Set (E n)))
    {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : SmoothElliptic O g)
    {w : E n → ℂ} {D : Fin n → E n → ℂ}
    (hw : LocalL2 ((O : Set (E n)) ∩ range (𝓡∂ n)) w)
    (hD : ∀ i, WeakPartial ((O : Set (E n)) ∩ range (𝓡∂ n)) i w (D i))
    (hzero : ByParts ((O : Set (E n)) ∩ range (𝓡∂ n)) 0 w (D 0))
    (hflux : ∀ ψ : E n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
      (∫ x in (O : Set (E n)) ∩ range (𝓡∂ n),
        ∑ j, ∑ k, ((Dg g x j k : ℝ) : ℂ) * D j x * fderiv ℝ ψ x (axis k)) = 0)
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
  have hA (i : Fin n) : ContDiffOn ℝ ∞ (fun _ : E n => (0 : ℂ)) O := contDiffOn_const
  have hq : LInfLoc O (0 : E n → ℂ) := fun K hKO hK => MemLp.zero
  have he : (S.indicator w) =ᵐ[volume.restrict (O : Set (E n))] 0 := by
    refine GP.ucp_op O hc _ (GP.magOp_admissible O.isOpen hg hA hq)
      _ hL2 ?_ V hV hVne hVO hVzero
    intro ψ hψ hψc hψO
    have hzloc : LocallyIntegrableOn (fun x => (0 : ℂ) * S.indicator w x) O volume := by
      simpa only [zero_mul] using (locallyIntegrableOn_zero : LocallyIntegrableOn (0 : E n → ℂ) O volume)
    change (∫ x, S.indicator w x * (Thm21.magOp g (fun _ _ => 0) (fun _ => 0)).appT ψ x) = 0
    rw [GP.ibp_magOp O hg hA hWeak hLoc hzloc hψ hψc hψO]
    have heq : (fun x => ∑ j, ∑ k, ((Dg g x j k : ℝ) : ℂ) *
        S.indicator (D j) x * fderiv ℝ ψ x (axis k)) =
        S.indicator (fun x => ∑ j, ∑ k, ((Dg g x j k : ℝ) : ℂ) *
          D j x * fderiv ℝ ψ x (axis k)) := by
      funext x
      by_cases hx : x ∈ S <;> simp [hx]
    simp only [mul_zero, zero_mul, add_zero, sub_zero]
    rw [heq, integral_indicator hSm]
    exact hflux ψ hψ hψc hψO
  filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
    ae_restrict_mem hSm] with x hx hxS
  exact (indicator_of_mem (show x ∈ S from hxS) w).symm.trans hx

/-- Zero Cauchy data on a half-neighborhood give a vanishing solution there.
The coefficient matrix is a smooth positive extension to both sides of the face. -/
theorem boundary_ucp_half {O : Opens (E n)} (hc : IsConnected (O : Set (E n)))
    (hneg : ((O : Set (E n)) ∩ {y | y 0 < 0}).Nonempty)
    {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : SmoothElliptic O g)
    {w : E n → ℂ} {D : Fin n → E n → ℂ}
    (hw : LocalL2 ((O : Set (E n)) ∩ range (𝓡∂ n)) w)
    (hD : ∀ i, WeakPartial ((O : Set (E n)) ∩ range (𝓡∂ n)) i w (D i))
    (hzero : ByParts ((O : Set (E n)) ∩ range (𝓡∂ n)) 0 w (D 0))
    (hflux : ∀ ψ : E n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
      (∫ x in (O : Set (E n)) ∩ range (𝓡∂ n),
        ∑ j, ∑ k, ((Dg g x j k : ℝ) : ℂ) * D j x * fderiv ℝ ψ x (axis k)) = 0) :
    w =ᵐ[volume.restrict ((O : Set (E n)) ∩ range (𝓡∂ n))] 0 := by
  let V := (O : Set (E n)) ∩ {y | y 0 < 0}
  have hV : IsOpen V := O.isOpen.inter isOpen_lt_zero
  refine ucp_half_from_open_zero hc hg hw hD hzero hflux hV hneg inter_subset_left ?_
  filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
  exact indicator_of_notMem (fun (h : x ∈ (O : Set (E n)) ∩ range (𝓡∂ n)) =>
    (not_le_of_gt hx.2) (mem_range_iff.mp h.2)) _

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

/-- Extend the metric coefficients smoothly and positively to an ambient ball about
a point of the closed half space. -/
theorem exists_elliptic_ball_extension (g : Metric n M) (p : M)
    {y₀ : E n} (hy₀ : y₀ ∈ range (𝓡∂ n)) {r : ℝ} (hr : 0 < r)
    (hsub : _root_.Metric.ball y₀ r ∩ range (𝓡∂ n) ⊆ (extChartAt (𝓡∂ n) p).target) :
    ∃ ρ > 0, ρ ≤ r ∧ ∃ G : E n → Matrix (Fin n) (Fin n) ℝ,
      SmoothElliptic (_root_.Metric.ball y₀ ρ) G ∧
      EqOn G (coeff g p) (_root_.Metric.ball y₀ ρ ∩ range (𝓡∂ n)) := by
  obtain ⟨G, hGs, hGsym, hG⟩ := LocalCalderon.GlobalN1.C1.exists_coeff_ext g p hr hsub
  have hGt : ∀ y, G y ∈ selfAdjoint (Matrix (Fin n) (Fin n) ℝ) := by
    intro y
    change (G y).conjTranspose = G y
    ext i j
    exact hGsym y j i
  let F (y : E n) : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) := ⟨G y, hGt y⟩
  have hFc : Continuous F :=
    (continuous_matrix fun i j => (hGs i j).continuous).subtype_mk _
  have hyB : y₀ ∈ _root_.Metric.ball y₀ (r / 4) ∩ range (𝓡∂ n) :=
    ⟨_root_.Metric.mem_ball_self (by positivity), hy₀⟩
  let P : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) := {A | (A : Matrix (Fin n) (Fin n) ℝ).PosDef}
  have hbase : F y₀ ∈ P := by
    change (G y₀).PosDef
    rw [hG y₀ hyB]
    exact coeff_posDef g p (hsub ⟨_root_.Metric.mem_ball_self hr, hy₀⟩)
  have ho : IsOpen (_root_.Metric.ball y₀ (r / 4) ∩ F ⁻¹' P) :=
    _root_.Metric.isOpen_ball.inter (Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hFc)
  obtain ⟨ρ, hρ, hρB⟩ := _root_.Metric.isOpen_iff.1 ho y₀ ⟨hyB.1, hbase⟩
  let ε := min ρ (r / 4)
  have hε : 0 < ε := lt_min hρ (by positivity)
  refine ⟨ε, hε, (min_le_right _ _).trans (by linarith), G,
    ⟨fun i j => (hGs i j).contDiffOn, fun y hy => (hρB (_root_.Metric.ball_subset_ball
      (min_le_left _ _) hy)).2⟩, ?_⟩
  intro y hy
  exact hG y ⟨_root_.Metric.ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩

theorem ByParts.restrict_half {O : Set (E n)} (_hO : IsOpen O)
    {S : Set (E n)} (hSm : MeasurableSet S) (hsub : O ∩ range (𝓡∂ n) ⊆ S)
    (hSH : S ⊆ range (𝓡∂ n)) {i : Fin n} {f D : E n → ℂ}
    (h : ByParts S i f D) : ByParts (O ∩ range (𝓡∂ n)) i f D := by
  intro φ hφ hφc hφs
  have he := h φ hφ hφc (hφs.trans hsub)
  have hz (y : E n) (hy : y ∈ S \ (O ∩ range (𝓡∂ n))) : y ∉ tsupport φ :=
    fun hyφ => hy.2 (hφs ⟨hyφ, hSH hy.1⟩)
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSm hsub (fun y hy => by
      have h0 : fderiv ℝ φ y = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.mp (hz y hy)).fderiv_eq]
        exact congrFun (fderiv_const (𝕜 := ℝ) (E := E n) (0 : ℝ)) y
      simp [partialD, h0]),
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSm hsub (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (hz y hy), zero_smul])]
  exact he

section Manifold
variable {m : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]
  [T2Space N] [MeasurableSpace N] [BorelSpace N]

local notation "J" => 𝓡∂ (m + 1)

theorem boundary_zero_seed {g : Metric (m + 1) N} {μ : Measure N} (hμ : MetricVolume g μ)
    {Γ : Set N} (hΓ : Patch (m + 1) Γ) {w : N → ℂ} {Dw : Form (m + 1) N}
    (hw : ∀ p, LocalL2 (extChartAt J p).target (w ∘ (extChartAt J p).symm) ∧
      ∀ i, WeakPartial (extChartAt J p).target i (w ∘ (extChartAt J p).symm)
        (fun y => Dw ((extChartAt J p).symm y) (frame p y i)))
    (hb : ∀ p, ByParts (observedChart (m := m) p Γ) 0 (w ∘ (extChartAt J p).symm)
      (fun y => Dw ((extChartAt J p).symm y) (frame p y 0)))
    (hflux : ∀ v, TestTrace (m + 1) Γ v → greenPair g μ 0 0 w Dw v = 0) :
    ∃ V : Set N, IsOpen V ∧ V.Nonempty ∧ V ⊆ (J).interior N ∧
      w =ᵐ[μ.restrict V] 0 := by
  obtain ⟨p, hp⟩ := hΓ.1
  let e := extChartAt J p
  let y₀ := e p
  have hpS : p ∈ e.source := mem_extChartAt_source p
  have hpT : y₀ ∈ e.target := e.map_source hpS
  have hy₀ : y₀ ∈ range J := extChartAt_target_subset_range p hpT
  have hobs : y₀ ∈ observedChart (m := m) p Γ := Or.inr ⟨hpT, by change e.symm (e p) ∈ Γ; rwa [e.left_inv hpS]⟩
  obtain ⟨O, hOo, he⟩ := observedChart_relOpen p hΓ
  have hyO : y₀ ∈ O := (he ▸ hobs).1
  obtain ⟨r, hr, hrO⟩ := _root_.Metric.isOpen_iff.1 hOo y₀ hyO
  have hrS : _root_.Metric.ball y₀ r ∩ range J ⊆ observedChart (m := m) p Γ := by
    rw [he]
    exact inter_subset_inter_left _ hrO
  obtain ⟨ρ, hρ, hρr, G, hGs, hGe⟩ :=
    exists_elliptic_ball_extension g p hy₀ hr (hrS.trans (observedChart_subset (m := m) p Γ))
  let B : Opens (E (m + 1)) := ⟨_root_.Metric.ball y₀ ρ, _root_.Metric.isOpen_ball⟩
  let S := (B : Set (E (m + 1))) ∩ range J
  have hS : S ⊆ observedChart (m := m) p Γ :=
    (inter_subset_inter_left _ (_root_.Metric.ball_subset_ball hρr)).trans hrS
  have hST := hS.trans (observedChart_subset (m := m) p Γ)
  have hy₀0 : y₀ 0 = 0 := by
    have hnn := mem_range_iff.mp hy₀
    refine le_antisymm (le_of_not_gt fun hpos => ?_) hnn
    have hI := (T1Div.mem_interior_iff_pos (T1Div.relOpen_target (m := m) p)).2 ⟨hpT, hpos⟩
    have hi := (T1Form.isInteriorPoint_iff_chart p hpS).2 hI
    have hn := hΓ.2.1 hp
    rw [← ModelWithCorners.compl_interior] at hn
    exact hn hi
  have hAxis : ‖(axis (0 : Fin (m + 1)) : E (m + 1))‖ = 1 := by
    exact G8.norm_axis0
  have hbelow : ((B : Set (E (m + 1))) ∩ {y | y 0 < 0}).Nonempty := by
    refine ⟨y₀ + (-(ρ / 2)) • (axis 0 : E (m + 1)), ?_, ?_⟩
    · change dist (y₀ + (-(ρ / 2)) • (axis 0 : E (m + 1))) y₀ < ρ
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hAxis, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity)]
      linarith
    · change (y₀ + (-(ρ / 2)) • (axis 0 : E (m + 1))) 0 < 0
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axis, hy₀0, hρ]
  have hZ := boundary_ucp_half (O := B) ((convex_ball y₀ ρ).isConnected
      ⟨y₀, _root_.Metric.mem_ball_self hρ⟩) hbelow hGs
    (T1Div.localL2_mono (hw p).1 hST)
    (fun i => ⟨T1Div.localL2_mono ((hw p).2 i).1 hST,
      ((hw p).2 i).2.mono (interior_mono hST)⟩)
    (ByParts.restrict_half B.isOpen (observedChart_relOpen p hΓ).measurableSet hS
      ((observedChart_subset (m := m) p Γ).trans (extChartAt_target_subset_range p)) (hb p))
    (fun φ hφ hφc hφB => by
      refine (setIntegral_congr_fun (B.isOpen.measurableSet.inter isClosed_range_J.measurableSet)
        (fun y hy => by unfold Dg Jg; rw [show G y = coeff g p y from hGe hy] : _)).trans ?_
      exact chart_flux_of_supported hμ p w Dw B.isOpen hS hflux hφ hφc hφB)
  let V := e.source ∩ e ⁻¹' (B : Set (E (m + 1))) ∩ (J).interior N
  have hV : IsOpen V :=
    (((continuousOn_extChartAt (I := J) p).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := J) p) B.isOpen).inter ((J).isOpen_interior (n := ∞) (by simp)))
  have hVS : V ⊆ e.source := inter_subset_left.trans inter_subset_left
  have hVne : V.Nonempty := by
    let y := y₀ + (ρ / 2) • (axis 0 : E (m + 1))
    have hyB : y ∈ (B : Set (E (m + 1))) := by
      change dist (y₀ + (ρ / 2) • (axis 0 : E (m + 1))) y₀ < ρ
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hAxis, mul_one, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    have hyP : 0 < y 0 := by simp [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axis, hy₀0, hρ]
    have hyT := hST ⟨hyB, mem_range_iff.2 hyP.le⟩
    have hxs := e.map_target hyT
    refine ⟨e.symm y, ⟨⟨hxs, ?_⟩, ?_⟩⟩
    · show e (e.symm y) ∈ (B : Set (E (m + 1)))
      rwa [e.right_inv hyT]
    · apply (T1Form.isInteriorPoint_iff_chart p hxs).2
      rw [e.right_inv hyT]
      exact (T1Div.mem_interior_iff_pos (T1Div.relOpen_target (m := m) p)).2 ⟨hyT, hyP⟩
  refine ⟨V, hV, hVne, inter_subset_right, ?_⟩
  have hA : ∀ᵐ y ∂volume.restrict e.target, e.symm y ∈ V → w (e.symm y) = 0 := by
    have ha := ae_imp_of_ae_restrict hZ
    filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem (measurableSet_extChartAt_target p)] with y hy hyT hyV
    exact hy ⟨by simpa only [mem_preimage, e.right_inv hyT] using hyV.1.2,
      extChartAt_target_subset_range p hyT⟩
  have ha := (hμ.ae_iff_chart p (fun x => x ∈ V → w x = 0)).2 hA
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hVS ha, ae_restrict_mem hV.measurableSet] with x h hx
  exact h hx

variable [CompactSpace N] [ConnectedSpace N]

/-- Continue the boundary seed through connected interior coordinate balls. -/
theorem boundary_ucp_h1 {g : Metric (m + 1) N} {μ : Measure N} (hμ : MetricVolume g μ)
    {Γ : Set N} (hΓ : Patch (m + 1) Γ) {w : N → ℂ} {Dw : Form (m + 1) N}
    (hw : ∀ p, LocalL2 (extChartAt J p).target (w ∘ (extChartAt J p).symm) ∧
      ∀ i, WeakPartial (extChartAt J p).target i (w ∘ (extChartAt J p).symm)
        (fun y => Dw ((extChartAt J p).symm y) (frame p y i)))
    (hb : ∀ p, ByParts (observedChart (m := m) p Γ) 0 (w ∘ (extChartAt J p).symm)
      (fun y => Dw ((extChartAt J p).symm y) (frame p y 0)))
    (hflux : ∀ v, TestTrace (m + 1) Γ v → greenPair g μ 0 0 w Dw v = 0) :
    w =ᵐ[μ] 0 := by
  have : SecondCountableTopology (EuclideanHalfSpace (m + 1)) := by
    unfold EuclideanHalfSpace
    infer_instance
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (m + 1)) N
  obtain ⟨V₀, hV₀, ⟨x₀, hx₀⟩, hV₀I, h₀⟩ := boundary_zero_seed hμ hΓ hw hb hflux
  let Z : Set N := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ w =ᵐ[μ.restrict U] 0}
  have hZo : IsOpen Z := isOpen_iff_forall_mem_open.2 fun x ⟨U, hUo, hx, hU⟩ =>
    ⟨U, fun y hy => ⟨U, hUo, hy, hU⟩, hUo, hx⟩
  have hZ : w =ᵐ[μ.restrict Z] 0 := GP.ae_zero_of_local (fun _ hx => hx)
  have hI : (J).interior N ⊆ Z := by
    refine (isConnected_interior (m + 1) N).isPreconnected.subset_of_closure_inter_subset hZo
      ⟨x₀, hV₀I hx₀, ⟨V₀, hV₀, hx₀, h₀⟩⟩ ?_
    rintro p ⟨hpZ, hpI⟩
    let e := extChartAt J p
    let y₀ := e p
    have hpS : p ∈ e.source := mem_extChartAt_source p
    have hy₀ : y₀ ∈ interior e.target := (T1Form.isInteriorPoint_iff_chart p hpS).1 hpI
    obtain ⟨r, hr, hrT⟩ := _root_.Metric.isOpen_iff.1 isOpen_interior y₀ hy₀
    let B : Opens (E (m + 1)) := ⟨_root_.Metric.ball y₀ r, _root_.Metric.isOpen_ball⟩
    let U := e.source ∩ e ⁻¹' (B : Set (E (m + 1)))
    have hUo : IsOpen U := (continuousOn_extChartAt (I := J) p).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := J) p) B.isOpen
    have hpU : p ∈ U := ⟨hpS, _root_.Metric.mem_ball_self hr⟩
    obtain ⟨x, hxU, hxZ⟩ := mem_closure_iff.1 hpZ U hUo hpU
    let V := (B : Set (E (m + 1))) ∩ e.symm ⁻¹' Z
    have hBT : (B : Set (E (m + 1))) ⊆ e.target := hrT.trans interior_subset
    have hVo : IsOpen V := ((continuousOn_extChartAt_symm (I := J) p).mono hBT).isOpen_inter_preimage
      B.isOpen hZo
    have hVne : V.Nonempty := ⟨e x, hxU.2, by simpa only [mem_preimage, e.left_inv hxU.1] using hxZ⟩
    have hBR := hBT.trans (extChartAt_target_subset_range p)
    let S := (B : Set (E (m + 1))) ∩ range J
    have hS : S ⊆ observedChart (m := m) p Γ := inter_subset_left.trans
      (hrT.trans subset_union_left)
    have hST : S ⊆ e.target := inter_subset_left.trans hBT
    have hV0 : S.indicator (w ∘ e.symm) =ᵐ[volume.restrict V] 0 := by
      have ha := (hμ.ae_iff_chart p (fun x => x ∈ Z → w x = 0)).1
        (ae_restrict_of_ae (ae_imp_of_ae_restrict hZ))
      have hVT : V ⊆ e.target := inter_subset_left.trans hBT
      filter_upwards [ha.filter_mono (ae_mono (Measure.restrict_mono hVT le_rfl)),
        ae_restrict_mem hVo.measurableSet] with y h hy
      rw [indicator_of_mem (show y ∈ S from ⟨hy.1, hBR hy.1⟩)]
      exact h hy.2
    have hB0 := ucp_half_from_open_zero (O := B) ((convex_ball y₀ r).isConnected
        ⟨y₀, _root_.Metric.mem_ball_self hr⟩)
      (g := coeff g p)
      ⟨fun i j => (coeff_contDiffOn g p i j).mono hBT, fun y hy => coeff_posDef g p (hBT hy)⟩
      (T1Div.localL2_mono (hw p).1 hST)
      (fun i => ⟨T1Div.localL2_mono ((hw p).2 i).1 hST,
        ((hw p).2 i).2.mono (interior_mono hST)⟩)
      (ByParts.restrict_half B.isOpen (observedChart_relOpen p hΓ).measurableSet hS
        ((observedChart_subset (m := m) p Γ).trans (extChartAt_target_subset_range p)) (hb p))
      (fun φ hφ hφc hφs => chart_flux_of_supported hμ p w Dw B.isOpen hS hflux hφ hφc hφs)
      hVo hVne inter_subset_left hV0
    have hA : ∀ᵐ y ∂volume.restrict e.target, e.symm y ∈ U → w (e.symm y) = 0 := by
      have ha := ae_imp_of_ae_restrict hB0
      filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem (measurableSet_extChartAt_target p)]
        with y hy hyT hyU
      exact hy ⟨by simpa only [mem_preimage, e.right_inv hyT] using hyU.2,
        extChartAt_target_subset_range p hyT⟩
    have ha := (hμ.ae_iff_chart p (fun x => x ∈ U → w x = 0)).2 hA
    refine ⟨U, hUo, hpU, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left ha,
      ae_restrict_mem hUo.measurableSet] with x he hx
    exact he hx
  have hai : ∀ᵐ x ∂μ, x ∈ (J).interior N := by
    have ha := (measure_eq_zero_iff_ae_notMem (μ := μ)).1 (G2.boundary_null hμ)
    simpa only [← ModelWithCorners.compl_interior, mem_compl_iff, not_not] using ha
  filter_upwards [hai, ae_imp_of_ae_restrict hZ] with x hx h
  exact h (hI hx)

end Manifold

end LocalCalderon.Global
