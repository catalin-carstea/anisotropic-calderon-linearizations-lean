module

public import Proof.LocalCalderon.GlobalL1Interior
public import Proof.LocalCalderon.GlobalT5
import Proof.LocalCalderon.GlobalT1Split

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory
open scoped ContDiff Manifold Topology
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

/-- Prescribe a single interior gradient, using the finite-set evaluation with a singleton. -/
private theorem interior_gradient_evaluation_of_jets (hL1 : InteriorJetEvaluation n M)
    (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q) {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty)
    (hE₀i : closure E₀ ⊆ (J).interior M) {p : M} (hp : p ∈ (J).interior M)
    (d : Fin n → ℂ) :
    ∃ F w : M → ℂ, ContMDiff J Cc ∞ F ∧ tsupport F ⊆ E₀ ∧ ContMDiff J Cc ∞ w ∧
      WeakDirichlet g μ A q w (dform (n := n) w) F ∧ w p = 0 ∧
      ∀ i, pd p w i (extChartAt J p p) = d i := by
  classical
  obtain ⟨F, w, hF, hFE, hw, hW, hj⟩ :=
    hL1 hn hμ hA hq hinj hE₀ hne hE₀i {p} (by simpa using hp) 0 (fun _ => d)
  exact ⟨F, w, hF, hFE, hw, hW, hj p (Finset.mem_singleton_self p)⟩


/-- L1 gives a source with any prescribed first derivative at one interior point. -/
theorem interior_gradient_evaluation
    (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q) {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty)
    (hE₀i : closure E₀ ⊆ (J).interior M) {p : M} (hp : p ∈ (J).interior M)
    (d : Fin n → ℂ) :
    ∃ F w : M → ℂ, ContMDiff J Cc ∞ F ∧ tsupport F ⊆ E₀ ∧ ContMDiff J Cc ∞ w ∧
      WeakDirichlet g μ A q w (dform (n := n) w) F ∧ w p = 0 ∧
      ∀ i, pd p w i (extChartAt J p p) = d i :=
  interior_gradient_evaluation_of_jets interior_jet_evaluation hn hμ hA hq hinj
    hE₀ hne hE₀i hp d

/-- The preferred-chart partial is the manifold differential on a preferred-chart axis. -/
theorem pd_at_base_eq (w : M → ℂ) (hw : ContMDiff J Cc ∞ w) (p : M) (i : Fin n) :
    pd p w i (extChartAt J p p) = mfderiv J Cc w p (basisAt p i) := by
  simp only [mfderiv, hw.mdifferentiableAt (by simp), ↓reduceIte]
  rfl

/-- Take real parts of the prescribed complex jets for the Dirichlet Laplacian. -/
theorem interior_laplace_gradient_evaluation (hL1 : InteriorJetEvaluation n M)
    (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (hb : ((J).boundary M).Nonempty) {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty)
    (hE₀i : closure E₀ ⊆ (J).interior M) {p : M} (hp : p ∈ (J).interior M)
    (d : Fin n → ℝ) :
    ∃ η u : M → ℝ, ContMDiff J Rr ∞ η ∧ tsupport η ⊆ E₀ ∧ LaplaceSol g μ η u ∧
      u p = 0 ∧ ∀ i, (show ℝ from mfderiv J Rr u p (basisAt p i)) = d i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hA := T5.smoothForm_zero (m := m) (M := M)
  have hinj := dirichletInjective_laplace (m + 1) M hμ hb
  obtain ⟨F, w, hF, hFE, hw, hW, hwp, hd⟩ :=
    interior_gradient_evaluation_of_jets hL1 hn hμ hA contMDiff_const hinj hE₀ hne hE₀i hp
      (fun i => (d i : ℂ))
  obtain ⟨v, hv, hv0, hae, -⟩ :=
    smooth_of_weakDirichlet (n := m + 1) (M := M) hμ hA contMDiff_const hF hW
  haveI : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  have heq : w = v := hw.continuous.ae_eq_iff_eq μ hv.continuous |>.1 hae
  have hw0 : EqOn w 0 ((𝓡∂ (m + 1)).boundary M) := by simpa only [heq] using hv0
  refine ⟨fun x => (F x).re, fun x => (w x).re, Complex.reCLM.contDiff.contMDiff.comp hF,
    ?_, ⟨Complex.reCLM.contDiff.contMDiff.comp hw, ?_, ?_⟩, ?_, ?_⟩
  · apply (closure_mono ?_).trans hFE
    intro x hx
    exact fun h => hx (by simp [h])
  · intro x hx
    simp [hw0 hx]
  · intro z hz hz0
    have hzc : ContMDiff (𝓡∂ (m + 1)) Cc ∞ (fun x => (z x : ℂ)) :=
      Complex.ofRealCLM.contDiff.contMDiff.comp hz
    have hweak := hW.2 (fun x => (z x : ℂ)) hzc (fun x hx => by simp [hz0 hx])
    change greenPair g μ 0 (0 : M → ℂ) w (dform w) (fun x => (z x : ℂ)) = _ at hweak
    rw [T5.greenPair_zero_smooth hμ hw (Filter.Eventually.of_forall fun _ => rfl) hz] at hweak
    have hInt : Integrable (fun x => F x * (z x : ℂ)) μ := by
      haveI : IsFiniteMeasure μ := hμ.isFiniteMeasure
      exact (hF.continuous.mul hzc.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hRe := congrArg Complex.re hweak
    change _ = RCLike.re (∫ x, F x * (z x : ℂ) ∂μ) at hRe
    rw [← integral_re hInt] at hRe
    simpa [Complex.mul_re, Complex.mul_im] using hRe
  · simp [hwp]
  · intro i
    rw [LocalCalderon.mfderiv_re_apply (hw.of_le (by simp)), ← pd_at_base_eq w hw p i, hd i,
      Complex.ofReal_re]

end LocalCalderon.Global
