module

public import Proof.LocalCalderon.GlobalT12RegularInChart
public import Proof.LocalCalderon.GlobalT12ManifoldChart
import Proof.LocalCalderon.GlobalT12ChartMetric
import Proof.LocalCalderon.GlobalCapExt
import Proof.LocalCalderon.GlobalG9Glue
import Proof.LocalCalderon.GlobalG10aGlobal
import Proof.LocalCalderon.CollarD1Tools
import Proof.LocalCalderon.GlobalT1FormB4
import Proof.LocalCalderon.GlobalT1FormTrans
import Proof.LocalCalderon.GlobalT1DivXuH1
import Proof.LocalCalderon.Volume
import Mathlib

/-! # T12: square integrability near each boundary point in an actual manifold chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter Set MeasureTheory TopologicalSpace Matrix
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
open LocalCalderon.Global.Cap
open LocalCalderon.Thm21.Geom.Construct

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "n" => m + 1
local notation "J" => 𝓡∂ (m + 1)
local notation "K" => 𝓘(ℝ, E (m + 1))
local notation "Rr" => 𝓘(ℝ, ℝ)
local notation "Tg" => TangentSpace (𝓡∂ (m + 1))

def directionAction (t : M → ℝ) (X : ∀ x : M, Tg x) (x : M) : ℝ :=
  mfderiv J Rr t x (X x)

private theorem defining_read_fderiv_component {t : M → ℝ}
    (X : ∀ x : M, Tg x) (p : M) {y : E n} (hy : y ∈ interior (extChartAt J p).target) :
    fderiv ℝ (t ∘ (extChartAt J p).symm) y
      (WithLp.toLp 2 (fun i => components X p i y)) =
      directionAction t X ((extChartAt J p).symm y) := by
  have h := T1Div.xu_eq_dr p (interior_subset hy) t X
  change T1Div.xu (t ∘ (extChartAt J p).symm) (components X p) y = directionAction t X _ at h
  refine Eq.trans ?_ h
  rw [clm_exp]
  unfold T1Div.xu T1Div.psi
  refine Finset.sum_congr rfl fun i _ => ?_
  have hyt :=
    (mem_interior_iff_mem_nhds.1 (T1Form.interior_target_subset p hy) : range J ∈ 𝓝 y)
  rw [fderivWithin_of_mem_nhds hyt]
  exact mul_comm _ _

/-- In any preferred chart containing the chosen boundary point, the actual weak Lie jet
extends in square integrability up to the boundary near that point. -/
theorem exists_localL2_field_jet_at_boundary (g : Metric n M) (k : Tensor n M) (hk : SymmetricL2 k)
    {t : M → ℝ} (ht : ContMDiff J Rr ∞ t) (htzero : EqOn t 0 ((J).boundary M))
    (htpos : ∀ x ∈ (J).interior M, 0 < t x)
    {X : ∀ x : M, Tg x} {Dt : Form n M}
    (hXt : H1Zero (fun x => (directionAction t X x : ℂ)) Dt)
    (p : M) {x : M} (hx : x ∈ (J).boundary M) (hxs : x ∈ (extChartAt J p).source)
    (hxD : mfderiv J Rr t x ≠ 0) {D : Fin n → Fin n → E n → ℝ}
    (hV : ∀ a, LocalL2 (interior (extChartAt J p).target) (components X p a))
    (hD : ∀ i a, WeakPartial (interior (extChartAt J p).target) i (components X p a) (D i a))
    (hLie : ∀ᵐ y ∂volume.restrict (interior (extChartAt J p).target), ∀ i j,
      tensorCoeff k p i j y = ∑ a,
        (components X p a y * partialD a (fun z => coeff g p z i j) y +
          coeff g p y a j * D i a y + coeff g p y i a * D j a y)) :
    let e := extChartAt J p
    ∃ O : Set (E n), IsOpen O ∧ e x ∈ O ∧
      (∀ a, LocalL2 (O ∩ e.target) (components X p a)) ∧
      ∀ i a, LocalL2 (O ∩ e.target) (D i a) := by
  let e := extChartAt J p
  let a := e x
  let K₀ : E n → Matrix (Fin n) (Fin n) ℝ := fun y i j => tensorCoeff k p i j y
  have haE : a ∈ e.target := e.map_source hxs
  have haJ : a ∈ range J := extChartAt_target_subset_range p haE
  have ha₀ : a 0 = 0 := G10a.frontier_range_zero (G2.extChart_boundary_mem_frontier p hxs hx)
  obtain ⟨r, Ψ, Φ, hr, hΨ, hΦopen, hΦ, hleft, hface, hhalf, hpos, hneg, hflow⟩ :=
    exists_manifold_defining_flow_chart_at g ht htzero htpos p hxs hx hxD
  obtain ⟨F, H, Ω₁, U₁, hF, hH, hΩ₁, hU₁, haΩ₁, hΩ₁r, _, hFΨ, _, hFmap, hHmap,
    hHF, hFH, hFdet, hHdet⟩ :=
    exists_globalized_local_inverse Metric.isOpen_ball (Metric.mem_ball_self hr)
      hΨ hΦopen hΦ hleft
  have hFa : F a = a := (hFΨ haΩ₁).trans (hface a ha₀)
  have haU₁ : a ∈ U₁ := hFa ▸ hFmap haΩ₁
  have hHa : H a = a := by
    have hh := hHF a haΩ₁
    rwa [hFa] at hh
  obtain ⟨O, hO, hOT⟩ := T1Div.relOpen_target (m := m) p
  have haO : a ∈ O := (hOT ▸ haE).1
  have hGc : ContDiffOn ℝ ∞ (coeff g p) (O ∩ range J) :=
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => (coeff_contDiffOn g p i j).mono hOT.ge
  obtain ⟨G, rG, hrG, hGO, hG, hGA⟩ := exists_contDiff_extension_halfSpace hGc (hO.mem_nhds haO)
  let B₀ := Metric.ball a rG
  let T₀ := B₀ ∩ range J
  have hT₀ : RelOpen T₀ := ⟨B₀, Metric.isOpen_ball, rfl⟩
  have hT₀T : T₀ ⊆ e.target := by
    rw [hOT]
    exact inter_subset_inter_left _ hGO
  have hGsm (i j : Fin n) : ContDiff ℝ ∞ (fun x => G x i j) := contDiff_pi.1 (contDiff_pi.1 hG i) j
  have hGa : (G (F a)).PosDef := by
    rw [hFa, hGA ⟨Metric.mem_ball_self hrG, haJ⟩]
    exact coeff_posDef g p haE
  have hdet₀ := (pullChartMatrix_posDef hGa (hFdet a haΩ₁)).det_pos.ne'
  let Ω := Ω₁ ∩ (F ⁻¹' B₀ ∩ {y | Matrix.det (pullChartMatrix F G y) ≠ 0})
  let U := U₁ ∩ H ⁻¹' Ω
  have hdetC : Continuous (fun y => Matrix.det (pullChartMatrix F G y)) :=
    (contDiffOn_univ.1
      (contDiffOn_det (fun i j => (pullChartMatrix_contDiff hF hGsm i j).contDiffOn))).continuous
  have hΩ : IsOpen Ω := hΩ₁.inter ((Metric.isOpen_ball.preimage hF.continuous).inter
    (isOpen_ne_fun hdetC continuous_const))
  have haΩ : a ∈ Ω := ⟨haΩ₁, by change F a ∈ B₀; rw [hFa]; exact Metric.mem_ball_self hrG, hdet₀⟩
  have hU : IsOpen U := hU₁.inter (hΩ.preimage hH.continuous)
  have haU : a ∈ U := ⟨haU₁, by change H a ∈ Ω; rwa [hHa]⟩
  have hFmap' : MapsTo F Ω U := fun y hy =>
    ⟨hFmap hy.1, by change H (F y) ∈ Ω; rwa [hHF y hy.1]⟩
  have hHmap' : MapsTo H U Ω := fun _ hy => hy.2
  have hFhalf : MapsTo F (Ω ∩ range J) T₀ := by
    intro y hy
    refine ⟨hy.1.2.1, mem_range_iff.2 ?_⟩
    rcases eq_or_lt_of_le (mem_range_iff.mp hy.2) with h0 | hgt
    · rw [hFΨ hy.1.1, hface y h0.symm, h0]
    · have h := hpos y (hΩ₁r hy.1.1) hgt
      rw [interior_relOpen_eq_pos (T1Div.relOpen_target p)] at h
      rw [hFΨ hy.1.1]
      exact h.2.le
  have hside (y : E n) (hy : y ∈ Ω) : 0 < F y 0 ↔ 0 < y 0 := by
    constructor
    · intro hyF
      rcases lt_trichotomy (y 0) 0 with hlt | h0 | hgt
      · rw [hFΨ hy.1] at hyF
        exact False.elim ((not_lt_of_ge (le_of_lt (hneg y (hΩ₁r hy.1) hlt))) hyF)
      · rw [hFΨ hy.1, hface y h0, h0] at hyF
        exact False.elim ((lt_irrefl _) hyF)
      · exact hgt
    · intro hgt
      have hi := hpos y (hΩ₁r hy.1) hgt
      rw [interior_relOpen_eq_pos (T1Div.relOpen_target p)] at hi
      rw [hFΨ hy.1]
      exact hi.2
  have hhalf' (y : E n) (hy : y ∈ Ω) : 0 ≤ F y 0 ↔ 0 ≤ y 0 := by
    constructor
    · intro h
      by_contra! hn
      rw [hFΨ hy.1] at h
      exact (not_le_of_gt (hneg y (hΩ₁r hy.1) hn)) h
    · intro h
      exact mem_range_iff.mp (hFhalf ⟨hy, mem_range_iff.2 h⟩).2
  have hSym (y : E n) (hy : y ∈ Ω ∩ positiveSide n) (i j : Fin n) :
      pullChartMatrix F G y i j = pullChartMatrix F G y j i := by
    have hyy : y ∈ Ω ∩ range J := ⟨hy.1, mem_range_iff.2 hy.2.le⟩
    have hh := hFhalf hyy
    apply pullChartMatrix_symm
    intro i j
    have hm := (coeff_posDef g p (hT₀T hh)).1
    have he := congrFun (congrFun hm j) i
    rw [hGA hh]
    simpa only [Matrix.conjTranspose_apply, star_trivial] using he
  have hOrth (y : E n) (hy : y ∈ Ω ∩ positiveSide n) (i : Fin n) (hi : i ≠ 0) :
      pullChartMatrix F G y i 0 = 0 := by
    have hyJ : y ∈ range J := mem_range_iff.2 hy.2.le
    have hEq : F =ᶠ[𝓝 y] Ψ := by
      filter_upwards [hΩ₁.mem_nhds hy.1.1] with z hz
      exact hFΨ hz
    have hD := hEq.fderiv_eq (𝕜 := ℝ)
    rw [pullChartMatrix, hGA (hFhalf ⟨hy.1, hyJ⟩), hFΨ hy.1.1, hD,
      ← metricDot_eq_chartBilinear (coeff g p (Ψ y))]
    exact (hflow y ⟨hΩ₁r hy.1.1, hyJ⟩).2 i hi
  have hLie' : ∀ᵐ y ∂volume.restrict (interior T₀), ∀ i j,
      K₀ y i j = ∑ a, (components X p a y * partialD a (fun z => G z i j) y +
        G y a j * D i a y + G y i a * D j a y) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (interior_mono hT₀T) hLie,
      ae_restrict_mem isOpen_interior.measurableSet] with y hL hy i j
    have hw (i j : Fin n) : G y i j = coeff g p y i j :=
      congrFun (congrFun (hGA (interior_subset hy)) i) j
    have hd (a i j : Fin n) :
        partialD a (fun z => G z i j) y = partialD a (fun z => coeff g p z i j) y := by
      have heq : (fun z => G z i j) =ᶠ[𝓝 y] fun z => coeff g p z i j := by
        filter_upwards [isOpen_interior.mem_nhds hy] with z hz
        exact congrFun (congrFun (hGA (interior_subset hz)) i) j
      exact congrArg (fun L : E n →L[ℝ] ℝ => L (axis a)) heq.fderiv_eq
    simpa only [K₀, hw, hd] using hL i j
  let w : E n → ℝ := directionAction t X ∘ e.symm
  let Dw (i : Fin n) (y : E n) := (Dt (e.symm y) (frame p y i)).re
  have hDw₀ (i : Fin n) : WeakPartial e.target i w (Dw i) := by
    exact weakPartial_re ((hXt p).2.1 i)
  have hDwT (i : Fin n) : WeakPartial T₀ i w (Dw i) := T1Div.weakPartial_mono hT₀T hT₀ (hDw₀ i)
  have hheight (y : E n) (hy : y ∈ Ω ∩ positiveSide n) :
      pullChartField F (components X p) 0 y = w (F y) := by
    have hyE : F y ∈ interior e.target := by
      rw [hFΨ hy.1.1]
      exact hpos y (hΩ₁r hy.1.1) hy.2
    have hΩP : IsOpen (Ω ∩ positiveSide n) :=
      hΩ.inter (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin n)).continuous)
    have hheightEq : (t ∘ e.symm) ∘ F =ᶠ[𝓝 y] (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ) := by
      filter_upwards [hΩP.mem_nhds hy] with z hz
      change t (e.symm (F z)) = z 0
      rw [hFΨ hz.1.1]
      exact (hflow z ⟨hΩ₁r hz.1.1, mem_range_iff.2 hz.2.le⟩).1
    have htd := ((T1Form.contDiffOn_read ht p).contDiffAt
      (mem_of_superset (isOpen_interior.mem_nhds hyE) interior_subset)).differentiableAt (by simp)
    have hchain := hheightEq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp y htd (hF.differentiable (by simp) y), ContinuousLinearMap.fderiv] at hchain
    let v : E n := WithLp.toLp 2 (fun a => pullChartField F (components X p) a y)
    have hpush := push_pullChartField (hFdet y hy.1.1) (components X p)
    have h₁ := congrArg (fun L : E n →L[ℝ] ℝ => L v) hchain
    change fderiv ℝ (t ∘ e.symm) (F y) ((fderiv ℝ F y) v) = pullChartField F (components X p) 0 y at h₁
    rw [show (fderiv ℝ F y) v = _ from hpush, defining_read_fderiv_component X p hyE] at h₁
    exact h₁.symm
  obtain ⟨O', hO', haO', hV', hD'⟩ :=
    localL2_lie_of_orthogonal_chart ha₀ hT₀ hΩ hU haΩ haU hF hH hFmap' hHmap'
      (fun y hy => hFH y hy.1) (fun y hy => hHF y hy.1) hHa
      (fun y hy => hFdet y hy.1) (fun y hy => hHdet y hy.1)
      hFhalf hside hhalf' hGsm (fun _ hy => hy.2.2) hSym hOrth
      (fun i j => T1Div.localL2_mono (hk.2 p i j) hT₀T)
      (fun i => T1Div.localL2_mono (hV i) (interior_mono hT₀T))
      (fun i a => ⟨T1Div.localL2_mono (hD i a).1 (interior_mono hT₀T),
        (hD i a).2.mono (interior_mono (interior_mono hT₀T))⟩)
      hLie' hDwT hheight
  have htgt : ((O' ∩ B₀) ∩ e.target) = O' ∩ T₀ := by
    ext y
    constructor
    · rintro ⟨⟨hy, hb⟩, ht⟩
      exact ⟨hy, hb, extChartAt_target_subset_range p ht⟩
    · rintro ⟨hy, hb, hj⟩
      exact ⟨⟨hy, hb⟩, hT₀T ⟨hb, hj⟩⟩
  exact ⟨O' ∩ B₀, hO'.inter Metric.isOpen_ball, ⟨haO', Metric.mem_ball_self hrG⟩,
    fun a => htgt.symm ▸ hV' a, fun i a => htgt.symm ▸ hD' i a⟩

end LocalCalderon.Global.T12
