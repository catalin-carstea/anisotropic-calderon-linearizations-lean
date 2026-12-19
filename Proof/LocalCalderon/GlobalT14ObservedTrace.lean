module

public import Proof.LocalCalderon.GlobalT14WeakPairing
public import Proof.LocalCalderon.GlobalT14HarmonicTrace
public import Proof.LocalCalderon.GlobalT14BoundaryUCP
import Proof.LocalCalderon.GlobalT1DivTrace
import Proof.LocalCalderon.GlobalG6ZeroExt
import Proof.LocalCalderon.GlobalT1DivGlue
import Mathlib

public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory Filter FinAtlas T1Form
open scoped ContDiff Manifold Topology

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ (m + 1)

theorem xu_h1Zero_of_observed {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {Γ Γ' : Set M} (hΓ' : Patch (m + 1) Γ') (hsub : Γ' ⊆ Γ)
    {k : Tensor (m + 1) M} (hk : SymmetricL2 k) (hinv : Invisible g μ Γ k)
    {X : ∀ x : M, TangentSpace J x} (hX : WeakGaugeBy g Γ' k X)
    {u : M → ℝ} (hu : HarmonicTest g μ Γ u) :
    ∃ Du : Form (m + 1) M, H1Zero (fun x => (Xu u X x : ℂ)) Du := by
  obtain ⟨Du, hDu, hb, hp⟩ := observed_pairing_zero hμ hΓ' hsub hk hinv hX hu
  let F : M → ℂ := fun x => (Xu u X x : ℂ)
  obtain ⟨a⟩ := exists_finAtlas (n := m + 1) (M := M)
  have hDF (p : M) (i : Fin (m + 1)) := (hDu p).2 i |>.1
  have hLp := memLp_atlas_jet a hμ (u := F) (fun p => (hDu p).1) hDF
  obtain ⟨z, Dz, hz, hzpair⟩ :=
    harmonic_trace_correction hμ (hΓ'.1.mono hΓ'.2.1) a hLp
  let w := F + z
  let Dw := Du + Dz
  have hw (p : M) : LocalL2 (extChartAt J p).target (w ∘ (extChartAt J p).symm) ∧
      ∀ i, WeakPartial (extChartAt J p).target i (w ∘ (extChartAt J p).symm)
        (fun y => Dw ((extChartAt J p).symm y) (frame p y i)) :=
    ⟨(hDu p).1.add (hz p).1, fun i => weakPartial_add ((hDu p).2 i) ((hz p).2.1 i)⟩
  have hwb (p : M) : ByParts (observedChart (m := m) p Γ') 0 (w ∘ (extChartAt J p).symm)
      (fun y => Dw ((extChartAt J p).symm y) (frame p y 0)) := by
    obtain ⟨O, ho, he⟩ := observedChart_relOpen p hΓ'
    have hS := observedChart_subset (m := m) p Γ'
    have hST : O ∩ range J ⊆ (extChartAt J p).target := he ▸ hS
    have hzb : ByParts (observedChart (m := m) p Γ') 0 (z ∘ (extChartAt J p).symm)
        (fun y => Dz ((extChartAt J p).symm y) (frame p y 0)) := by
      rw [he]
      exact ByParts.restrict_half ho (measurableSet_extChartAt_target p) hST
        (extChartAt_target_subset_range p) (hz p).2.2
    exact byParts_add (observedChart_relOpen p hΓ')
      (T1Div.localL2_mono (hDu p).1 hS) (T1Div.localL2_mono (hz p).1 hS)
      (T1Div.localL2_mono (hDF p 0) hS) (T1Div.localL2_mono ((hz p).2.1 0).1 hS)
      (hb p) hzb
  have hflux : ∀ v, TestTrace (m + 1) Γ' v → greenPair g μ 0 0 w Dw v = 0 := by
    intro v hv
    exact greenPair_zero_of_real hμ (fun p => (hw p).1) (fun p i => ((hw p).2 i).1)
      (fun b hbs hbS => harmonic_trace_zero_flux hμ hΓ' hz hzpair (fun _ hv => hp hv) hbs hbS hDF) hv
  have hw0 := boundary_ucp_h1 hμ hΓ' hw hwb hflux
  refine ⟨Du, fun p => ⟨(hDu p).1, (hDu p).2, ?_⟩⟩
  let e := extChartAt J p
  have hf : w ∘ e.symm =ᵐ[volume.restrict e.target] 0 :=
    (hμ.ae_iff_chart p (fun x => w x = 0)).1 (ae_restrict_of_ae hw0)
  have hd : ∀ᵐ y ∂volume.restrict e.target, Dw (e.symm y) (frame p y 0) = 0 := by
    have ha := ae_eq_zero_of_weak_of_ae_zero 0 (measurableSet_extChartAt_target p) hf ((hw p).2 0).2
    exact T1Form.ae_target_of_interior p ((ae_restrict_iff' isOpen_interior.measurableSet).2 ha)
  have hval : F ∘ e.symm =ᵐ[volume.restrict e.target] fun y => -(z ∘ e.symm) y := by
    filter_upwards [hf] with y hy
    exact eq_neg_of_add_eq_zero_left hy
  have hder : (fun y => Du (e.symm y) (frame p y 0)) =ᵐ[volume.restrict e.target]
      fun y => -Dz (e.symm y) (frame p y 0) := by
    filter_upwards [hd] with y hy
    exact eq_neg_of_add_eq_zero_left hy
  have hneg : ByParts e.target 0 (fun y => -(z ∘ e.symm) y)
      (fun y => -Dz (e.symm y) (frame p y 0)) := by
    intro φ hφ hφc hφs
    have h := (hz p).2.2 φ hφ hφc hφs
    simp only [smul_neg, integral_neg, neg_neg]
    exact neg_eq_iff_eq_neg.mpr h
  intro φ hφ hφc hφs
  have h := hneg φ hφ hφc hφs
  rw [← integral_congr_ae (hval.mono fun y hy => congrArg (partialD 0 φ y • ·) hy),
    ← integral_congr_ae (hder.mono fun y hy => congrArg (φ y • ·) hy)] at h
  exact h

/-- Orthogonality also determines the directional trace of any smooth lift,
since a smooth zero-boundary difference has zero directional trace by tangency. -/
theorem lift_xu_h1Zero_of_observed {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {Γ Γ' : Set M} (hΓ : Patch (m + 1) Γ) (hΓ' : Patch (m + 1) Γ') (hsub : Γ' ⊆ Γ)
    {k : Tensor (m + 1) M} (hk : SymmetricL2 k) (hinv : Invisible g μ Γ k)
    {X : ∀ x : M, TangentSpace J x} (hX : WeakGaugeBy g Γ' k X)
    {f : M → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) (hfs : Supported (n := m + 1) Γ f) :
    ∃ Df : Form (m + 1) M, H1Zero (fun x => (Xu f X x : ℂ)) Df := by
  obtain ⟨u, hu, hue⟩ := exists_harmonicTrace hμ hΓ hf hfs
  obtain ⟨Du, hDu⟩ := xu_h1Zero_of_observed hμ hΓ' hsub hk hinv hX hu
  let v := f - u
  have hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v := hf.sub hu.1
  have hvs : Supported (n := m + 1) Γ' v := by
    have he : (fun x : (J).boundary M => v x) = 0 := by
      funext x
      exact sub_eq_zero.mpr (hue x.2).symm
    simp [Supported, he, tsupport]
  obtain ⟨_, _, _, hDv⟩ := variation_split_observed hμ hΓ' hk hX
    (contMDiff_const (c := (0 : ℝ)))
  obtain ⟨E, hE, _⟩ := hDv hv hvs
  have hXu (x : M) : (Xu f X x : ℂ) = (Xu u X x : ℂ) + (Xu v X x : ℂ) := by
    have hsub' : Xu v X x = Xu f X x - Xu u X x := by
      unfold Xu
      rw [mfderiv_sub (hf.mdifferentiableAt (by simp)) (hu.1.mdifferentiableAt (by simp))]
      rfl
    rw [hsub', Complex.ofReal_sub]
    ring
  refine ⟨Du + E, fun p => ?_⟩
  have hsum : (fun y => (Xu f X ((extChartAt J p).symm y) : ℂ)) =
      fun y => (Xu u X ((extChartAt J p).symm y) : ℂ) +
        (Xu v X ((extChartAt J p).symm y) : ℂ) := funext fun y => hXu _
  change LocalL2 _ (fun y => (Xu f X ((extChartAt J p).symm y) : ℂ)) ∧
    (∀ i, WeakPartial _ i (fun y => (Xu f X ((extChartAt J p).symm y) : ℂ))
      (fun y => (Du + E) ((extChartAt J p).symm y) (frame p y i))) ∧
    ByParts _ 0 (fun y => (Xu f X ((extChartAt J p).symm y) : ℂ))
      (fun y => (Du + E) ((extChartAt J p).symm y) (frame p y 0))
  rw [hsum]
  exact ⟨(hDu p).1.add (hE p).1, fun i => weakPartial_add ((hDu p).2.1 i) ((hE p).2.1 i),
    byParts_add (T1Div.relOpen_target (m := m) p) (hDu p).1 (hE p).1
      ((hDu p).2.1 0).1 ((hE p).2.1 0).1 (hDu p).2.2 (hE p).2.2⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- Recover the boundary component identities from directional derivatives of
smooth lifts that are locally equal to chart coordinates. -/
theorem gauge_by_of_xu_h1Zero {g : Metric (m + 1) M} {Γ Γ' : Set M}
    (hΓ : Patch (m + 1) Γ) {k : Tensor (m + 1) M} {X : ∀ x : M, TangentSpace J x}
    (hX : WeakGaugeBy g Γ' k X)
    (h : ∀ f : M → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ f → Supported (n := m + 1) Γ f →
      ∃ Df : Form (m + 1) M, H1Zero (fun x => (Xu f X x : ℂ)) Df) :
    WeakGaugeBy g Γ k X := by
  intro p
  obtain ⟨D, hV, hW, hB, _, hLie⟩ := hX p
  refine ⟨D, hV, hW, hB, ?_, hLie⟩
  intro i
  let e := extChartAt J p
  let T := observedChart (m := m) p Γ
  have hT : RelOpen T := observedChart_relOpen p hΓ
  refine T1Div.byParts_of_local' hT ?_
  intro y₀ hy₀
  obtain ⟨O, ho, he⟩ := hT
  have hy₀O : y₀ ∈ O := (he ▸ hy₀).1
  obtain ⟨r, hr, hrO⟩ := _root_.Metric.isOpen_iff.1 ho y₀ hy₀O
  have hsub : _root_.Metric.ball y₀ r ∩ range J ⊆ T := by
    rw [he]
    exact inter_subset_inter_left _ hrO
  obtain ⟨f, hf, hfs, heq⟩ := exists_coordinate_lift p hr hsub i
  obtain ⟨Df, hDf⟩ := h f hf hfs
  let B := _root_.Metric.ball y₀ (r / 4)
  let R := B ∩ range J
  have hB : IsOpen B := _root_.Metric.isOpen_ball
  have hR : RelOpen R := ⟨B, hB, rfl⟩
  have hRT : R ⊆ T := (inter_subset_inter_left _ (_root_.Metric.ball_subset_ball (by linarith))).trans hsub
  have hRe := hRT.trans (observedChart_subset (m := m) p Γ)
  let a : E (m + 1) → ℂ := fun y => (components X p i y : ℂ)
  let b : E (m + 1) → ℂ := fun y => (D 0 i y : ℂ)
  let F : E (m + 1) → ℂ := fun y => (Xu f X (e.symm y) : ℂ)
  let DF : E (m + 1) → ℂ := fun y => Df (e.symm y) (frame p y 0)
  have hEq : EqOn a F R := by
    intro y hy
    have hne : R ∈ 𝓝[range J] y := inter_range_mem_nhdsWithin hB hy.1
    have hev : (f ∘ e.symm) =ᶠ[𝓝[range J] y] fun z => z i :=
      Filter.eventuallyEq_of_mem hne fun z hz => heq hz
    have hd (j : Fin (m + 1)) :
        T1Div.psi (f ∘ e.symm) j y = if j = i then 1 else 0 := by
      unfold T1Div.psi
      rw [hev.fderivWithin_eq_of_mem hy.2]
      change fderivWithin ℝ (EuclideanSpace.proj i : E (m + 1) →L[ℝ] ℝ) (range J) y (axis j) = _
      rw [(EuclideanSpace.proj i : E (m + 1) →L[ℝ] ℝ).fderivWithin ((J).uniqueDiffOn y hy.2)]
      by_cases hij : j = i
      · subst j
        simp [axis]
      · simp [axis, hij, Ne.symm hij]
    have hread := T1Div.xu_eq_dr p (hRe hy) f X
    change T1Div.xu (f ∘ e.symm) (components X p) y = Xu f X (e.symm y) at hread
    change (components X p i y : ℂ) = (Xu f X (e.symm y) : ℂ)
    rw [← hread]
    simp [T1Div.xu, hd]
  have hWa : WeakPartial R 0 a b :=
    T1Div.weakPartial_ofReal (T1Div.weakPartial_mono hRe hR (hW 0 i))
  have hWF : WeakPartial R 0 F DF :=
    ⟨T1Div.localL2_mono ((hDf p).2.1 0).1 hRe, ((hDf p).2.1 0).2.mono (interior_mono hRe)⟩
  have hzero : ∀ᵐ y ∂volume.restrict R, a y - F y = 0 := by
    filter_upwards [ae_restrict_mem hR.measurableSet] with y hy
    exact sub_eq_zero.mpr (hEq hy)
  have hDer := ae_eq_zero_of_weak_of_ae_zero 0 hR.measurableSet hzero (hWa.2.sub hWF.2)
  have hDer' : b =ᵐ[volume.restrict R] DF := by
    refine (ae_restrict_iff' hR.measurableSet).2 ?_
    filter_upwards [hDer, G6.ae_ne_face (n := m + 1)] with y hy hne hyR
    have hyI : y ∈ interior R := (T1Div.mem_interior_iff_pos hR).2
      ⟨hyR, lt_of_le_of_ne (mem_range_iff.mp hyR.2) (Ne.symm hne)⟩
    exact sub_eq_zero.mp (hy hyI)
  have hBP : ByParts R 0 F DF :=
    ByParts.restrict_half hB (measurableSet_extChartAt_target p) hRe
      (extChartAt_target_subset_range p) (hDf p).2.2
  have hBa : ByParts R 0 a b := by
    intro φ hφ hφc hφs
    have hfAE : a =ᵐ[volume.restrict R] F :=
      (ae_restrict_mem hR.measurableSet).mono fun y hy => hEq hy
    have he := hBP φ hφ hφc hφs
    rw [← integral_congr_ae (hfAE.mono fun y hy => congrArg (partialD 0 φ y • ·) hy),
      ← integral_congr_ae (hDer'.mono fun y hy => congrArg (φ y • ·) hy)] at he
    exact he
  have haL : LocalL2 R a := T1Div.localL2_ofReal (T1Div.localL2_mono (hV i) hRe)
  have hG := (hasWeakLineDerivOn_ghost hB haL hWa.1 hBa).mono
    (show (⟨B, hB⟩ : TopologicalSpace.Opens (E (m + 1))) ≤ ghostOpen hB from fun _ hx => Or.inl hx)
  have hReal := hG.clm_comp Complex.reCLM
  have hTR : T ⊆ range J := by
    rw [he]
    exact inter_subset_right
  have hmem (y : E (m + 1)) (hy : y ∈ B) : y ∈ R ↔ y ∈ T :=
    ⟨fun h => hRT h, fun h => ⟨hy, hTR h⟩⟩
  have haeq : (fun y => (R.indicator a y).re) =ᵐ[volume.restrict B]
      T.indicator (components X p i) := by
    filter_upwards [ae_restrict_mem hB.measurableSet] with y hy
    by_cases hyR : y ∈ R
    · rw [indicator_of_mem hyR, indicator_of_mem ((hmem y hy).1 hyR)]
      exact Complex.ofReal_re _
    · rw [indicator_of_notMem hyR, indicator_of_notMem (fun h => hyR ((hmem y hy).2 h))]
      rfl
  have hbeq : (fun y => (R.indicator b y).re) =ᵐ[volume.restrict B]
      T.indicator (D 0 i) := by
    filter_upwards [ae_restrict_mem hB.measurableSet] with y hy
    by_cases hyR : y ∈ R
    · rw [indicator_of_mem hyR, indicator_of_mem ((hmem y hy).1 hyR)]
      exact Complex.ofReal_re _
    · rw [indicator_of_notMem hyR, indicator_of_notMem (fun h => hyR ((hmem y hy).2 h))]
      rfl
  exact ⟨r / 4, by positivity, (hReal.congr_ae haeq).congr_ae_deriv hbeq⟩

variable (n : ℕ) [NeZero n] (N : Type*) [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N]

/-- T14. The weak field vanishes on the entire observation patch. -/
theorem field_vanish_patch : field_vanish_patchStmt n N := by
  intro _ _ _ _ _ _ hn g μ hμ Γ Γ' hΓ hΓ' hsub k hk hinv X hX
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact gauge_by_of_xu_h1Zero hΓ hX
    (fun f hf hfs => lift_xu_h1Zero_of_observed hμ hΓ hΓ' hsub hk hinv hX hf hfs)

end LocalCalderon.Global
