module

public import Proof.LocalCalderon.GlobalT13Pullback
public import Proof.LocalCalderon.GlobalT13ExhaustiveCap
import Mathlib

/-! # T13: the local cap chart on both sides of the original face -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap
open Set Filter TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "En" => LocalCalderon.E n
local notation "J" => 𝓡∂ n

/-- Near an original chart point, the cap coordinate change extends to a local Euclidean
diffeomorphism. On the negative side it misses the embedded manifold wherever its image still
belongs to the enlarged chart. -/
theorem exists_pullField_trace_chart {Γ : Set M} (c : Cap n Γ) (p : M)
    {y₀ : En} (hy₀ : y₀ ∈ (extChartAt J p).target) {O : Set En} (hO : IsOpen O)
    (hOq : let q := c.emb ((extChartAt J p).symm y₀); extChartAt J q q ∈ O) :
    let q := c.emb ((extChartAt J p).symm y₀)
    ∃ (Φ : OpenPartialHomeomorph En En) (r : ℝ), 0 < r ∧
      Φ.source = ball y₀ r ∧ Φ.target ⊆ O ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      let B := ball y₀ r ∩ range J
      B ⊆ chartRepDom (n := n) c.emb q p ∧
      EqOn Φ (chartRep (n := n) c.emb q p) B ∧
      (∀ y ∈ B, fderiv ℝ Φ y =
        fderivWithin ℝ (chartRep (n := n) c.emb q p) (range J) y) ∧
      ∀ y ∈ ball y₀ r, y ∉ range J → Φ y ∈ (extChartAt J q).target →
        (extChartAt J q).symm (Φ y) ∉ range c.emb := by
  let e := extChartAt J p
  let x₀ := e.symm y₀
  let q := c.emb x₀
  let e' := extChartAt J q
  obtain ⟨F, R₀, hR₀, hF, hdom, hEq, hder, hdet, _⟩ := exists_pullField_chart c p hy₀
  have hyR₀ : y₀ ∈ ball y₀ R₀ ∩ range J :=
    ⟨mem_ball_self hR₀, extChartAt_target_subset_range p hy₀⟩
  have hA := (LinearMap.isUnit_iff_isUnit_det (fderiv ℝ F y₀).toLinearMap).2
    (isUnit_iff_ne_zero.mpr (hdet y₀ hyR₀))
  have hbij := (Module.End.isUnit_iff _).mp hA
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ F y₀)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hstrict : HasStrictFDerivAt F (L : En →L[ℝ] En) y₀ :=
    hF.contDiffAt.hasStrictFDerivAt (hF.differentiable (by simp) y₀).hasFDerivAt (by simp)
  let Ψ := hstrict.toOpenPartialHomeomorph F
  have hco : (Ψ : En → En) = F := hstrict.toOpenPartialHomeomorph_coe
  have hD : IsOpen {z : En | (fderiv ℝ F z).det ≠ 0} :=
    isOpen_ne_fun (ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv (by simp)))
      continuous_const
  obtain ⟨R, hR, hRok⟩ := Metric.isOpen_iff.1
    ((Ψ.open_source.inter hD).inter isOpen_ball) y₀
    ⟨⟨hstrict.mem_toOpenPartialHomeomorph_source, hdet y₀ hyR₀⟩, hyR₀.1⟩
  let N := e.source ∩ e ⁻¹' ball y₀ R
  have hN : IsOpen N := isOpen_extChartAt_preimage' p isOpen_ball
  have hxN : x₀ ∈ N := ⟨e.map_target hy₀, by
    change e (e.symm y₀) ∈ ball y₀ R
    rw [e.right_inv hy₀]
    exact mem_ball_self hR⟩
  let C := c.emb '' Nᶜ
  have hC : IsClosed C := (hN.isClosed_compl.isCompact.image c.smooth.continuous).isClosed
  have hqC : q ∉ C := by
    rintro ⟨x, hxn, hx⟩
    exact hxn (c.left_inv.injective hx ▸ hxN)
  have hF₀ : F y₀ = e' q := hEq hyR₀
  have hyO : F y₀ ∈ O := hF₀.symm ▸ hOq
  obtain ⟨O', hO', hV⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := J) q)
    Cᶜ hC.isOpen_compl
  have hyO' : F y₀ ∈ O' := by
    have hm : F y₀ ∈ e'.symm ⁻¹' Cᶜ ∩ e'.target := by
      rw [hF₀]
      refine ⟨?_, mem_extChartAt_target q⟩
      change e'.symm (e' q) ∉ C
      rwa [e'.left_inv (mem_extChartAt_source q)]
    rw [hV] at hm
    exact hm.1
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1
    (isOpen_ball.inter ((hO.inter hO').preimage hF.continuous)) y₀
    ⟨mem_ball_self hR, hyO, hyO'⟩
  let Φ := Ψ.restrOpen (ball y₀ r) isOpen_ball
  have hs : Φ.source = ball y₀ r := by
    rw [Ψ.restrOpen_source]
    exact inter_eq_right.mpr (fun z hz => (hRok (hrsub hz).1).1.1)
  have hΦ : (Φ : En → En) = F := hco
  have hsource : ContDiffOn ℝ ∞ Φ Φ.source := by rw [hΦ]; exact hF.contDiffOn
  have htarget : ContDiffOn ℝ ∞ Φ.symm Φ.target := by
    intro z hz
    have hx := Φ.map_target hz
    have hxD := (hRok (hrsub (hs ▸ hx)).1).1.2
    have hlin := (LinearMap.isUnit_iff_isUnit_det (fderiv ℝ F (Φ.symm z)).toLinearMap).2
      (isUnit_iff_ne_zero.mpr hxD)
    have hb := (Module.End.isUnit_iff _).mp hlin
    let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (Φ.symm z))
      (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
    have hd : HasFDerivAt Φ (A : En →L[ℝ] En) (Φ.symm z) := by
      rw [hΦ]
      exact (hF.differentiable (by simp) _).hasFDerivAt
    exact (Φ.contDiffAt_symm hz hd ((hsource _ hx).contDiffAt
      (Φ.open_source.mem_nhds hx))).contDiffWithinAt
  have hsub (z : En) (hz : z ∈ ball y₀ r) : z ∈ ball y₀ R₀ :=
    (hRok (hrsub hz).1).2
  refine ⟨Φ, r, hr, hs, fun z hz => ?_, hsource, htarget,
    fun z hz => hdom ⟨hsub z hz.1, hz.2⟩,
    fun z hz => by rw [hΦ]; exact hEq ⟨hsub z hz.1, hz.2⟩,
    fun z hz => by rw [hΦ]; exact hder z ⟨hsub z hz.1, hz.2⟩, ?_⟩
  · have h := (hrsub (hs ▸ Φ.map_target hz)).2.1
    change F (Φ.symm z) ∈ O at h
    rwa [← hΦ, Φ.right_inv hz] at h
  · intro z hz hzH hzT
    rintro ⟨x, hx⟩
    have hzO' : Φ z ∈ O' := by rw [hΦ]; exact (hrsub hz).2.2
    have hyout : e'.symm (Φ z) ∉ C := (hV.symm ▸ (show Φ z ∈ O' ∩ e'.target from ⟨hzO', hzT⟩)).1
    have hxN : x ∈ N := by
      by_contra hout
      exact hyout ⟨x, hout, hx⟩
    have hxH := extChartAt_target_subset_range p (e.map_source hxN.1)
    have hxR₀ := (hRok hxN.2).2
    have heq : Φ z = Φ (e x) := by
      have hval := hEq ⟨hxR₀, hxH⟩
      change F (e x) = e' (c.emb (e.symm (e x))) at hval
      rw [e.left_inv hxN.1, hx, e'.right_inv hzT] at hval
      rw [hΦ] at hval ⊢
      exact hval.symm
    have hzEq := Ψ.injOn (hRok (hrsub hz).1).1.1 (hRok hxN.2).1.1 (by
      simpa only [hco, hΦ] using heq)
    exact hzH (hzEq.symm ▸ hxH)

end LocalCalderon.Global.Cap
