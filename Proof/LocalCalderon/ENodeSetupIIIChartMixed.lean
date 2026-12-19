module

public import Proof.LocalCalderon.ENodeSetupIIIChartMag
public import Proof.LocalCalderon.ENodeSetupIIIChartChange
import Proof.LocalCalderon.Thm21CrossOps
import Proof.LocalCalderon.ENodeE1Reg
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom

open Set TopologicalSpace MeasureTheory Filter
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

attribute [local instance] ENodeE1Reg.instAddHaarP

def pairChart (e : E n ≃L[ℝ] E n) : P n ≃L[ℝ] P n := e.prodCongr e

@[simp] theorem pairChart_apply (e : E n ≃L[ℝ] E n) (p : P n) :
    pairChart e p = (e p.1, e p.2) := rfl

theorem pairChart_symm (e : E n ≃L[ℝ] E n) : (pairChart e).symm = pairChart e.symm := rfl

theorem pairChart_offDiag (e : E n ≃L[ℝ] E n) :
    pairChart e ⁻¹' (offDiag : Set (P n)) = offDiag := by
  ext p
  change e p.1 ≠ e p.2 ↔ p.1 ≠ p.2
  exact not_congr e.injective.eq_iff

theorem linearPull_X (I : Interface n) (e : E n ≃L[ℝ] E n) :
    (Interface.linearPull I e).X = pairChart e ⁻¹' I.X := by
  unfold Interface.X cross
  simp only [preimage_inter, preimage_union, pairChart_offDiag]
  rfl

theorem linearPull_vanishes (I : Interface n) (e : E n ≃L[ℝ] E n) {H : P n → ℂ}
    (h : I.Vanishes H) : (Interface.linearPull I e).Vanishes (H ∘ pairChart e) := by
  have hpre : pairChart e ⁻¹' ((I.U ×ˢ I.W) ∩ (offDiag : Set (P n))) =
      ((Interface.linearPull I e).U ×ˢ (Interface.linearPull I e).W) ∩ offDiag := by
    rw [preimage_inter, pairChart_offDiag]
    rfl
  have hv := chart_ae (pairChart e) h
  rwa [hpre] at hv

theorem chart_zero_germ (e : E n ≃L[ℝ] E n) {f : E n → ℂ}
    (h : ∃ V ∈ 𝓝 (0 : E n), (f ∘ e) =ᵐ[volume.restrict V] 0) :
    ∃ V ∈ 𝓝 (0 : E n), f =ᵐ[volume.restrict V] 0 := by
  obtain ⟨V, hV, hz⟩ := h
  refine ⟨e.symm ⁻¹' V, ?_, ?_⟩
  · refine e.symm.continuous.continuousAt (x := 0) |>.preimage_mem_nhds ?_
    simpa using hV
  · change ∀ᵐ x ∂volume.restrict (e.symm ⁻¹' V), f x = 0
    simpa using chart_ae e.symm hz

theorem chart_integral_univ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (e : V ≃L[ℝ] V) (μ : Measure V) [μ.IsAddHaarMeasure] (f : V → ℂ) :
    ∫ x, f (e x) ∂μ = (chartJacobian e)⁻¹ • ∫ x, f x ∂μ := by
  simpa only [preimage_univ, Measure.restrict_univ] using chart_integral e μ univ f

/-- Both mixed equations are preserved under the common change of chart. -/
theorem mixed_linearPull (I : Interface n) (e : E n ≃L[ℝ] E n)
    (g : MetricField n) (hg : SmoothElliptic I.U g)
    (A : Fin 2 → E n → Fin n → ℂ) (hA : ∀ j k, ContDiffOn ℝ ∞ (fun x => A j x k) I.U)
    (q : Fin 2 → E n → ℂ) (f : E n → ℂ) {G H : P n → ℂ}
    (hH : WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
      (fun φ y => (Jg g y : ℂ) * f y * φ y) I.X G H) :
    WeakMixed
      (magOp (linearPullMetric e g) (linearPullPotential e (A 0)) (q 0 ∘ e))
      (magOp (linearPullMetric e g) (linearPullPotential e (A 1)) (q 1 ∘ e))
      (fun φ y => (Jg (linearPullMetric e g) y : ℂ) * f (e y) * φ y)
      (Interface.linearPull I e).X (G ∘ pairChart e) (H ∘ pairChart e) := by
  rw [linearPull_X]
  refine ⟨chart_l2 (pairChart e) hH.1, fun φ hφ => ?_⟩
  let F := pairChart e
  let ψ := φ ∘ F.symm
  let c : ℂ := (chartJacobian e : ℂ)
  have hψ : TestOn I.X ψ := by
    refine ⟨hφ.1.comp F.symm.contDiff, hφ.2.1.comp_homeomorph F.symm.toHomeomorph, ?_⟩
    change tsupport (φ ∘ F.symm) ⊆ _
    rw [chart_tsupport F.symm]
    intro p hp
    have h := hφ.2.2 hp
    change F (F.symm p) ∈ I.X at h
    simpa using h
  have hφψ (p : P n) : φ p = ψ (F p) := by simp [ψ]
  have hs (p : P n) (hp : p ∈ tsupport φ) :
      e p.1 ∈ I.U ∧ e p.2 ∈ I.U := by
    have h := hφ.2.2 hp
    change F p ∈ ((I.W ×ˢ (I.U : Set (E n)) ∪ I.U ×ˢ I.W) ∩ offDiag : Set (P n)) at h
    rcases h.1 with h | h
    · exact ⟨h.1.1, h.2⟩
    · exact ⟨h.1, h.2.1⟩
  have hgerm (p : P n) (hp : p ∉ tsupport φ) : F p ∉ tsupport ψ := by
    change F p ∉ tsupport (φ ∘ F.symm)
    rw [chart_tsupport F.symm]
    simpa using hp
  have hXt (p : P n) :
      inX (magOp (linearPullMetric e g) (linearPullPotential e (A 0)) (q 0 ∘ e)).appT φ p =
      c * inX (magOp g (A 0) (q 0)).appT ψ (F p) := by
    by_cases hp : p ∈ tsupport φ
    · let u := fun z : E n => ψ (z, e p.2)
      have hu : ContDiff ℝ ∞ u := hψ.1.comp (contDiff_id.prodMk contDiff_const)
      have heq : (fun z => φ (z, p.2)) = u ∘ e := funext fun z => hφψ (z, p.2)
      unfold inX
      rw [heq, magOp_appT_linearPull e I.U.isOpen hg (hA 0) (q 0) hu (hs p hp).1,
        ← chartJacobian_eq]
      rfl
    · unfold inX
      rw [Cross.appT_local _ (Cross.ev_slice_x hp), Cross.appT_local _ (Cross.ev_slice_x (hgerm p hp)),
        mul_zero]
  have hY (p : P n) :
      inY (magOp (linearPullMetric e g) (linearPullPotential e (A 1)) (q 1 ∘ e)).app φ p =
      c * inY (magOp g (A 1) (q 1)).app ψ (F p) := by
    by_cases hp : p ∈ tsupport φ
    · let u := fun z : E n => ψ (e p.1, z)
      have hu : ContDiff ℝ ∞ u := hψ.1.comp (contDiff_const.prodMk contDiff_id)
      have heq : (fun z => φ (p.1, z)) = u ∘ e := funext fun z => hφψ (p.1, z)
      unfold inY
      rw [heq, magOp_app_linearPull e I.U.isOpen hg (hA 1) (q 1) hu.contDiffOn (hs p hp).2,
        ← chartJacobian_eq]
      rfl
    · unfold inY
      rw [Cross.app_local _ (Cross.ev_slice_y hp), Cross.app_local _ (Cross.ev_slice_y (hgerm p hp)),
        mul_zero]
  have hsource (p : P n) :
      (Jg (linearPullMetric e g) p.2 : ℂ) * f (e p.2) * φ p =
      c * ((Jg g (e p.2) : ℂ) * f (e p.2) * ψ (F p)) := by
    rw [linearPull_Jg, Complex.ofReal_mul, ← chartJacobian_eq, hφψ p]
    dsimp [c]
    ring
  obtain ⟨h₁, h₂⟩ := hH.2 ψ hψ
  have transfer (u v : P n → ℂ) :
      (∫ p, (u ∘ F) p * (c * v (F p))) =
        c * ((chartJacobian F)⁻¹ • ∫ p, u p * v p) := by
    simp only [Function.comp_apply, show ∀ a b : ℂ, a * (c * b) = c * (a * b) from fun a b => by ring]
    rw [integral_const_mul, chart_integral_univ F volume (fun p => u p * v p)]
  constructor
  · simp only [hXt]
    rw [transfer H (inX (magOp g (A 0) (q 0)).appT ψ), h₁, smul_zero, mul_zero]
  · simp only [hY]
    have heq : (fun p => (G ∘ F) p * inY (fun φ y =>
        (Jg (linearPullMetric e g) y : ℂ) * f (e y) * φ y) φ p) =
        fun p => (G ∘ F) p * (c * ((Jg g (e p.2) : ℂ) * f (e p.2) * ψ (F p))) :=
      funext fun p => congrArg ((G ∘ F) p * ·) (hsource p)
    rw [heq, transfer H (inY (magOp g (A 1) (q 1)).app ψ), h₂]
    exact (transfer G (fun p => (Jg g p.2 : ℂ) * f p.2 * ψ p)).symm

end LocalCalderon.Thm21.Geom
