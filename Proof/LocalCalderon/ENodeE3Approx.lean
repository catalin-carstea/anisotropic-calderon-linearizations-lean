module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.InteriorH2
public import Proof.LocalCalderon.InteriorH2Conv
import Mathlib
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal Convolution
variable {n : ℕ}

theorem e3_norm_axis (i : Fin n) : ‖(axis i : E n)‖ = 1 := by
  simp [axis]

/-- The jet operator is linear in the jet. -/
theorem e3_jet_sub (L : Op n) (u w : E n → ℂ) (Du Dw : E n → E n →L[ℝ] ℂ)
    (D2u D2w : E n → E n →L[ℝ] E n →L[ℝ] ℂ) (x : E n) :
    L.jet u Du D2u x - L.jet w Dw D2w x =
      L.jet (fun y => u y - w y) (fun y => Du y - Dw y) (fun y => D2u y - D2w y) x := by
  simp [Op.jet, mul_sub, Finset.sum_sub_distrib]
  ring

/-- A pointwise bound for the jet operator. -/
theorem e3_norm_jet_le (L : Op n) (u : E n → ℂ) (Du : E n → E n →L[ℝ] ℂ)
    (D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ) (x : E n) (A : ℝ)
    (ha : ∀ i k, ‖L.a x i k‖ ≤ A) (hb : ∀ i, ‖L.b x i‖ ≤ A) (hc : ‖L.c x‖ ≤ A) :
    ‖L.jet u Du D2u x‖ ≤
      A * (((n : ℝ) * n) * ‖D2u x‖ + (n : ℝ) * ‖Du x‖ + ‖u x‖) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hc
  have h2 : ‖∑ i, ∑ k, L.a x i k * D2u x (axis i) (axis k)‖ ≤ ((n : ℝ) * n) * (A * ‖D2u x‖) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i, ‖∑ k, L.a x i k * D2u x (axis i) (axis k)‖ ≤ (n : ℝ) * (A * ‖D2u x‖) := by
      intro i
      refine (norm_sum_le _ _).trans ?_
      have hk : ∀ k, ‖L.a x i k * D2u x (axis i) (axis k)‖ ≤ A * ‖D2u x‖ := by
        intro k
        rw [norm_mul]
        refine mul_le_mul (ha i k) ?_ (norm_nonneg _) hA
        have := (D2u x).le_opNorm₂ (axis i) (axis k)
        simpa [e3_norm_axis] using this
      calc ∑ k, ‖L.a x i k * D2u x (axis i) (axis k)‖ ≤ ∑ _k : Fin n, A * ‖D2u x‖ :=
            Finset.sum_le_sum fun k _ => hk k
        _ = (n : ℝ) * (A * ‖D2u x‖) := by simp
    calc ∑ i, ‖∑ k, L.a x i k * D2u x (axis i) (axis k)‖ ≤ ∑ _i : Fin n, (n : ℝ) * (A * ‖D2u x‖) :=
          Finset.sum_le_sum fun i _ => this i
      _ = ((n : ℝ) * n) * (A * ‖D2u x‖) := by simp; ring
  have h1 : ‖∑ i, L.b x i * Du x (axis i)‖ ≤ (n : ℝ) * (A * ‖Du x‖) := by
    refine (norm_sum_le _ _).trans ?_
    have hi : ∀ i, ‖L.b x i * Du x (axis i)‖ ≤ A * ‖Du x‖ := by
      intro i
      rw [norm_mul]
      refine mul_le_mul (hb i) ?_ (norm_nonneg _) hA
      have := (Du x).le_opNorm (axis i)
      simpa [e3_norm_axis] using this
    calc ∑ i, ‖L.b x i * Du x (axis i)‖ ≤ ∑ _i : Fin n, A * ‖Du x‖ :=
          Finset.sum_le_sum fun i _ => hi i
      _ = (n : ℝ) * (A * ‖Du x‖) := by simp
  have h0 : ‖L.c x * u x‖ ≤ A * ‖u x‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  unfold Op.jet
  calc ‖-(∑ i, ∑ k, L.a x i k * D2u x (axis i) (axis k)) + ∑ i, L.b x i * Du x (axis i) +
        L.c x * u x‖
      ≤ ‖-(∑ i, ∑ k, L.a x i k * D2u x (axis i) (axis k))‖ +
        ‖∑ i, L.b x i * Du x (axis i)‖ + ‖L.c x * u x‖ := norm_add₃_le
    _ ≤ A * (((n : ℝ) * n) * ‖D2u x‖ + (n : ℝ) * ‖Du x‖ + ‖u x‖) := by
        rw [norm_neg]; nlinarith [h2, h1, h0]


/-- An essential bound on a compact set for a locally essentially bounded function. -/
theorem e3_linfloc_bound {U K : Set (E n)} {c : E n → ℂ} (hc : LInfLoc U c) (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict K), ‖c x‖ ≤ C := by
  have hm := hc K hKU hK
  refine ⟨(eLpNorm c ⊤ (volume.restrict K)).toReal, ?_⟩
  have h1 : ∀ᵐ x ∂(volume.restrict K), ‖c x‖ₑ ≤ eLpNorm c ⊤ (volume.restrict K) := by
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]; exact ae_le_eLpNormEssSup
  filter_upwards [h1] with x hx
  have hfin : eLpNorm c ⊤ (volume.restrict K) ≠ ⊤ := hm.eLpNorm_lt_top.ne
  have := ENNReal.toReal_mono hfin hx
  simpa [toReal_eNorm] using this


/-- Scalar form of the derivative identities for a mollified zero extension. -/
theorem e3_mol_derivs (O' : Opens (E n)) {w : E n → ℂ} {Dw : E n → E n →L[ℝ] ℂ}
    {D2w : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hw : TauCeti.HasWeakFDerivOn volume O' w Dw)
    (hDw : ∀ k, TauCeti.HasWeakFDerivOn volume O' (fun y => Dw y (axis k))
      (fun y => (ContinuousLinearMap.apply ℝ ℂ (axis k)).comp (D2w y)))
    (hw2 : MemLp w 2 (volume.restrict (O' : Set (E n))))
    (hDwm : MemLp Dw 2 (volume.restrict (O' : Set (E n))))
    (hDw2 : ∀ k, MemLp (fun y => Dw y (axis k)) 2 (volume.restrict (O' : Set (E n))))
    (hD2w2 : ∀ k, MemLp (fun y => (ContinuousLinearMap.apply ℝ ℂ (axis k)).comp (D2w y)) 2
      (volume.restrict (O' : Set (E n))))
    (phi : ContDiffBump (0 : E n)) (x : E n)
    (hx : Metric.closedBall x (2 * phi.rOut) ⊆ O') (k : Fin n) :
    (∀ᶠ y in 𝓝 x, fderiv ℝ (phi.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (O' : Set (E n)).indicator w) y (axis k) =
      (phi.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (O' : Set (E n)).indicator (fun y => Dw y (axis k))) y) ∧
    ∀ i, fderiv ℝ (fun y => fderiv ℝ (phi.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (O' : Set (E n)).indicator w) y (axis k)) x (axis i) =
      (phi.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (O' : Set (E n)).indicator (fun y => D2w y (axis i) (axis k))) x := by
  have hball : ∀ y ∈ Metric.ball x phi.rOut, Metric.closedBall y phi.rOut ⊆ O' := by
    intro y hy z hz
    apply hx
    rw [Metric.mem_closedBall] at hz ⊢
    rw [Metric.mem_ball] at hy
    linarith [dist_triangle z y x]
  have h1 : ∀ y ∈ Metric.ball x phi.rOut,
      fderiv ℝ (phi.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (O' : Set (E n)).indicator w) y (axis k) =
      (phi.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (O' : Set (E n)).indicator (fun y => Dw y (axis k))) y := by
    intro y hy
    exact hw.fderiv_normed_convolution_indicator_apply hw2 hDwm (p := 2) (q := 2)
      (by norm_num) (by norm_num) phi (hball y hy) (axis k)
  have hev : ∀ᶠ y in 𝓝 x, fderiv ℝ (phi.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (O' : Set (E n)).indicator w) y (axis k) =
      (phi.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (O' : Set (E n)).indicator (fun y => Dw y (axis k))) y :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x phi.rOut_pos) h1
  refine ⟨hev, fun i => ?_⟩
  have hev' : (fun y => fderiv ℝ (phi.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (O' : Set (E n)).indicator w) y (axis k)) =ᶠ[𝓝 x]
      (phi.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (O' : Set (E n)).indicator (fun y => Dw y (axis k))) := hev
  rw [hev'.fderiv_eq]
  have := (hDw k).fderiv_normed_convolution_indicator_apply (hDw2 k) (hD2w2 k) (p := 2) (q := 2)
    (by norm_num) (by norm_num) phi (hball x (Metric.mem_ball_self phi.rOut_pos)) (axis i)
  simpa using this


end LocalCalderon.Thm21.Geom
