module

public import Proof.LocalCalderon.CollarF1Conjugation
public import Proof.LocalCalderon.CollarF1Scale
import Proof.LocalCalderon.CollarD4Scale
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarD4Jets
import Proof.LocalCalderon.CutRegRadius
public import Proof.LocalCalderon.CollarCurvJet
public import Proof.LocalCalderon.CollarCurvBound
public import Proof.LocalCalderon.CollarF1SmoothMetrics
import Proof.LocalCalderon.CollarD1Radius
import Proof.LocalCalderon.InteriorH2Calc
import Proof.LocalCalderon.CollarF1LapProducts
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- Integrate a pointwise lower-order error and absorb it into the finite
principal energy. The normalized forcing need not be measurable. -/
theorem lintegral_conjugation_absorb {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E F G : X → ℝ≥0∞} {D B ε : ℝ≥0∞}
    (hE : AEMeasurable E μ) (hfinite : (∫⁻ x, E x ∂μ) ≠ ⊤)
    (hB : B ≠ ⊤) (hε : ε ≠ ⊤) (hsmall : D * ε ≤ (2 : ℝ≥0∞)⁻¹)
    (hprincipal : (∫⁻ x, E x ∂μ) ≤ D * ∫⁻ x, F x ∂μ)
    (hpoint : ∀ᵐ x ∂μ, F x ≤ B * G x + ε * E x) :
    (∫⁻ x, E x ∂μ) ≤ (2 * D * B) * ∫⁻ x, G x ∂μ := by
  let I := ∫⁻ x, E x ∂μ
  let J := ∫⁻ x, G x ∂μ
  have hF := lintegral_mono_ae hpoint
  have hεE : AEMeasurable (fun x => ε * E x) μ := hE.const_mul ε
  rw [lintegral_add_right' _ hεE, lintegral_const_mul' _ _ hB,
    lintegral_const_mul' _ _ hε] at hF
  change _ ≤ B * J + ε * I at hF
  have hmain : I ≤ (D * B) * J + (2 : ℝ≥0∞)⁻¹ * I :=
    calc
      I ≤ D * ∫⁻ x, F x ∂μ := hprincipal
      _ ≤ D * (B * J + ε * I) := mul_le_mul' (le_refl D) hF
      _ = (D * B) * J + (D * ε) * I := by rw [mul_add, mul_assoc D B, mul_assoc D ε]
      _ ≤ (D * B) * J + (2 : ℝ≥0∞)⁻¹ * I :=
        add_le_add_right (mul_le_mul' hsmall (le_refl I)) _
  have hsplit : (2 : ℝ≥0∞)⁻¹ * I + (2 : ℝ≥0∞)⁻¹ * I = I := by
    rw [← add_mul, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hmain' := hsplit.le.trans hmain
  have hhalf := ENNReal.le_of_add_le_add_right
    (ENNReal.mul_lt_top (by simp) hfinite.lt_top).ne hmain'
  have h := mul_le_mul' (le_refl (2 : ℝ≥0∞)) hhalf
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
    ← mul_assoc, ← mul_assoc] at h
  exact h

/-- The near-pair endpoints lie in the same scaled coordinate ball. -/
theorem conjugation_endpoint_scales {n : ℕ} (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ p ∈ C.Near m s,
        p.1 ∈ C.Ωc ∧ p.2 ∈ C.Ωc ∧ C.t p.1 ≤ 1 / 16 ∧ C.t p.2 ≤ 1 / 16 ∧
        C.r m s p.1 ≤ Real.exp 2 * C.r m s p.2 ∧
        C.r m s p.2 ≤ Real.exp 2 * C.r m s p.1 ∧ C.β m s p.1 ≤ 2 * C.β m s p.2 := by
  have hLg : 0 < D4Local.Lg n K := zero_lt_one.trans_le (D4Local.one_le_Lg' K)
  have hL : 0 < Real.sqrt (D4Local.Lg n K) := Real.sqrt_pos.mpr hLg
  obtain ⟨m₁, h₁⟩ := D4Local.near_scaled_small (n := n) K _ (inv_pos.mpr hL)
  refine ⟨m₁ + D4Local.m1 K, fun m hm s hs C hC p hp => ?_⟩
  have hβ := D4Local.beta_pos_Y C (m := m)
    (by have := D4Local.two_le_m1 K; omega) hs hp.1
  set b := Real.sqrt (D4Local.Lg n K) * C.β m s p.2
  have hb : 0 < b := mul_pos hL hβ
  set ξ : E n := b • (p.1 - p.2) with hξdef
  have hξ : ξ ∈ Metric.ball (0 : E n) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hξdef, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    have hs₁ := h₁ m (by omega) s hs C hC p hp
    change Real.sqrt (D4Local.Lg n K) * C.β m s p.2 * ‖p.1 - p.2‖ < 1
    rw [mul_assoc, ← mul_inv_cancel₀ hL.ne']
    exact mul_lt_mul_of_pos_left hs₁ hL
  have he : p.2 + b⁻¹ • ξ = p.1 := by
    rw [hξdef, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
    abel
  have hpt := D4Local.scale_point C hC (m := m) (by omega) hs hp.1 hξ
  change p.2 + b⁻¹ • ξ ∈ _ ∧ C.t (p.2 + b⁻¹ • ξ) < _ ∧
    _ ∧ C.r m s (p.2 + b⁻¹ • ξ) ≤ _ ∧ _ ≤ Real.exp 2 * C.r m s (p.2 + b⁻¹ • ξ) ∧
    C.β m s (p.2 + b⁻¹ • ξ) ≤ _ at hpt
  rw [he] at hpt
  exact ⟨hpt.1, CutReg.Y_sub_Ωc C hp.1, hpt.2.1.le, D4Local.t_le_of_mem_Y C hp.1,
    hpt.2.2.2.1, hpt.2.2.2.2.1, hpt.2.2.2.2.2⟩

theorem collar_original_metric_jet {n : ℕ} (K : ℕ → ℝ) (C : Collar n)
    (hC : C.Bounded K) (j : Fin 2) {x : E n} (hx : x ∈ C.Ω) :
    D1.ccJet (C.gm j) x (D1.ccQ K) := by
  have hdet := (C.gm_posDef j x hx).det_pos.ne'
  have hj (i k : Fin n) := D1.cc_gm_jet C hC hx j i k
  refine ⟨fun i k => (hj i k).1, hdet, fun i k => (hj i k).2.1, ?_,
    fun i k a => (hj i k).2.2.1 a, fun i k a b => (hj i k).2.2.2 a b⟩
  intro i k
  have hK := D4Local.K0_pos C hC
  have h := D1.cc_inv_entry_bound (C.gm j x) hdet (inv_pos.mpr hK) (hC.2.1 j x hx) i k
  rw [inv_inv] at h
  exact h.trans ((le_abs_self _).trans (by
    unfold D1.ccQ
    linarith [abs_nonneg (K 1), abs_nonneg (K 2)]))

theorem christoffelTrace_bound {n : ℕ} {g : MetricField n} {x : E n} {D : ℝ}
    (hjet : D1.ccJet g x D) (k : Fin n) :
    |christoffelTrace g x k| ≤ (n : ℝ) ^ 2 * D * D1.ccΓB n D := by
  unfold christoffelTrace
  refine (D1.cc_abs_sum_le (fun i => D1.cc_abs_sum_le (M := D * D1.ccΓB n D)
    (fun j => D1.cc_abs_mul_le (hjet.2.2.2.1 i j) (D1.cc_christoffel_bound hjet k i j)))).trans ?_
  ring_nf
  exact le_rfl

theorem collar_normalized_drift_bound {n : ℕ} (K : ℕ → ℝ) (Kc : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (C : Collar n), C.Bounded K → ∀ j L, C.NormOp j Kc L →
      ∀ x ∈ C.Ω, ∀ i, ‖normalizedDrift (C.gm j) L x i‖ ≤ B := by
  let D := D1.ccQ K
  let G := (n : ℝ) ^ 2 * D * D1.ccΓB n D
  have hD : 0 ≤ D := by dsimp [D, D1.ccQ]; positivity
  have hG : 0 ≤ G := by dsimp [G, D1.ccΓB]; positivity
  refine ⟨|Kc| + G, by positivity, fun C hC j L hL x hx k => ?_⟩
  have hjet := collar_original_metric_jet K C hC j hx
  have htrace := christoffelTrace_bound hjet k
  calc
    ‖normalizedDrift (C.gm j) L x k‖ ≤ ‖L.b x k‖ + ‖(christoffelTrace (C.gm j) x k : ℂ)‖ :=
      norm_sub_le _ _
    _ ≤ |Kc| + G := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (((hL x hx).2.1 k).trans (le_abs_self _)) htrace

theorem collar_logScale_jet {n : ℕ} (K : ℕ → ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m ≥ 2, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ x ∈ C.Ωc, C.t x ≤ 1 / 16 → ∀ B ≥ (1 : ℝ), C.β m s x ≤ 2 * B →
        (∀ i, |d1 (collarLogScale C m s) i x| ≤ D * B) ∧
        (∀ i j, |d2 (collarLogScale C m s) i j x| ≤ D * B ^ 2) := by
  obtain ⟨D₁, h₁⟩ := D1.jet_bound (n := n) K 1 (by omega)
  obtain ⟨D₂, h₂⟩ := D1.jet_bound (n := n) K 2 (by omega)
  let D := |K 0| + 2 * |D₁| + 4 * |D₂|
  refine ⟨D, by positivity, fun m hm s hs C hC x hx ht B hB hβ => ?_⟩
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hβ0 : 0 ≤ C.β m s x := by
    change 0 ≤ (m : ℝ) * ((Real.exp (C.t x / s) / (1 + Real.exp (C.t x / s)))) /
      wS s (C.t x)
    have := RadiusAux.wS_pos s (C.t x) hs.1
    positivity
  let f : E n → ℝ := fun z => C.ε * z C.vert
  let g := C.vr m s
  have hf := D1.cc_contDiff_lin C.ε C.vert
  have hg : ContDiffAt ℝ 2 g x :=
    ((D4Local.vr_contDiffOn C m hs.1).contDiffAt (C.Ωc.isOpen.mem_nhds hx)).of_le (by simp)
  have hfirst (i : Fin n) : |d1 f i x| ≤ |K 0| := by
    rw [show d1 f i x = _ from D1.cc_d1_lin C.ε C.vert i x, abs_mul, abs_of_pos C.ε_pos]
    exact (mul_le_of_le_one_right C.ε_pos.le (D1.cc_axis_abs_le i C.vert)).trans
      (hC.2.2.2.2.2.2.1.trans (le_abs_self _))
  have hsecond (i j : Fin n) : d2 (collarLogScale C m s) i j x = d2 g i j x := by
    have hev : (fun z => d1 (collarLogScale C m s) j z) =ᶠ[𝓝 x]
        fun z => C.ε * (axis j : E n) C.vert + d1 g j z := by
      filter_upwards [hg.eventually (by simp)] with z hz
      change d1 (fun q => f q + g q) j z = _
      rw [D1.cc_d1_add (hf.differentiable (by simp) _) (hz.differentiableAt (by norm_num))]
      rw [show d1 f j z = _ from D1.cc_d1_lin C.ε C.vert j z]
    change d1 (fun z => d1 (collarLogScale C m s) j z) i x = _
    have hh := ((D1.cc_differentiableAt_d1 hg j).hasFDerivAt.const_add
      (C.ε * (axis j : E n) C.vert)).fderiv
    exact congrArg (fun L : E n →L[ℝ] ℝ => L (axis i))
      ((hev.fderiv_eq (𝕜 := ℝ)).trans hh)
  constructor
  · intro i
    change |d1 (fun q => f q + g q) i x| ≤ D * B
    rw [D1.cc_d1_add (hf.differentiable (by simp) _) (hg.differentiableAt (by norm_num))]
    have hg₁ := (D1.cc_abs_d1_le_one g x i).trans (h₁ m hm s hs C hC x hx ht)
    rw [pow_one] at hg₁
    have hβD := mul_le_mul (le_abs_self D₁) hβ hβ0 (abs_nonneg D₁)
    exact (abs_add_le _ _).trans ((add_le_add (hfirst i) (hg₁.trans hβD)).trans (by
      dsimp [D]
      nlinarith [mul_nonneg (abs_nonneg (K 0)) (sub_nonneg.mpr hB),
        mul_nonneg (abs_nonneg D₂) hB0]))
  · intro i j
    rw [hsecond]
    have hg₂ := (D1.cc_abs_d1d1_le g x j i hg).trans (h₂ m hm s hs C hC x hx ht)
    have hβD := mul_le_mul (le_abs_self D₂) (pow_le_pow_left₀ hβ0 hβ 2)
      (sq_nonneg _) (abs_nonneg D₂)
    exact hg₂.trans (hβD.trans (by
      dsimp [D]
      nlinarith [mul_nonneg (abs_nonneg (K 0)) (sq_nonneg B),
        mul_nonneg (abs_nonneg D₁) (sq_nonneg B)]))

noncomputable def conjugatePotential {n : ℕ} (g : MetricField n) (L : Op n)
    (b : E n → ℝ) (x : E n) : ℂ :=
  let a := ((n : ℝ) - 2) / 2
  L.c x + (a : ℂ) * (lap g b x : ℝ) -
    (a : ℂ) ^ 2 * gradPairComplex g b (fun y => (b y : ℂ)) x

theorem lapComplex_conjugate_factor {n : ℕ} {g : MetricField n} {L : Op n}
    {b : E n → ℝ} {u : E n → ℂ} {x : E n} (hG : (g x).PosDef)
    (hsym : (g x).transpose = g x)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hp : L.a x = cplx (g x)⁻¹) (hb : ContDiffAt ℝ 2 b x) (hu : ContDiffAt ℝ 2 u x) :
    let a := ((n : ℝ) - 2) / 2
    lapComplex (D1.ccConf g b) (fun y => expWeight a b y * u y) x =
      expWeight (a + 2) b x *
        (-L.app u x + driftComplex (normalizedDrift g L) u x + conjugatePotential g L b x * u x) := by
  dsimp only
  let a : ℝ := ((n : ℝ) - 2) / 2
  let v : E n → ℂ := fun y => expWeight a b y * u y
  have hv : ContDiffAt ℝ 2 v x :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((contDiffAt_const (c := a)).mul hb).exp).mul hu
  have he : expWeight 2 b x * expWeight a b x = expWeight (a + 2) b x := by
    unfold expWeight
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_mul, add_comm (2 * b x)]
  have he' (y : E n) : expWeight (-a) b y * (expWeight a b y * u y) = u y := by
    rw [← mul_assoc]
    unfold expWeight
    rw [← Complex.ofReal_mul, ← Real.exp_add, ← add_mul, neg_add_cancel, zero_mul, Real.exp_zero]
    simp
  have h := conformal_conjugation hG hsym hg hp hb hv
  dsimp only at h
  change expWeight (a + 2) b x * L.app (fun y => expWeight (-a) b y * (expWeight a b y * u y)) x =
    -lapComplex (D1.ccConf g b) v x + _ at h
  simp_rw [he'] at h
  change lapComplex (D1.ccConf g b) v x = _
  unfold v at h
  rw [driftComplex_mul_expWeight _ hb (hu.differentiableAt (by norm_num))] at h
  change expWeight (a + 2) b x * L.app u x = -lapComplex _ _ _ + expWeight 2 b x * _ at h
  unfold conjugatePotential
  have eqn :
      expWeight 2 b x *
          (expWeight a b x * (driftComplex (normalizedDrift g L) u x +
            (a : ℂ) * driftComplex (normalizedDrift g L) (fun y => (b y : ℂ)) x * u x) +
          (L.c x + (a : ℂ) * (lap g b x : ℝ) -
            (a : ℂ) ^ 2 * gradPairComplex g b (fun y => (b y : ℂ)) x -
            (a : ℂ) * driftComplex (normalizedDrift g L) (fun y => (b y : ℂ)) x) *
          (expWeight a b x * u x)) =
        expWeight (a + 2) b x *
          (driftComplex (normalizedDrift g L) u x +
            (L.c x + (a : ℂ) * (lap g b x : ℝ) -
            (a : ℂ) ^ 2 * gradPairComplex g b (fun y => (b y : ℂ)) x) * u x) := by
    rw [← he]
    ring
  rw [eqn] at h
  change lapComplex (D1.ccConf g b) (fun y => expWeight a b y * u y) x = _
  change _ = expWeight (a + 2) b x * (-L.app u x + _ +
    (L.c x + (a : ℂ) * (lap g b x : ℝ) - (a : ℂ) ^ 2 * gradPairComplex g b (fun y => (b y : ℂ)) x) * u x)
  linear_combination h

private theorem complex_sum_norm_bound {n : ℕ} {v : Fin n → ℂ} {B : ℝ}
    (h : ∀ i, ‖v i‖ ≤ B) : ‖∑ i, v i‖ ≤ n * B := by
  calc
    ‖∑ i, v i‖ ≤ ∑ i, ‖v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => h i
    _ = n * B := by simp

theorem driftComplex_bound {n : ℕ} {Z : E n → Fin n → ℂ} {u : E n → ℂ}
    {x : E n} {B V : ℝ} (hB : 0 ≤ B) (hZ : ∀ i, ‖Z x i‖ ≤ B)
    (hu : ∀ i, ‖d1 u i x‖ ≤ V) :
    ‖driftComplex Z u x‖ ≤ ((n : ℝ) * B) * V := by
  unfold driftComplex
  rw [mul_assoc]
  exact complex_sum_norm_bound fun i => by
    rw [norm_mul]
    exact mul_le_mul (hZ i) (hu i) (norm_nonneg _) hB

theorem conjugatePotential_bound {n : ℕ} (M T D U : ℝ)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (g : MetricField n) (L : Op n) (b : E n → ℝ) (x : E n) (B : ℝ),
      1 ≤ B → ContDiffAt ℝ 2 b x →
      (∀ i j, |(g x)⁻¹ i j| ≤ M) → (∀ i, |christoffelTrace g x i| ≤ T) →
      (∀ i, |d1 b i x| ≤ D * B) → (∀ i j, |d2 b i j x| ≤ D * B ^ 2) →
      ‖L.c x‖ ≤ U → ‖conjugatePotential g L b x‖ ≤ H * B ^ 2 := by
  let a : ℝ := ((n : ℝ) - 2) / 2
  let N : ℝ := n
  let ML := N ^ 2 * M * D + N * T * D
  let MG := N ^ 2 * M * D ^ 2
  refine ⟨U + |a| * ML + |a| ^ 2 * MG, by positivity, ?_⟩
  intro g L b x B hB hb hI hΓ hb₁ hb₂ hc
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hd₁ (i : Fin n) : ‖d1 (fun y => (b y : ℂ)) i x‖ ≤ D * B := by
    rw [IH.d1_ofReal (hb.differentiableAt (by norm_num)), Complex.norm_real, Real.norm_eq_abs]
    exact hb₁ i
  have hd₂ (i j : Fin n) : ‖d2 (fun y => (b y : ℂ)) i j x‖ ≤ D * B ^ 2 := by
    rw [d2_ofReal hb, Complex.norm_real, Real.norm_eq_abs]
    exact hb₂ i j
  have hLap : ‖(lap g b x : ℂ)‖ ≤ ML * B ^ 2 := by
    rw [← lapComplex_ofReal g hb]
    unfold lapComplex
    apply (norm_sub_le _ _).trans
    have h2 : ‖∑ i, ∑ j, ((g x)⁻¹ i j : ℂ) * d2 (fun y => (b y : ℂ)) i j x‖ ≤
        N * (N * (M * (D * B ^ 2))) :=
      complex_sum_norm_bound fun i => complex_sum_norm_bound fun j => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hI i j) (hd₂ i j) (norm_nonneg _) hM
    have h1 : ‖∑ i, (christoffelTrace g x i : ℂ) * d1 (fun y => (b y : ℂ)) i x‖ ≤
        N * (T * (D * B ^ 2)) :=
      complex_sum_norm_bound fun i => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hBB : B ≤ B ^ 2 := by nlinarith
        exact mul_le_mul (hΓ i) ((hd₁ i).trans (mul_le_mul_of_nonneg_left hBB hD))
          (norm_nonneg _) hT
    refine (add_le_add h2 h1).trans ?_
    dsimp [ML]
    ring_nf
    exact le_rfl
  have hGrad : ‖gradPairComplex g b (fun y => (b y : ℂ)) x‖ ≤ MG * B ^ 2 := by
    unfold gradPairComplex
    have hVec (i : Fin n) : |gradVec g b x i| ≤ N * (M * (D * B)) := by
      unfold gradVec
      exact D1.cc_abs_sum_le fun j => D1.cc_abs_mul_le (hI i j) (hb₁ j)
    have hh : ‖∑ i, (gradVec g b x i : ℂ) * d1 (fun y => (b y : ℂ)) i x‖ ≤
        N * (N * (M * (D * B)) * (D * B)) := by
      apply complex_sum_norm_bound
      intro i
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hVec i) (hd₁ i) (norm_nonneg _) (by positivity)
    refine hh.trans ?_
    dsimp [MG]
    ring_nf
    exact le_rfl
  unfold conjugatePotential
  change ‖L.c x + (a : ℂ) * (lap g b x : ℝ) -
      (a : ℂ) ^ 2 * gradPairComplex g b (fun y => (b y : ℂ)) x‖ ≤ _
  apply (norm_sub_le _ _).trans
  have hC : ‖L.c x‖ ≤ U * B ^ 2 := by
    refine hc.trans ?_
    nth_rw 1 [← mul_one U]
    exact mul_le_mul_of_nonneg_left (one_le_pow₀ hB) hU
  have h₁ := (norm_add_le _ _).trans (add_le_add hC
    (show ‖(a : ℂ) * (lap g b x : ℝ)‖ ≤ |a| * (ML * B ^ 2) by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hLap (abs_nonneg _)))
  have h₂ : ‖(a : ℂ) ^ 2 * gradPairComplex g b (fun y => (b y : ℂ)) x‖ ≤
      |a| ^ 2 * (MG * B ^ 2) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hGrad (sq_nonneg _)
  refine (add_le_add h₁ h₂).trans ?_
  ring_nf
  exact le_rfl

end LocalCalderon.Thm21.Geom.Energy
