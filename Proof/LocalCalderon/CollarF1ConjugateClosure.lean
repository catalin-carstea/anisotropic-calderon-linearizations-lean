module

public import Proof.LocalCalderon.CollarF1ConjugateDensity
public import Proof.LocalCalderon.CollarF1ConjugateLowerOrder
public import Proof.LocalCalderon.CollarF1PrincipalEnergy
public import Proof.LocalCalderon.CollarF1SmoothReduction
import Proof.LocalCalderon.GlobalPatchBasic
import Proof.LocalCalderon.InteriorH2Calc
import Proof.LocalCalderon.CollarCurvJet
import Proof.LocalCalderon.CollarF2Density
import Proof.LocalCalderon.CollarF2EnergyInput
import Proof.LocalCalderon.ProductUCPEquiv
import Proof.LocalCalderon.PropGermInterp
import Proof.LocalCalderon.CollarCurv
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarD4ShortDist
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.CollarD1Radius
import Proof.LocalCalderon.ENodeGlueMetric
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set Filter MeasureTheory Trace
open scoped ContDiff Topology ENNReal Matrix
variable {n : ℕ}
set_option maxHeartbeats 1000000

private theorem lapComplex_congr {g : MetricField n} {u v : E n → ℂ} {x : E n}
    (h : u =ᶠ[𝓝 x] v) : lapComplex g u x = lapComplex g v x := by
  unfold lapComplex
  have hd (i j : Fin n) : d2 u i j x = d2 v i j x := by
    have hh : (fun z => fderiv ℝ u z (axis j)) =ᶠ[𝓝 x]
        fun z => fderiv ℝ v z (axis j) := by
      filter_upwards [h.eventuallyEq_nhds] with z hz
      rw [hz.fderiv_eq (𝕜 := ℝ)]
    unfold d2
    rw [hh.fderiv_eq (𝕜 := ℝ)]
  simp only [hd, d1, h.fderiv_eq (𝕜 := ℝ)]

private theorem lapComplex_const_mul {g : MetricField n} {u : E n → ℂ} {x : E n} (c : ℂ) :
    lapComplex g (fun y => c * u y) x = c * lapComplex g u x := by
  have hd (i j : Fin n) : d2 (fun y => c * u y) i j x = c * d2 u i j x := by
    change d1 (fun y => d1 (fun z => c * u z) j y) i x = _
    simp only [IH.d1_const_mul]
    rfl
  unfold lapComplex
  simp only [hd, IH.d1_const_mul, mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

def conjugateForcing {n : ℕ} (g : MetricField n) (L : Op n) (b : E n → ℝ)
    (u : E n → ℂ) (x : E n) : ℂ :=
  -L.app u x + driftComplex (normalizedDrift g L) u x + conjugatePotential g L b x * u x

private theorem conjugateTest_lap_fst {C : Collar n} {m : ℕ} {s : ℝ} {p : P n}
    {u v : P n → ℂ} {L : Op n} {Kc : ℝ} (hs : 0 < s) (hx : p.1 ∈ C.Ωc)
    (hL : C.NormOp 0 Kc L) (hu : ContDiff ℝ ∞ u)
    (hv : v =ᶠ[𝓝 p] conjugateTest (((n : ℝ) - 2) / 2) (collarLogScale C m s) u) :
    let a := ((n : ℝ) - 2) / 2
    let b := collarLogScale C m s
    lapComplex (C.h m s 0) (fun x => v (x, p.2)) p.1 =
      (Real.exp (a * (b p.1 + b p.2) + 2 * b p.1) : ℂ) *
        conjugateForcing (C.gm 0) L b (fun x => u (x, p.2)) p.1 := by
  dsimp only
  let a := ((n : ℝ) - 2) / 2
  let b := collarLogScale C m s
  let f := fun x => u (x, p.2)
  have he : (fun x => v (x, p.2)) =ᶠ[𝓝 p.1]
      fun x => expWeight a b p.2 * (expWeight a b x * f x) := by
    have ht : Tendsto (fun x : E n => (x, p.2)) (𝓝 p.1) (𝓝 p) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [ht.eventually hv] with x hx
    change v (x, p.2) = expWeight a b x * expWeight a b p.2 * f x at hx
    rw [hx, mul_comm (expWeight a b x), mul_assoc]
  have hpx := C.gm_posDef 0 p.1 (C.Ωc_sub hx)
  have hsym := (Matrix.isHermitian_iff_isSymm.mp hpx.isHermitian).eq
  have hg (i j : Fin n) := ((C.gm_smooth 0 i j).contDiffAt (C.Ω.isOpen.mem_nhds
    (C.Ωc_sub hx))).differentiableAt (by simp)
  have hbc := (contDiffAt_collarLogScale C m hs hx).of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hfc : ContDiffAt ℝ 2 f p.1 :=
    (hu.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (by simp)
  rw [lapComplex_congr he, lapComplex_const_mul, h_eq_conformal C m hs,
    lapComplex_conjugate_factor hpx hsym hg (hL _ (C.Ωc_sub hx)).1 hbc hfc]
  change expWeight a b p.2 * (expWeight (a + 2) b p.1 * _) = _
  rw [← mul_assoc]
  congr 1
  unfold expWeight
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

private theorem conjugateTest_lap_snd {C : Collar n} {m : ℕ} {s : ℝ} {p : P n}
    {u v : P n → ℂ} {L : Op n} {Kc : ℝ} (hs : 0 < s) (hy : p.2 ∈ C.Ωc)
    (hL : C.NormOp 1 Kc L) (hu : ContDiff ℝ ∞ u)
    (hv : v =ᶠ[𝓝 p] conjugateTest (((n : ℝ) - 2) / 2) (collarLogScale C m s) u) :
    let a := ((n : ℝ) - 2) / 2
    let b := collarLogScale C m s
    lapComplex (C.h m s 1) (fun y => v (p.1, y)) p.2 =
      (Real.exp (a * (b p.1 + b p.2) + 2 * b p.2) : ℂ) *
        conjugateForcing (C.gm 1) L b (fun y => u (p.1, y)) p.2 := by
  dsimp only
  let a := ((n : ℝ) - 2) / 2
  let b := collarLogScale C m s
  let f := fun y => u (p.1, y)
  have he : (fun y => v (p.1, y)) =ᶠ[𝓝 p.2]
      fun y => expWeight a b p.1 * (expWeight a b y * f y) := by
    have ht : Tendsto (fun y : E n => (p.1, y)) (𝓝 p.2) (𝓝 p) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [ht.eventually hv] with y hy
    change v (p.1, y) = expWeight a b p.1 * expWeight a b y * f y at hy
    rw [hy, mul_assoc]
  have hpy := C.gm_posDef 1 p.2 (C.Ωc_sub hy)
  have hsym := (Matrix.isHermitian_iff_isSymm.mp hpy.isHermitian).eq
  have hg (i j : Fin n) := ((C.gm_smooth 1 i j).contDiffAt (C.Ω.isOpen.mem_nhds
    (C.Ωc_sub hy))).differentiableAt (by simp)
  have hbc := (contDiffAt_collarLogScale C m hs hy).of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hfc : ContDiffAt ℝ 2 f p.2 :=
    (hu.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp)
  rw [lapComplex_congr he, lapComplex_const_mul, h_eq_conformal C m hs,
    lapComplex_conjugate_factor hpy hsym hg (hL _ (C.Ωc_sub hy)).1 hbc hfc]
  change expWeight a b p.1 * (expWeight (a + 2) b p.2 * _) = _
  rw [← mul_assoc]
  congr 1
  unfold expWeight
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

private theorem pair_deriv_norm_bound (J : P n →L[ℝ] ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i, ‖J (axisLeft i)‖ ≤ B) (hy : ∀ i, ‖J (axisRight i)‖ ≤ B) :
    ‖J‖ ≤ (2 * n : ℝ) * B := by
  apply J.opNorm_le_bound (by positivity)
  intro p
  have hp : p = (∑ i, p.1 i • axisLeft i) + (∑ i, p.2 i • axisRight i) := by
    apply Prod.ext
    · simpa [axisLeft, axisRight, Prod.fst_sum, Prod.smul_fst] using (D1.cc_sum_axis p.1).symm
    · simpa [axisLeft, axisRight, Prod.snd_sum, Prod.smul_snd] using (D1.cc_sum_axis p.2).symm
  have hcoord (i : Fin n) : |p.1 i| ≤ ‖p‖ ∧ |p.2 i| ≤ ‖p‖ := by
    rw [Prod.norm_def]
    exact ⟨(D1.cc_abs_apply_le _ _).trans (le_max_left _ _),
      (D1.cc_abs_apply_le _ _).trans (le_max_right _ _)⟩
  have hh (q : Fin n → ℝ) (A : Fin n → P n) (hq : ∀ i, |q i| ≤ ‖p‖)
      (hA : ∀ i, ‖J (A i)‖ ≤ B) :
      ‖∑ i, q i • J (A i)‖ ≤ (n : ℝ) * (‖p‖ * B) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, ‖p‖ * B := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hq i) (hA i) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp
  conv_lhs => rw [hp]
  simp only [map_add, map_sum, map_smul]
  refine (norm_add_le _ _).trans ((add_le_add
    (hh _ _ (fun i => (hcoord i).1) hx) (hh _ _ (fun i => (hcoord i).2) hy)).trans ?_)
  ring_nf
  exact le_rfl

private theorem gInner_grad_eq (G : MetricField n) (f : E n → ℝ) (x : E n)
    (hG : (G x).PosDef) :
    gInner G x (gradVec G f x) (gradVec G f x) =
      (fun i => d1 f i x) ⬝ᵥ (G x)⁻¹.mulVec (fun i => d1 f i x) := by
  have h := D1.cc_gIn_grad G f x hG.det_pos.ne'
    (Matrix.isHermitian_iff_isSymm.mp hG.isHermitian).eq (D1.ccGrad G f x)
  unfold gIn at h
  simp only [D1.cc_grad_apply] at h
  unfold gradVec
  rw [h, D1.cc_fderiv_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [D1.cc_grad_apply]
    simp [Matrix.mulVec, dotProduct, mul_comm]

private theorem gInner_grad_lower {G : MetricField n} {f : E n → ℝ} {x : E n}
    (hG : (G x).PosDef) {A : ℝ} (hA : 0 ≤ A)
    (hInv : ∀ w, A * (w ⬝ᵥ w) ≤ w ⬝ᵥ (G x)⁻¹.mulVec w) (i : Fin n) :
    A * (d1 f i x) ^ 2 ≤ gInner G x (gradVec G f x) (gradVec G f x) := by
  rw [gInner_grad_eq G f x hG]
  refine (mul_le_mul_of_nonneg_left ?_ hA).trans (hInv _)
  simp only [dotProduct, ← pow_two]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (d1 f j x)) (Finset.mem_univ i)

private theorem conjugateForcing_sq_bound {g : MetricField n} {L : Op n} {b : E n → ℝ}
    {u : E n → ℂ} {x : E n} {B T H V : ℝ} (_hB : 0 ≤ B) (hT : 0 ≤ T) (_hH : 0 ≤ H)
    (_hV : 0 ≤ V) (hZ : ∀ i, ‖normalizedDrift g L x i‖ ≤ T)
    (hu : ∀ i, ‖d1 u i x‖ ≤ V) (hPot : ‖conjugatePotential g L b x‖ ≤ H * B ^ 2) :
    ‖conjugateForcing g L b u x‖ ^ 2 ≤
      3 * (‖L.app u x‖ ^ 2 + ((n : ℝ) * T) ^ 2 * V ^ 2 +
        H ^ 2 * B ^ 4 * ‖u x‖ ^ 2) := by
  have hD := driftComplex_bound hT hZ hu
  have hP : ‖conjugatePotential g L b x * u x‖ ≤ (H * B ^ 2) * ‖u x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hPot (norm_nonneg _)
  have h := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le (-L.app u x) _).trans (add_le_add (norm_neg _).le hD)) hP)
  change ‖conjugateForcing g L b u x‖ ≤ _ at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  refine hsq.trans ?_
  nlinarith [sq_nonneg (‖L.app u x‖ - ((n : ℝ) * T) * V),
    sq_nonneg (‖L.app u x‖ - (H * B ^ 2) * ‖u x‖),
    sq_nonneg (((n : ℝ) * T) * V - (H * B ^ 2) * ‖u x‖)]

private theorem scaled_error_bound {β d η D M : ℝ} (hβ : 0 < β) (hd : 0 < d) (_hη : 0 ≤ η)
    (hb : β⁻¹ ≤ η) (hs : d * β ^ 2 ≤ 1) :
    D ^ 2 + β ^ 4 * M ^ 2 ≤ η * (β * (D ^ 2 + d⁻¹ ^ 2 * M ^ 2)) := by
  have hηβ : 1 ≤ η * β := by rwa [inv_eq_one_div, div_le_iff₀ hβ] at hb
  have hδ : β ^ 2 ≤ d⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hd]
    rwa [mul_comm]
  have hδ2 := pow_le_pow_left₀ (sq_nonneg β) hδ 2
  have he : β ^ 4 * M ^ 2 ≤ d⁻¹ ^ 2 * M ^ 2 := by
    rw [show β ^ 4 = (β ^ 2) ^ 2 by ring]
    gcongr
  calc
    _ ≤ D ^ 2 + d⁻¹ ^ 2 * M ^ 2 := add_le_add_right he _
    _ = 1 * (D ^ 2 + d⁻¹ ^ 2 * M ^ 2) := (one_mul _).symm
    _ ≤ (η * β) * (D ^ 2 + d⁻¹ ^ 2 * M ^ 2) :=
      mul_le_mul_of_nonneg_right hηβ (by positivity)
    _ = _ := mul_assoc _ _ _

private theorem norm_d1_left_le {u : P n → ℂ} {p : P n} (hu : DifferentiableAt ℝ u p) (i : Fin n) :
    ‖d1 (fun x => u (x, p.2)) i p.1‖ ≤ ‖fderiv ℝ u p‖ := by
  rw [PU.d1_slice_fst hu]
  simpa [PU.pd, PU.dirv, axisLeft, Prod.norm_def, PG.norm_axis] using
    (fderiv ℝ u p).le_opNorm (axisLeft i)

private theorem norm_d1_right_le {u : P n → ℂ} {p : P n} (hu : DifferentiableAt ℝ u p) (i : Fin n) :
    ‖d1 (fun y => u (p.1, y)) i p.2‖ ≤ ‖fderiv ℝ u p‖ := by
  rw [PU.d1_slice_snd hu]
  simpa [PU.pd, PU.dirv, axisRight, Prod.norm_def, PG.norm_axis] using
    (fderiv ℝ u p).le_opNorm (axisRight i)

private theorem principal_laplace_density_eq {C : Collar n} {m : ℕ} {s : ℝ} {p : P n}
    {u v : P n → ℂ} {L₁ L₂ : Op n} {Kc : ℝ} (hs : 0 < s) (hx : p.1 ∈ C.Ωc) (hy : p.2 ∈ C.Ωc)
    (h₁ : C.NormOp 0 Kc L₁) (h₂ : C.NormOp 1 Kc L₂) (hu : ContDiff ℝ ∞ u)
    (hv : v =ᶠ[𝓝 p] conjugateTest (((n : ℝ) - 2) / 2) (collarLogScale C m s) u) :
    let b := collarLogScale C m s
    let X := Real.exp (2 * b p.1)
    let Y := Real.exp (2 * b p.2)
    let ρ := Jg (C.gm 0) p.1 * Jg (C.gm 1) p.2
    principalLaplaceDensity C m s v p = C.W₀ m s p * ρ *
      ((X / Y) * ‖conjugateForcing (C.gm 0) L₁ b (fun x => u (x, p.2)) p.1‖ ^ 2 +
       (Y / X) * ‖conjugateForcing (C.gm 1) L₂ b (fun y => u (p.1, y)) p.2‖ ^ 2) := by
  dsimp only
  unfold principalLaplaceDensity
  dsimp only
  rw [conjugateTest_lap_fst hs hx h₁ hu hv, conjugateTest_lap_snd hs hy h₂ hu hv]
  rw [h_eq_conformal C m hs 0, h_eq_conformal C m hs 1, Jg_ccConf, Jg_ccConf]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
  let b := collarLogScale C m s
  have e₁ : Real.exp (2 * (b p.1 - b p.2)) = Real.exp (2 * b p.1) / Real.exp (2 * b p.2) := by
    rw [← Real.exp_sub, mul_sub]
  have e₂ : Real.exp (2 * (b p.2 - b p.1)) = Real.exp (2 * b p.2) / Real.exp (2 * b p.1) := by
    rw [← Real.exp_sub, mul_sub]
  rw [← e₁, ← e₂, ← conjugate_volume_first (n := n), ← conjugate_volume_second (n := n)]
  ring

private theorem smooth_outputDensity_eq (C : Collar n) (m : ℕ) (s : ℝ)
    (L₁ L₂ : Op n) {u : P n → ℂ} {p : P n} (hu : ContDiffAt ℝ 2 u p) :
    outputDensity C m s L₁ L₂ p (u p, fderiv ℝ u p, fderiv ℝ (fderiv ℝ u) p) =
      ENNReal.ofReal (C.W₀ m s p * (‖L₁.app (fun x => u (x, p.2)) p.1‖ ^ 2 +
        ‖L₂.app (fun y => u (p.1, y)) p.2‖ ^ 2)) := by
  unfold outputDensity
  rw [factorJetLinear_apply L₁ Prod.fst, factorJetLinear_apply L₂ Prod.snd,
    factorJet_left_smooth L₁ hu, factorJet_right_smooth L₂ hu]
  rfl

private theorem ratio_exp_bound {X Y r P : ℝ} (_hr : 0 < r) (_hX : 0 < X) (hY : 0 < Y)
    (hP : 0 ≤ P) (hx : X ≤ P * r ^ 2) (hy : r ^ 2 ≤ P * Y) :
    X / Y ≤ P ^ 2 := by
  rw [div_le_iff₀ hY]
  calc
    X ≤ P * r ^ 2 := hx
    _ ≤ P * (P * Y) := mul_le_mul_of_nonneg_left hy hP
    _ = _ := by ring

private theorem conjugate_laplace_pointwise (K : ℕ → ℝ) (Kc : ℝ) :
    ∃ F : ℝ, 0 < F ∧ ∀ η ∈ Ioc (0 : ℝ) 1,
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ L₁ L₂ : Op n, C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (u v : P n → ℂ), ContDiff ℝ ∞ u →
      ∀ p ∈ C.Ωs m s,
        v =ᶠ[𝓝 p] conjugateTest (((n : ℝ) - 2) / 2) (collarLogScale C m s) u →
        let J := (u p, fderiv ℝ u p, fderiv ℝ (fderiv ℝ u) p)
        ENNReal.ofReal (principalLaplaceDensity C m s v p) ≤
          ENNReal.ofReal F * outputDensity C m s L₁ L₂ p J +
            ENNReal.ofReal (F * η) * inputDensity C m s p J := by
  obtain ⟨T, hT, hTbound⟩ := collar_normalized_drift_bound (n := n) K Kc
  obtain ⟨D, hD, hDjet⟩ := collar_logScale_jet (n := n) K
  let M := D1.ccQ K
  let G := (n : ℝ) ^ 2 * M * D1.ccΓB n M
  have hM : 0 ≤ M := by dsimp [M, D1.ccQ]; positivity
  have hG : 0 ≤ G := by dsimp [G, D1.ccΓB]; positivity
  obtain ⟨H, hH, hHbound⟩ := conjugatePotential_bound (n := n) M G D |Kc| hM hG hD (abs_nonneg _)
  let P := Real.exp (2 * K 0 ^ 2 + 4)
  let U := (1 + (n : ℝ) ^ 2 * |K 0|) ^ n
  let V := 1 + ((n : ℝ) * T) ^ 2 + H ^ 2
  let F := 6 * U * P ^ 2 * V
  have hP : 0 < P := Real.exp_pos _
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 1 ≤ V := by dsimp [V]; nlinarith [sq_nonneg ((n : ℝ) * T), sq_nonneg H]
  have hVp : 0 < V := zero_lt_one.trans_le hV
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨F, hF, fun η hη => ?_⟩
  have hη0 : 0 < η := hη.1
  obtain ⟨ms, hscales⟩ := D4Local.energy_scales_small (n := n) K (η / 2) (by positivity)
  obtain ⟨me, hend⟩ := conjugation_endpoint_scales (n := n) K
  obtain ⟨md, hdist⟩ := short_dist (n := n) K (1 / 2) (by norm_num)
  refine ⟨2 + ms + me + md, fun m hm s hs C hC L₁ L₂ h₁ h₂ u v hu p hp hv => ?_⟩
  dsimp only
  let r := C.r m s p.2
  let β := C.β m s p.2
  let d := C.d p.1 p.2
  let b := collarLogScale C m s
  let W := C.W₀ m s p
  let ρ := Jg (C.gm 0) p.1 * Jg (C.gm 1) p.2
  let X := Real.exp (2 * b p.1)
  let Y := Real.exp (2 * b p.2)
  have hr : 0 < r := D1.cc_r_pos C m hs.1 _
  have hW : 0 ≤ W := by dsimp [W, Collar.W₀]; exact Real.rpow_nonneg (by linarith [hp.2.2.1]) _
  have hne : p.1 ≠ p.2 := by
    intro he
    have hz : C.ell m s p = 0 := by
      rw [Collar.ell, cdist, he, BG.cedist_self _ (CutReg.Y_sub_Ωc C (interior_subset hp.1))]
      simp
    linarith [hp.2.2.1]
  have hnear : p ∈ C.Near m s := ⟨interior_subset hp.1, hne,
    hp.2.2.2.le.trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ C.z m s p.2 := Real.rpow_nonneg hr.le _
      linarith))⟩
  obtain ⟨hx, hy, htx, hty, hrxy, hryx, hβx⟩ := hend m (by omega) s hs C hC p hnear
  obtain ⟨hβ, hβinv, hsmall⟩ := hscales m (by omega) s hs C hC p hnear
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hdist' := abs_le.mp (hdist m (by omega) s hs C hC p hnear)
  have hd : 0 < d := by
    by_contra! hd
    have hbad := div_nonpos_of_nonpos_of_nonneg hd hr.le
    change d / r ≤ 0 at hbad
    have hle : C.ell m s p - d / r ≤ (1 / 2) * (d / r) := hdist'.2
    linarith [hp.2.2.1, hle]
  have hdle : d ≤ 2 * C.ell m s p * r := by
    have hl : -((1 / 2) * (d / r)) ≤ C.ell m s p - d / r := hdist'.1
    have hh : d / r ≤ 2 * C.ell m s p := by linarith
    exact (div_le_iff₀ hr).mp hh
  have hdsmall : d * β ^ 2 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hdle (sq_nonneg β)
    change C.ell m s p * r * β ^ 2 ≤ η / 2 at hsmall
    nlinarith [hη.2]
  have hβeta : β⁻¹ ≤ η := hβinv.trans (by linarith [hη.1])
  obtain ⟨hX, hY⟩ := exp_collarLogScale_endpoint_bounds K C hC m hs.1 (C.Ωc_sub hx) (C.Ωc_sub hy)
    hrxy hryx
  have hrat₁ : X / Y ≤ P ^ 2 := ratio_exp_bound hr (Real.exp_pos _) (Real.exp_pos _) hP.le hX.2 hY.1
  have hrat₂ : Y / X ≤ P ^ 2 := ratio_exp_bound hr (Real.exp_pos _) (Real.exp_pos _) hP.le hY.2 hX.1
  have hρ' := Trace.normalized_density_bounds C hC (C.Ωc_sub hx) (C.Ωc_sub hy)
  have hρ0 : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hρU : ρ ≤ U := hρ'.2.1.trans (by
    dsimp [U]
    have hK := D4Local.K0_pos C hC
    gcongr
    exact le_abs_self _)
  have hpotential (j : Fin 2) (L : Op n) (hL : C.NormOp j Kc L) (x : E n) (hx : x ∈ C.Ωc)
      (ht : C.t x ≤ 1 / 16) (hβx : C.β m s x ≤ 2 * β) :
      ‖conjugatePotential (C.gm j) L b x‖ ≤ H * β ^ 2 := by
    have hjet := collar_original_metric_jet K C hC j (C.Ωc_sub hx)
    obtain ⟨hb₁, hb₂⟩ := hDjet m (by omega) s hs C hC x hx ht β hβ hβx
    exact hHbound (C.gm j) L b x β hβ ((contDiffAt_collarLogScale C m hs.1 hx).of_le (by simp))
      hjet.2.2.2.1 (christoffelTrace_bound hjet) hb₁ hb₂
      (((hL x (C.Ωc_sub hx)).2.2).trans (le_abs_self _))
  let J := fderiv ℝ u p
  let A₁ := ‖L₁.app (fun x => u (x, p.2)) p.1‖ ^ 2
  let A₂ := ‖L₂.app (fun y => u (p.1, y)) p.2‖ ^ 2
  let M₀ := ‖u p‖
  let B₀ := ‖J‖ ^ 2 + β ^ 4 * M₀ ^ 2
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hA₁ : 0 ≤ A₁ := sq_nonneg _
  have hA₂ : 0 ≤ A₂ := sq_nonneg _
  have hβyy : C.β m s p.2 ≤ 2 * β := by change β ≤ _; linarith
  have hc₁ := conjugateForcing_sq_bound hβ0.le hT hH (norm_nonneg J)
    (hTbound C hC 0 L₁ h₁ p.1 (C.Ωc_sub hx)) (norm_d1_left_le (hu.differentiable (by simp) _ ))
    (hpotential 0 L₁ h₁ p.1 hx htx hβx)
  have hc₂ := conjugateForcing_sq_bound hβ0.le hT hH (norm_nonneg J)
    (hTbound C hC 1 L₂ h₂ p.2 (C.Ωc_sub hy)) (norm_d1_right_le (hu.differentiable (by simp) _ ))
    (hpotential 1 L₂ h₂ p.2 hy hty hβyy)
  have hbound (A : ℝ) (hA : 0 ≤ A) :
      3 * (A + ((n : ℝ) * T) ^ 2 * ‖J‖ ^ 2 + H ^ 2 * β ^ 4 * M₀ ^ 2) ≤
        3 * V * (A + B₀) := by
    dsimp [V, B₀]
    nlinarith [mul_nonneg (sq_nonneg ((n : ℝ) * T)) hA, mul_nonneg (sq_nonneg H) hA,
      mul_nonneg (sq_nonneg H) (sq_nonneg ‖J‖),
      mul_nonneg (sq_nonneg ((n : ℝ) * T)) (mul_nonneg (by positivity : 0 ≤ β ^ 4) (sq_nonneg M₀)),
      mul_nonneg (by positivity : 0 ≤ β ^ 4) (sq_nonneg M₀)]
  have hB := scaled_error_bound hβ0 hd hη.1.le hβeta hdsmall (D := ‖J‖) (M := M₀)
  rw [smooth_outputDensity_eq C m s L₁ L₂ (hu.contDiffAt.of_le (by simp)), inputDensity]
  change ENNReal.ofReal _ ≤ ENNReal.ofReal F * ENNReal.ofReal (W * (A₁ + A₂)) +
    ENNReal.ofReal (F * η) * ENNReal.ofReal (W * β * (‖J‖ ^ 2 + d⁻¹ ^ 2 * M₀ ^ 2))
  rw [← ENNReal.ofReal_mul hF.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ F * η),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [principal_laplace_density_eq hs.1 hx hy h₁ h₂ hu hv]
  change W * ρ * ((X / Y) * ‖_‖ ^ 2 + (Y / X) * ‖_‖ ^ 2) ≤ _
  calc
    _ ≤ W * U * (P ^ 2 * (3 * V * (A₁ + B₀)) + P ^ 2 * (3 * V * (A₂ + B₀))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hρU hW) _ (by positivity) (by positivity)
      exact add_le_add (mul_le_mul hrat₁ (hc₁.trans (hbound _ hA₁)) (sq_nonneg _) (sq_nonneg _))
        (mul_le_mul hrat₂ (hc₂.trans (hbound _ hA₂)) (sq_nonneg _) (sq_nonneg _))
    _ ≤ F * (W * (A₁ + A₂)) + (F * η) * (W * β * (‖J‖ ^ 2 + d⁻¹ ^ 2 * M₀ ^ 2)) := by
      have hh := mul_le_mul_of_nonneg_left hB (mul_nonneg hF.le hW)
      dsimp [F] at hh ⊢
      nlinarith [mul_nonneg (by positivity : 0 ≤ W * U * P ^ 2 * V) (add_nonneg hA₁ hA₂)]

private theorem norm_sq_d1_re_im {f : E n → ℂ} {x : E n} (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    ‖d1 f i x‖ ^ 2 = (d1 (fun y => (f y).re) i x) ^ 2 + (d1 (fun y => (f y).im) i x) ^ 2 := by
  have hr : d1 (fun y => (f y).re) i x = (d1 f i x).re := by
    unfold d1
    exact congrArg (fun L : E n →L[ℝ] ℝ => L (axis i))
      (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have hi : d1 (fun y => (f y).im) i x = (d1 f i x).im := by
    unfold d1
    exact congrArg (fun L : E n →L[ℝ] ℝ => L (axis i))
      (Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [hr, hi, Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem d1_conjugate_slice {a : ℝ} {b : E n → ℝ} {f g : E n → ℂ}
    {x y : E n} (hb : DifferentiableAt ℝ b x) (hf : DifferentiableAt ℝ f x)
    (he : g =ᶠ[𝓝 x] fun z => expWeight a b y * (expWeight a b z * f z)) (i : Fin n) :
    let A := Real.exp (a * (b x + b y))
    d1 g i x = (A : ℂ) * d1 f i x + ((a * d1 b i x : ℝ) : ℂ) * g x := by
  dsimp only
  have hw : DifferentiableAt ℝ (expWeight a b) x :=
    Complex.ofRealCLM.differentiableAt.comp x ((hb.const_mul a).exp)
  have hd : d1 g i x = d1 (fun z => expWeight a b y * (expWeight a b z * f z)) i x := by
    unfold d1
    rw [he.fderiv_eq (𝕜 := ℝ)]
  have hA : expWeight a b y * expWeight a b x = (Real.exp (a * (b x + b y)) : ℂ) := by
    unfold expWeight
    rw [← Complex.ofReal_mul, ← Real.exp_add, mul_add, add_comm (a * b x)]
  rw [hd, IH.d1_const_mul, IH.d1_mul hw hf, d1_expWeight hb, ← hA, he.eq_of_nhds]
  push_cast
  ring

private theorem conjugateTest_d1_bound {a D B : ℝ} {b : E n → ℝ} {u v : P n → ℂ} {p : P n}
    (_hD : 0 ≤ D) (_hB : 0 ≤ B)
    (hu : ContDiff ℝ ∞ u) (hv : v =ᶠ[𝓝 p] conjugateTest a b u)
    (hx : DifferentiableAt ℝ b p.1) (hy : DifferentiableAt ℝ b p.2)
    (hbx : ∀ i, |d1 b i p.1| ≤ D * B) (hby : ∀ i, |d1 b i p.2| ≤ D * B) :
    let A := Real.exp (a * (b p.1 + b p.2))
    ‖v p‖ = A * ‖u p‖ ∧
    (∀ i, A * ‖d1 (fun x => u (x, p.2)) i p.1‖ ≤
       ‖d1 (fun x => v (x, p.2)) i p.1‖ + (|a| * D) * B * ‖v p‖) ∧
    (∀ i, A * ‖d1 (fun y => u (p.1, y)) i p.2‖ ≤
       ‖d1 (fun y => v (p.1, y)) i p.2‖ + (|a| * D) * B * ‖v p‖) := by
  dsimp only
  let A := Real.exp (a * (b p.1 + b p.2))
  have hA : 0 < A := Real.exp_pos _
  have H (f g : E n → ℂ) (x y : E n) (h : DifferentiableAt ℝ b x)
      (hf : DifferentiableAt ℝ f x) (he : g =ᶠ[𝓝 x] fun z => expWeight a b y * (expWeight a b z * f z))
      (heA : Real.exp (a * (b x + b y)) = A) (i : Fin n) (hbd : |d1 b i x| ≤ D * B) :
      A * ‖d1 f i x‖ ≤ ‖d1 g i x‖ + (|a| * D) * B * ‖g x‖ := by
    have hd := d1_conjugate_slice h hf he i
    dsimp only at hd
    rw [heA] at hd
    have hh : (A : ℂ) * d1 f i x = d1 g i x - (↑(a * d1 b i x) : ℂ) * g x := by
      linear_combination -hd
    rw [show A * ‖d1 f i x‖ = ‖(A : ℂ) * d1 f i x‖ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA], hh]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_assoc |a| D B]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)) (norm_nonneg _)
  have he₁ : (fun x => v (x, p.2)) =ᶠ[𝓝 p.1]
      fun x => expWeight a b p.2 * (expWeight a b x * u (x, p.2)) := by
    have ht : Tendsto (fun x : E n => (x, p.2)) (𝓝 p.1) (𝓝 p) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [ht.eventually hv] with x hx
    change v (x,p.2) = expWeight a b x * expWeight a b p.2 * u (x,p.2) at hx
    rw [hx, mul_comm (expWeight a b x), mul_assoc]
  have he₂ : (fun y => v (p.1, y)) =ᶠ[𝓝 p.2]
      fun y => expWeight a b p.1 * (expWeight a b y * u (p.1, y)) := by
    have ht : Tendsto (fun y : E n => (p.1, y)) (𝓝 p.2) (𝓝 p) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [ht.eventually hv] with y hy
    change v (p.1,y) = expWeight a b p.1 * expWeight a b y * u (p.1,y) at hy
    rw [hy, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hv.eq_of_nhds]
    unfold conjugateTest expWeight
    rw [← Complex.ofReal_mul, ← Real.exp_add, ← mul_add, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  · exact fun i => H _ _ _ _ hx
      ((hu.differentiable (by simp) _ ).comp p.1 (differentiableAt_id.prodMk (differentiableAt_const _)))
      he₁ rfl i (hbx i)
  · exact fun i => H _ _ _ _ hy
      ((hu.differentiable (by simp) _ ).comp p.2 ((differentiableAt_const _).prodMk differentiableAt_id))
      he₂ (by dsimp [A]; rw [add_comm (b p.2)]) i (hby i)

private theorem conjugate_volume_lower {C : Collar n} {m : ℕ} {s : ℝ} {p : P n} {P₀ lo : ℝ}
    (hs : 0 < s) (hP : 0 < P₀) (hlo : 0 ≤ lo)
    (hρ : lo ≤ Jg (C.gm 0) p.1 * Jg (C.gm 1) p.2)
    (hx : Real.exp (2 * collarLogScale C m s p.1) ≤ P₀ * C.r m s p.2 ^ 2)
    (hy : Real.exp (2 * collarLogScale C m s p.2) ≤ P₀ * C.r m s p.2 ^ 2) :
    let a := ((n : ℝ) - 2) / 2
    let b := collarLogScale C m s
    let A := Real.exp (a * (b p.1 + b p.2))
    lo / P₀ ^ 2 ≤ (Jg (C.h m s 0) p.1 * Jg (C.h m s 1) p.2) *
      A ^ 2 * C.r m s p.2 ^ 4 := by
  dsimp only
  let b := collarLogScale C m s
  let A := Real.exp (((n : ℝ) - 2) / 2 * (b p.1 + b p.2))
  let X := Real.exp (2 * b p.1)
  let Y := Real.exp (2 * b p.2)
  let ρ := Jg (C.gm 0) p.1 * Jg (C.gm 1) p.2
  let r := C.r m s p.2
  have hXY : 0 < X * Y := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hXYle : X * Y ≤ P₀ ^ 2 * r ^ 4 := by
    have hh := mul_le_mul hx hy (Real.exp_pos _).le (by positivity : 0 ≤ P₀ * r ^ 2)
    change X * Y ≤ _ at hh
    convert hh using 1
    ring
  have hRA : (Jg (C.h m s 0) p.1 * Jg (C.h m s 1) p.2) * A ^ 2 = ρ / (X * Y) := by
    rw [h_eq_conformal C m hs 0, h_eq_conformal C m hs 1, Jg_ccConf, Jg_ccConf]
    have he : (X * Y)⁻¹ = Real.exp (-2 * (b p.1 + b p.2)) := by
      dsimp [X, Y]
      rw [← Real.exp_add, ← Real.exp_neg]
      congr 1
      ring
    rw [div_eq_mul_inv, he, ← conjugate_volume_mass (n := n)]
    change (Real.exp (-(n : ℝ) * b p.1) * Jg (C.gm 0) p.1 *
        (Real.exp (-(n : ℝ) * b p.2) * Jg (C.gm 1) p.2)) * A ^ 2 =
      ρ * (Real.exp (-(n : ℝ) * b p.1) * Real.exp (-(n : ℝ) * b p.2) * A ^ 2)
    dsimp [ρ]
    ring
  change _ ≤ _ * A ^ 2 * r ^ 4
  rw [hRA]
  calc
    lo / P₀ ^ 2 ≤ ρ / P₀ ^ 2 := div_le_div_of_nonneg_right hρ (sq_nonneg _)
    _ ≤ ρ / (X * Y) * r ^ 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hXY]
      calc
        (ρ / P₀ ^ 2) * (X * Y) ≤ (ρ / P₀ ^ 2) * (P₀ ^ 2 * r ^ 4) :=
          mul_le_mul_of_nonneg_left hXYle (div_nonneg (hlo.trans hρ) (sq_nonneg _))
        _ = ρ * r ^ 4 := by field_simp

private theorem conformal_gradient_coordinate_lower {C : Collar n} {K : ℕ → ℝ} (hC : C.Bounded K)
    {m : ℕ} {s : ℝ} (hs : 0 < s) (j : Fin 2) {x : E n} (hx : x ∈ C.Ωc)
    {r P₀ : ℝ} (hP : 0 < P₀) (hscale : r ^ 2 ≤ P₀ * Real.exp (2 * collarLogScale C m s x))
    {f : E n → ℝ} (i : Fin n) :
    (r ^ 2 / (P₀ * (1 + (n : ℝ) ^ 2 * K 0))) * (d1 f i x) ^ 2 ≤
      gInner (C.h m s j) x (gradVec (C.h m s j) f x) (gradVec (C.h m s j) f x) := by
  let U := 1 + (n : ℝ) ^ 2 * K 0
  let b := collarLogScale C m s
  have hUp : 0 < U := by
    have hK := D4Local.K0_pos C hC
    dsimp [U]
    positivity
  have hG := C.gm_posDef j x (C.Ωc_sub hx)
  apply gInner_grad_lower ((collar_h_smoothElliptic C m hs j).2 x hx)
    (div_nonneg (sq_nonneg _) (mul_nonneg hP.le hUp.le)) ?_ i
  intro w
  rw [h_eq_conformal C m hs j, D1.cc_conf_inv _ _ _ hG.det_pos.ne', Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  have hInv := Trace.inverse_quadratic_lower hG hUp
    (fun q => (Trace.original_metric_bounds C hC j (C.Ωc_sub hx) q).2) w
  have hw : 0 ≤ w ⬝ᵥ w := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  change (r ^ 2 / (P₀ * U)) * (w ⬝ᵥ w) ≤ _
  have hscale' : r ^ 2 / P₀ ≤ Real.exp (2 * b x) := (div_le_iff₀ hP).2 (by simpa [b, mul_comm] using hscale)
  calc
    _ = (r ^ 2 / P₀) * (U⁻¹ * (w ⬝ᵥ w)) := by rw [div_mul_eq_div_div, div_eq_mul_inv]; ring
    _ ≤ Real.exp (2 * b x) * (U⁻¹ * (w ⬝ᵥ w)) :=
      mul_le_mul_of_nonneg_right hscale' (mul_nonneg (inv_nonneg.mpr hUp.le) hw)
    _ ≤ _ := mul_le_mul_of_nonneg_left hInv (Real.exp_pos _).le

private theorem conjugate_input_pointwise (K : ℕ → ℝ) (hn : 2 ≤ n) :
    ∃ N : ℝ, 0 < N ∧ ∃ m₀ : ℕ,
      ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ (u v : P n → ℂ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      ∀ p ∈ C.Ωs m s,
        v =ᶠ[𝓝 p] conjugateTest (((n : ℝ) - 2) / 2) (collarLogScale C m s) u →
        let J := (u p, fderiv ℝ u p, fderiv ℝ (fderiv ℝ u) p)
        inputDensity C m s p J ≤ ENNReal.ofReal N * ENNReal.ofReal (principalEnergyDensity C m s v p) := by
  obtain ⟨D, hD, hDjet⟩ := collar_logScale_jet (n := n) K
  let a := ((n : ℝ) - 2) / 2
  let P₀ := Real.exp (2 * K 0 ^ 2 + 4)
  let U := 1 + (n : ℝ) ^ 2 * |K 0|
  let Q := |a| * D
  let L := (|K 0| + 1)⁻¹ ^ n / P₀ ^ 2
  let S := (2 * n : ℝ) ^ 2 * (2 * (P₀ * U + Q ^ 2)) + 4
  have hP : 0 < P₀ := Real.exp_pos _
  have hU : 0 < U := by dsimp [U]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  obtain ⟨me, hend⟩ := conjugation_endpoint_scales (n := n) K
  obtain ⟨ms, hscales⟩ := D4Local.energy_scales_small (n := n) K 1 zero_lt_one
  obtain ⟨md, hdist⟩ := short_dist (n := n) K (1 / 2) (by norm_num)
  obtain ⟨mg, hgeom⟩ := energy_domain_geometry (n := n) K hn
  refine ⟨S / L, div_pos hS hL, 2 + me + ms + md + mg,
     fun m hm s hs C hC u v hu hv p hp he => ?_⟩
  dsimp only
  let β := C.β m s p.2
  let r := C.r m s p.2
  let e := C.ell m s p
  let d := C.d p.1 p.2
  let b := collarLogScale C m s
  let A := Real.exp (a * (b p.1 + b p.2))
  let W := C.W₀ m s p
  let h := C.h m s 0
  let ρ := Jg h p.1 * Jg (C.h m s 1) p.2
  let T := principalGradientSq h (fun q => (v q).re) p +
      principalGradientSq h (fun q => (v q).im) p + e⁻¹ ^ 2 * ‖v p‖ ^ 2
  let J := fderiv ℝ u p
  have hA : 0 < A := Real.exp_pos _
  have hr : 0 < r := D1.cc_r_pos C m hs.1 _
  have he₁ : 1 < e := hp.2.2.1
  have he₀ : 0 < e := zero_lt_one.trans he₁
  have hW : 0 ≤ W := Real.rpow_nonneg he₀.le _
  have hOut : p ∈ energyOuter C m s := ⟨hp.1, hp.2.2.2⟩
  obtain ⟨_, hsub, hgeo⟩ := hgeom m (by omega) s hs C hC
  have hin := hsub ⟨subset_closure hp, hOut⟩
  have hnear := (hgeo p hin).2.1
  obtain ⟨hx, hy, htx, hty, hrxy, hryx, hβx⟩ := hend m (by omega) s hs C hC p hnear
  obtain ⟨hβ, _, hsmall⟩ := hscales m (by omega) s hs C hC p hnear
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hl := (abs_le.mp (hdist m (by omega) s hs C hC p hnear)).2
  change e - d / r ≤ (1 / 2) * (d / r) at hl
  have hd : 0 < d := by
    by_contra! hd
    have hbad := div_nonpos_of_nonpos_of_nonneg hd hr.le
    linarith
  have hedr : e * r ≤ 2 * d := by
    have hh : e ≤ 2 * (d / r) := by linarith [div_pos hd hr]
    exact (le_div_iff₀ hr).1 (by simpa [mul_div_assoc] using hh)
  have herβ : r * β ≤ e⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ he₀]
    have hbβ : β ≤ β ^ 2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_left hbβ (mul_nonneg he₀.le hr.le)
    change e * r * β ^ 2 ≤ 1 at hsmall
    nlinarith
  obtain ⟨hX, hY⟩ := exp_collarLogScale_endpoint_bounds K C hC m hs.1
    (C.Ωc_sub hx) (C.Ωc_sub hy) hrxy hryx
  have hK := D4Local.K0_pos C hC
  let U' := 1 + (n : ℝ) ^ 2 * K 0
  have hU' : 0 < U' := by dsimp [U']; positivity
  have hUU : U' ≤ U := by dsimp [U', U]; rw [abs_of_pos hK]
  have hρ0 : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hlo₀ : (|K 0| + 1)⁻¹ ^ n ≤ Jg (C.gm 0) p.1 * Jg (C.gm 1) p.2 := by
    have hρ := (Trace.normalized_density_bounds C hC (C.Ωc_sub hx) (C.Ωc_sub hy)).1
    refine (pow_le_pow_left₀ (by positivity) ?_ n).trans hρ
    rw [abs_of_pos hK]
    exact inv_anti₀ hK (by linarith)
  have hρL : L ≤ ρ * A ^ 2 * r ^ 4 :=
    conjugate_volume_lower hs.1 hP (by positivity) hlo₀ hX.2 hY.2
  have hβyy : C.β m s p.2 ≤ 2 * β := by change β ≤ _; linarith
  have hb₁ := (hDjet m (by omega) s hs C hC p.1 hx htx β hβ hβx).1
  have hb₂ := (hDjet m (by omega) s hs C hC p.2 hy hty β hβ hβyy).1
  have hbd₁ := (contDiffAt_collarLogScale C m hs.1 hx).differentiableAt (by simp)
  have hbd₂ := (contDiffAt_collarLogScale C m hs.1 hy).differentiableAt (by simp)
  obtain ⟨hAv, hJu₁, hJu₂⟩ := conjugateTest_d1_bound hD hβ0 hu he hbd₁ hbd₂ hb₁ hb₂
  have hg₁ := (collar_h_smoothElliptic C m hs.1 0).2 p.1 hx
  have hg₂ := (collar_h_smoothElliptic C m hs.1 0).2 p.2 hy
  have hnon (f : P n → ℝ) : 0 ≤ principalGradientSq h f p := by
    unfold principalGradientSq
    rw [D1.gInner_eq, D1.gInner_eq]
    exact add_nonneg (hg₁.posSemidef.dotProduct_mulVec_nonneg _) (hg₂.posSemidef.dotProduct_mulVec_nonneg _)
  have hmT : e⁻¹ ^ 2 * ‖v p‖ ^ 2 ≤ T := by
    dsimp [T]
    linarith [hnon (fun q => (v q).re), hnon (fun q => (v q).im)]
  have hT0 : 0 ≤ T := (by positivity : 0 ≤ e⁻¹ ^ 2 * ‖v p‖ ^ 2).trans hmT
  have hLgrad (f : P n → ℝ) (i : Fin n) :
      (r ^ 2 / (P₀ * U')) * (d1 (fun x => f (x, p.2)) i p.1) ^ 2 ≤ principalGradientSq h f p := by
    have hgrad := conformal_gradient_coordinate_lower hC hs.1 0 hx hP hX.1
      (f := fun x => f (x, p.2)) i
    change _ ≤ gInner h p.1 (dxGrad h f p) (dxGrad h f p) at hgrad
    exact hgrad.trans (le_add_of_nonneg_right (by
      rw [D1.gInner_eq]
      exact hg₂.posSemidef.dotProduct_mulVec_nonneg _))
  have hRgrad (f : P n → ℝ) (i : Fin n) :
      (r ^ 2 / (P₀ * U')) * (d1 (fun y => f (p.1, y)) i p.2) ^ 2 ≤ principalGradientSq h f p := by
    have hgrad := conformal_gradient_coordinate_lower hC hs.1 0 hy hP hY.1
      (f := fun y => f (p.1, y)) i
    change _ ≤ gInner h p.2 (dyGrad h f p) (dyGrad h f p) at hgrad
    exact hgrad.trans (le_add_of_nonneg_left (by
      rw [D1.gInner_eq]
      exact hg₁.posSemidef.dotProduct_mulVec_nonneg _))
  have hNormEnergy (f : E n → ℂ) (x : E n) (hf : DifferentiableAt ℝ f x) (i : Fin n)
      (hre : (r ^ 2 / (P₀ * U')) * (d1 (fun y => (f y).re) i x) ^ 2 ≤
        principalGradientSq h (fun q => (v q).re) p)
      (him : (r ^ 2 / (P₀ * U')) * (d1 (fun y => (f y).im) i x) ^ 2 ≤
        principalGradientSq h (fun q => (v q).im) p) :
      r ^ 2 * ‖d1 f i x‖ ^ 2 ≤ (P₀ * U) * T := by
    have hh := add_le_add hre him
    rw [← mul_add, ← norm_sq_d1_re_im hf] at hh
    have hh' : (r ^ 2 * ‖d1 f i x‖ ^ 2) / (P₀ * U') ≤ T := by
      rw [← div_mul_eq_mul_div]
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    refine ((div_le_iff₀ (mul_pos hP hU')).mp hh').trans ?_
    rw [mul_comm T (P₀ * U')]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUU hP.le) hT0
  have hV₁ (i : Fin n) : r ^ 2 * ‖d1 (fun x => v (x, p.2)) i p.1‖ ^ 2 ≤ (P₀ * U) * T :=
    hNormEnergy (fun x => v (x, p.2)) p.1
      ((hv.differentiable (by simp) p).comp p.1 (differentiableAt_id.prodMk (differentiableAt_const _)))
      i (hLgrad (fun q => (v q).re) i) (hLgrad (fun q => (v q).im) i)
  have hV₂ (i : Fin n) : r ^ 2 * ‖d1 (fun y => v (p.1, y)) i p.2‖ ^ 2 ≤ (P₀ * U) * T :=
    hNormEnergy (fun y => v (p.1, y)) p.2
      ((hv.differentiable (by simp) p).comp p.2 ((differentiableAt_const _).prodMk differentiableAt_id))
      i (hRgrad (fun q => (v q).re) i) (hRgrad (fun q => (v q).im) i)
  have hβm : r ^ 2 * (Q * β * ‖v p‖) ^ 2 ≤ Q ^ 2 * T := by
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hr.le hβ0) herβ 2)
      (by positivity : 0 ≤ Q ^ 2 * ‖v p‖ ^ 2)
    calc
      _ = (Q ^ 2 * ‖v p‖ ^ 2) * (r * β) ^ 2 := by ring
      _ ≤ (Q ^ 2 * ‖v p‖ ^ 2) * e⁻¹ ^ 2 := hh
      _ = Q ^ 2 * (e⁻¹ ^ 2 * ‖v p‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmT (sq_nonneg _)
  let M := 2 * (P₀ * U + Q ^ 2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hCoord {a₀ a₁ : ℝ} (h₀ : 0 ≤ a₀)
      (h : A * a₀ ≤ a₁ + Q * β * ‖v p‖)
      (h' : r ^ 2 * a₁ ^ 2 ≤ (P₀ * U) * T) :
      (r * A * a₀) ^ 2 ≤ M * T := by
    have hh := pow_le_pow_left₀ (mul_nonneg hA.le h₀) h 2
    have hsq := mul_le_mul_of_nonneg_left hh (sq_nonneg r)
    have hdif := mul_nonneg (sq_nonneg r) (sq_nonneg (a₁ - Q * β * ‖v p‖))
    dsimp [M]
    nlinarith
  have hdu := hu.differentiable (by simp) p
  let J' := (r * A) • J
  have hJ'_val (z : P n) : ‖J' z‖ = r * A * ‖J z‖ := by
    change ‖(r * A) • J z‖ = _
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr.le hA.le)]
  have hJx (i : Fin n) : ‖J' (axisLeft i)‖ ≤ Real.sqrt (M * T) := by
    rw [hJ'_val, Real.le_sqrt (by positivity) (mul_nonneg hM hT0)]
    have hh := hCoord (norm_nonneg _) (hJu₁ i) (hV₁ i)
    rwa [PU.d1_slice_fst hdu] at hh
  have hJy (i : Fin n) : ‖J' (axisRight i)‖ ≤ Real.sqrt (M * T) := by
    rw [hJ'_val, Real.le_sqrt (by positivity) (mul_nonneg hM hT0)]
    have hh := hCoord (norm_nonneg _) (hJu₂ i) (hV₂ i)
    rwa [PU.d1_slice_snd hdu] at hh
  have hJ := pair_deriv_norm_bound J' (Real.sqrt_nonneg _) hJx hJy
  have hJ₂ := pow_le_pow_left₀ (norm_nonneg J') hJ 2
  have hJ₂' : r ^ 2 * A ^ 2 * ‖J‖ ^ 2 ≤ (2 * n : ℝ) ^ 2 * M * T := by
    simpa only [J', norm_smul, Real.norm_of_nonneg (mul_nonneg hr.le hA.le), mul_pow,
      Real.sq_sqrt (mul_nonneg hM hT0), mul_assoc] using hJ₂
  have hmass : r ^ 2 * A ^ 2 * (d⁻¹ ^ 2 * ‖u p‖ ^ 2) ≤ 4 * T := by
    have hle : r * d⁻¹ ≤ 2 * e⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hd he₀]
      simpa [mul_comm] using hedr
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hr.le (inv_nonneg.mpr hd.le)) hle 2) (sq_nonneg ‖v p‖)
    calc
      _ = (r * d⁻¹) ^ 2 * ‖v p‖ ^ 2 := by rw [hAv]; ring
      _ ≤ (2 * e⁻¹) ^ 2 * ‖v p‖ ^ 2 := hh
      _ = 4 * (e⁻¹ ^ 2 * ‖v p‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmT (by norm_num)
  let base := ‖J‖ ^ 2 + d⁻¹ ^ 2 * ‖u p‖ ^ 2
  have hbase : 0 ≤ base := by dsimp [base]; positivity
  have hmain : r ^ 2 * A ^ 2 * base ≤ S * T := by
    dsimp only [base, S]
    rw [mul_add, add_mul]
    exact add_le_add hJ₂' hmass
  change ENNReal.ofReal (W * β * base) ≤ ENNReal.ofReal (S / L) * ENNReal.ofReal (W * ρ * (r ^ 2 * β) * T)
  rw [← ENNReal.ofReal_mul (div_nonneg hS.le hL.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  calc
    (W * β * base) * L ≤ (W * β * base) * (ρ * A ^ 2 * r ^ 4) :=
      mul_le_mul_of_nonneg_left hρL (by positivity)
    _ = (W * ρ * (r ^ 2 * β)) * (r ^ 2 * A ^ 2 * base) := by ring
    _ ≤ (W * ρ * (r ^ 2 * β)) * (S * T) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = S * (W * ρ * (r ^ 2 * β) * T) := by ring

private theorem smooth_input_lintegral (K : ℕ → ℝ) (hn : 2 ≤ n) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ u : P n → ℂ, ContDiff ℝ ∞ u →
      let μ := volume.restrict (C.Ωs m s)
      let E := fun p => inputDensity C m s p (u p, fderiv ℝ u p, fderiv ℝ (fderiv ℝ u) p)
      AEMeasurable E μ ∧ (∫⁻ p, E p ∂μ) ≠ ⊤ := by
  obtain ⟨mg, hgeom⟩ := energy_domain_geometry (n := n) K hn
  obtain ⟨mw, hweights⟩ := fixed_collar_weight_bounds (n := n) K hn
  obtain ⟨md, hdist⟩ := short_dist (n := n) K (1 / 2) (by norm_num)
  refine ⟨mg + mw + md, fun m hm s hs C hC u hu => ?_⟩
  obtain ⟨ho, hsub, hgeo⟩ := hgeom m (by omega) s hs C hC
  obtain ⟨W, B, G, hW, hB, hG, hweight⟩ := hweights m (by omega) s hs C hC
  let E := fun p => inputDensity C m s p (u p, fderiv ℝ u p, fderiv ℝ (fderiv ℝ u) p)
  let μ : Measure (P n) := volume.restrict (C.Ωs m s)
  have hdu := hu.continuous_fderiv (by simp)
  have hE : AEMeasurable E μ := by
    apply ContinuousOn.aemeasurable _ ho.measurableSet
    intro p hp
    have hin := hsub ⟨subset_closure hp, show p ∈ energyOuter C m s from ⟨hp.1, hp.2.2.2⟩⟩
    obtain ⟨_, hnear, _, hy, hℓpos, hℓ⟩ := hgeo p hin
    have hβ := ((contDiffAt_collar_radius_beta C m hs.1 hy).2.continuousAt.comp continuous_snd.continuousAt)
    have hW₀ : ContinuousAt (C.W₀ m s) p := hℓ.continuousAt.rpow_const (p := (n : ℝ) - 1 / 2) (Or.inl hℓpos.ne')
    have hr := D1.cc_r_pos C m hs.1 p.2
    have he := abs_le.mp (hdist m (by omega) s hs C hC p hnear)
    have hd : 0 < C.d p.1 p.2 := by
      by_contra! hd
      linarith [he.2, div_nonpos_of_nonpos_of_nonneg hd hr.le]
    have hdc : ContinuousAt (fun q : P n => C.d q.1 q.2) p := by
      have hde : ContinuousAt (fun q : P n => C.ed q.1 q.2) p :=
        C.enode_ed_continuousAt hp.2.1 (C.Ωc_sub hy)
      have hdt : ContinuousAt ENNReal.toReal ((fun q : P n => C.ed q.1 q.2) p) :=
        ENNReal.continuousAt_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hnear.2.2)
      have hdc' := ContinuousAt.comp (f := fun q : P n => C.ed q.1 q.2) (x := p) hdt hde
      exact hdc'
    have hdi := hdc.inv₀ hd.ne'
    exact (ENNReal.continuous_ofReal.continuousAt.comp ((hW₀.mul hβ).mul
      ((hdu.continuousAt.norm.pow 2).add ((hdi.pow 2).mul (hu.continuous.continuousAt.norm.pow 2))))).continuousWithinAt
  have hK := D4Local.K0_pos C hC
  let ball := Metric.closedBall (0 : P n) (K 0)
  have hcompact : IsCompact ball := isCompact_closedBall _ _
  have hball : C.Ωs m s ⊆ ball := by
    intro p hp
    have hpx := hC.2.2.2.2.2.1 hp.2.1
    have hpy := hC.2.2.2.2.2.1 (C.Ωc_sub (CutReg.Y_sub_Ωc C (interior_subset hp.1)))
    simp only [Metric.mem_ball, dist_zero_right] at hpx hpy
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right, Prod.norm_def]; exact max_le hpx.le hpy.le)
  obtain ⟨D, hD⟩ := hcompact.bddAbove_image hdu.norm.continuousOn
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hu.continuous.norm.continuousOn
  let bound := ENNReal.ofReal (W * B * (|D| ^ 2 + G ^ 2 * |M| ^ 2))
  have hbound : ∀ᵐ p ∂μ, E p ≤ bound := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with p hp
    obtain ⟨hW₀, hW₁, hβ, hβB, hd⟩ := hweight p hp
    have hDv : ‖fderiv ℝ u p‖ ≤ |D| := (hD (mem_image_of_mem _ (hball hp))).trans (le_abs_self _)
    have huv : ‖u p‖ ≤ |M| := (hM (mem_image_of_mem _ (hball hp))).trans (le_abs_self _)
    apply ENNReal.ofReal_le_ofReal
    change C.W₀ m s p * C.β m s p.2 *
        (‖fderiv ℝ u p‖ ^ 2 + (C.d p.1 p.2)⁻¹ ^ 2 * ‖u p‖ ^ 2) ≤ _
    have hd₂ : (C.d p.1 p.2)⁻¹ ^ 2 ≤ G ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    gcongr
  have hμ : μ univ < ⊤ := by
    rw [show μ univ = volume (C.Ωs m s) from by simp [μ]]
    exact (measure_mono hball).trans_lt hcompact.measure_lt_top
  refine ⟨hE, ?_⟩
  have hh := lintegral_mono_ae hbound
  rw [lintegral_const] at hh
  exact (hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ)).ne

/-- Return from the conformal principal estimate to the two normalized operators. -/
theorem smooth_product_energy_of_principal (hprincipal : PrincipalProductEnergy n) :
    SmoothProductEnergy n := by
  intro hn K Kc Cmb
  obtain ⟨D, mp, hP⟩ := hprincipal hn K Cmb
  obtain ⟨N, hN, mn, hNbound⟩ := conjugate_input_pointwise (n := n) K hn
  obtain ⟨F, hF, hFbound⟩ := conjugate_laplace_pointwise (n := n) K Kc
  obtain ⟨mf, hfinite⟩ := smooth_input_lintegral (n := n) K hn
  obtain ⟨mg, hgeom⟩ := energy_domain_geometry (n := n) K hn
  let D₀ := N * (|D| + 1)
  have hD₀ : 0 < D₀ := by dsimp [D₀]; positivity
  let η : ℝ := (2 * (1 + D₀ * F))⁻¹
  have hη : η ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨by dsimp [η]; positivity, inv_le_one_of_one_le₀ ?_⟩
    linarith [mul_nonneg hD₀.le hF.le]
  obtain ⟨mq, hquant⟩ := hFbound η hη
  refine ⟨2 * D₀ * F, mp + mn + mf + mg + mq, ?_⟩
  intro m hm s hs C hC hMb L₁ L₂ h₁ h₂ u hu huc hus
  dsimp only
  obtain ⟨ho, hsub, hgeo⟩ := hgeom m (by omega) s hs C hC
  let b := collarLogScale C m s
  let a := ((n : ℝ) - 2) / 2
  obtain ⟨v, hv, hvc, hvs, hgerm⟩ := exists_conjugateTest (a := a) (b := b)
    (A := C.Ωs m s) (isOpen_energyIntegrationDomain C m s) hu huc
    (fun _ h => hsub ⟨h.2, hus h.1⟩)
    (fun p hp => ⟨contDiffAt_collarLogScale C m hs.1 (hgeo p hp).2.2.1,
      contDiffAt_collarLogScale C m hs.1 (hgeo p hp).2.2.2.1⟩)
  let μ : Measure (P n) := volume.restrict (C.Ωs m s)
  let J := fun p => (u p, fderiv ℝ u p, fderiv ℝ (fderiv ℝ u) p)
  let E := fun p => inputDensity C m s p (J p)
  let Q := fun p => outputDensity C m s L₁ L₂ p (J p)
  let I := fun p => ENNReal.ofReal (principalEnergyDensity C m s v p)
  let R := fun p => ENNReal.ofReal (principalLaplaceDensity C m s v p)
  have hNR : (∫⁻ p, E p ∂μ) ≤ ENNReal.ofReal N * ∫⁻ p, I p ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem ho.measurableSet] with p hp
    exact hNbound m (by omega) s hs C hC u v hu hv p hp (hgerm p hp)
  have hP' : (∫⁻ p, I p ∂μ) ≤ ENNReal.ofReal D * ∫⁻ p, R p ∂μ :=
    hP m (by omega) s hs C hC hMb v hv hvc (hvs.trans hus)
  have hPD : (∫⁻ p, E p ∂μ) ≤ ENNReal.ofReal D₀ * ∫⁻ p, R p ∂μ :=
    calc
      _ ≤ ENNReal.ofReal N * (ENNReal.ofReal D * ∫⁻ p, R p ∂μ) :=
        hNR.trans (mul_le_mul' (le_refl _) hP')
      _ ≤ _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hN.le]
        gcongr
        exact mul_le_mul_of_nonneg_left ((le_abs_self D).trans (by linarith)) hN.le
  have hR : ∀ᵐ p ∂μ, R p ≤ ENNReal.ofReal F * Q p + ENNReal.ofReal (F * η) * E p := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with p hp
    exact hquant m (by omega) s hs C hC L₁ L₂ h₁ h₂ u v hu p hp (hgerm p hp)
  obtain ⟨hE, hEt⟩ := hfinite m (by omega) s hs C hC u hu
  have hηsmall : D₀ * (F * η) ≤ (2 : ℝ)⁻¹ := by
    rw [← mul_assoc, show η = 1 / (2 * (1 + D₀ * F)) from inv_eq_one_div _, mul_one_div,
      div_le_iff₀ (by positivity : 0 < 2 * (1 + D₀ * F))]
    linarith
  have hsmall : ENNReal.ofReal D₀ * ENNReal.ofReal (F * η) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_mul hD₀.le]
    calc
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹) := ENNReal.ofReal_le_ofReal hηsmall
      _ = _ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)), ENNReal.ofReal_ofNat]
  have hmain := lintegral_conjugation_absorb hE hEt ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    hsmall hPD hR
  change (∫⁻ p, E p ∂μ) ≤ ENNReal.ofReal (2 * D₀ * F) * ∫⁻ p, Q p ∂μ
  simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * D₀),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat] using hmain

end LocalCalderon.Thm21.Geom.Energy
