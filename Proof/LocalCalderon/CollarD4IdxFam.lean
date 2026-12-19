module

public import Proof.LocalCalderon.CollarD4IdxGeo
public import Proof.LocalCalderon.CollarD4XFrame
public import Proof.LocalCalderon.CollarD4XJ
import Proof.LocalCalderon.CollarBGUMetric
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric
import Mathlib

/-! # D4 index bound: the minimizing geodesic family in the rescaled ball

`ShootClauses` records the conclusions of `shoot_data` for one metric.  From them we get a smooth
choice of minimizing initial velocities along a smooth curve of endpoint pairs
(`family_inverse`) and identify a short geodesic from the origin with a shooting geodesic
(`curve_eq_shoot`).  We also transfer the geodesic equation through a rescaling and define the
bounded endpoint curves `bendW`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology Metric LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D4X
open scoped ContDiff
variable {n : ℕ}

/-- The conclusions of `shoot_data` for the metric `k` and the shooting map `γ`. -/
def ShootClauses (δ r : ℝ) (k : MetricField n) (γ : (E n × E n) × ℝ → E n) : Prop :=
  ∀ x : E n, ‖x‖ ≤ 1 / 4 →
    (∀ w ∈ ball (0 : E n) (1 / 4),
      (∀ t ∈ Ioo (-1 : ℝ) 2,
        ContDiffAt ℝ 2 (fun r => γ ((x, w), r)) t ∧
        deriv (deriv (fun r => γ ((x, w), r))) t +
          chr k (γ ((x, w), t)) (deriv (fun r => γ ((x, w), r)) t)
            (deriv (fun r => γ ((x, w), r)) t) = 0 ∧
        γ ((x, w), t) ∈ ball 0 (5 / 8)) ∧
      γ ((x, w), 0) = x ∧ HasDerivAt (fun t => γ ((x, w), t)) (δ • w) 0) ∧
    (∀ w ∈ ball (0 : E n) (1 / 4), ∀ v : E n,
      fderiv ℝ (fun z => γ ((x, z), 1)) w v = 0 → v = 0) ∧
    InjOn (fun w => γ ((x, w), 1)) (ball (0 : E n) (1 / 4)) ∧
    ∀ y ∈ ball x r, ∃ w ∈ ball (0 : E n) (1 / 4),
      γ ((x, w), 1) = y ∧
      curveLen k (fun t => γ ((x, w), t)) = cdist k (ball 0 1) x y ∧
      cdist k (ball 0 1) x y = gNorm k x (δ • w) ∧
      ‖δ • w‖ ≤ 2 * ‖y - x‖

/-- **Smooth minimizing initial velocities** along a smooth curve of short endpoint pairs. -/
theorem family_inverse {δ r : ℝ} {k : MetricField n} {γ : (E n × E n) × ℝ → E n}
    (hγ : ContDiff ℝ ∞ γ) (H : ShootClauses δ r k γ) {α β : ℝ → E n}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hβb : ∀ e, ‖β e‖ < 1 / 4)
    (hαβ : ∀ e, α e ∈ ball (β e) r) :
    ∃ W : ℝ → E n, ContDiff ℝ ∞ W ∧ ∀ e, W e ∈ ball (0 : E n) (1 / 4) ∧
      γ ((β e, W e), 1) = α e ∧ cdist k (ball 0 1) (β e) (α e) = gNorm k (β e) (δ • W e) ∧
      ‖δ • W e‖ ≤ 2 * ‖α e - β e‖ ∧
      ∀ w ∈ ball (0 : E n) (1 / 4), γ ((β e, w), 1) = α e → W e = w := by
  let S := ball (0 : E n) (1 / 4) ×ˢ ball (0 : E n) (1 / 4)
  let g : E n × E n → E n := fun q => γ (q, 1)
  have hg : ContDiff ℝ ∞ g := hγ.comp (contDiff_id.prodMk contDiff_const)
  have hinj : ∀ p, InjOn (fun x => g (p, x)) (Prod.mk p ⁻¹' S) := by
    intro p a ha b hb heq
    have ha' : (p, a) ∈ S := ha
    have hb' : (p, b) ∈ S := hb
    exact (H p (mem_ball_zero_iff.mp ha'.1).le).2.2.1 ha'.2 hb'.2 heq
  have hW := ContDiffOn.parametric_invFunOn_of_injective_fderiv (g := g) (S := S)
    hg.contDiffOn (isOpen_ball.prod isOpen_ball) (by simp) hinj
    (fun q hq => by
      rw [injective_iff_map_eq_zero]
      exact (H q.1 (mem_ball_zero_iff.mp hq.1).le).2.1 q.2 hq.2) rfl
  let Winv : E n × E n → E n := fun q =>
    Function.invFunOn (fun x => g (q.1, x)) (Prod.mk q.1 ⁻¹' S) q.2
  have hpre : ∀ e, ∃ w ∈ ball (0 : E n) (1 / 4), γ ((β e, w), 1) = α e ∧
      cdist k (ball 0 1) (β e) (α e) = gNorm k (β e) (δ • w) ∧ ‖δ • w‖ ≤ 2 * ‖α e - β e‖ := by
    intro e
    obtain ⟨w, hw, h1, -, h3, h4⟩ := (H (β e) (hβb e).le).2.2.2 (α e) (hαβ e)
    exact ⟨w, hw, h1, h3, h4⟩
  have hmem : ∀ e, (β e, α e) ∈ (fun q => (q.1, g q)) '' S := by
    intro e
    obtain ⟨w, hw, h1, -⟩ := hpre e
    exact ⟨(β e, w), ⟨mem_ball_zero_iff.mpr (hβb e), hw⟩, Prod.ext rfl h1⟩
  have huniq : ∀ e, ∀ w ∈ ball (0 : E n) (1 / 4), γ ((β e, w), 1) = α e →
      Winv (β e, α e) = w := by
    intro e w hw h1
    have ht : w ∈ Prod.mk (β e) ⁻¹' S := ⟨mem_ball_zero_iff.mpr (hβb e), hw⟩
    change Function.invFunOn (fun x => g (β e, x)) (Prod.mk (β e) ⁻¹' S) (α e) = w
    rw [← h1]
    exact (hinj (β e)).leftInvOn_invFunOn ht
  refine ⟨fun e => Winv (β e, α e), hW.comp_contDiff (hβ.prodMk hα) hmem, fun e => ?_⟩
  obtain ⟨w, hw, h1, h2, h3⟩ := hpre e
  beta_reduce
  rw [huniq e w hw h1]
  exact ⟨hw, h1, h2, h3, fun w' hw' h1' => (huniq e w hw h1).symm.trans (huniq e w' hw' h1')⟩

/-- **A short geodesic from the origin is a shooting geodesic.** -/
theorem curve_eq_shoot {Λ δ r M : ℝ} (hΛ : 0 < Λ) (hδ : 0 < δ) {k : MetricField n}
    (hs : ∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1))
    (hsym : ∀ x ∈ ball (0 : E n) 1, (k x).IsSymm)
    (he : ∀ x ∈ ball (0 : E n) 1, ∀ v : E n,
      Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k x v v ∧ gIn k x v v ≤ Λ * ‖v‖ ^ 2)
    {γ : (E n × E n) × ℝ → E n} (H : ShootClauses δ r k γ) {c : ℝ → E n}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c t ∧
      deriv (deriv c) t + chr k (c t) (deriv c t) (deriv c t) = 0)
    (hc0 : c 0 = 0) (hM0 : 0 ≤ M) (hM4 : M < 1 / 4) (hMδ : M < δ / 4)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, Λ * gIn k (c t) (deriv c t) (deriv c t) ≤ M ^ 2) :
    (∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ ≤ M) ∧
      ∃ w ∈ ball (0 : E n) (1 / 4), EqOn c (fun t => γ ((0, w), t)) (Icc 0 1) := by
  have hspd : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ball (0 : E n) 1 → ‖deriv c t‖ ≤ M := by
    intro t ht hb
    have h1 := (he _ hb (deriv c t)).1
    have h2 := hspeed t ht
    have h3 : ‖deriv c t‖ ^ 2 ≤ M ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 hΛ.le
      rw [← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul] at this
      linarith
    nlinarith [norm_nonneg (deriv c t)]
  have hexit := exit_bound hM0 (by linarith)
    (fun t ht => (hc t ht).1.differentiableAt (by norm_num)) hc0 hspd
  have hcb : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ ≤ M := fun t ht =>
    (hexit t ht).trans (mul_le_of_le_one_right hM0 ht.2)
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set w := δ⁻¹ • deriv c 0 with hw
  have hwb : w ∈ ball (0 : E n) (1 / 4) := by
    rw [mem_ball_zero_iff, hw, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le]
    have := hspd 0 hI0 (by rw [hc0]; simp)
    calc δ⁻¹ * ‖deriv c 0‖ ≤ δ⁻¹ * M := by gcongr
      _ < 1 / 4 := by rw [inv_mul_lt_iff₀ hδ]; linarith
  obtain ⟨hg1, hg0, hgd⟩ := (H 0 (by simp)).1 w hwb
  have hn : ∀ x ∈ ball (0 : E n) 1, (k x).det ≠ 0 := fun x hx =>
    (BG.metric_posDef_of_elliptic k x Λ⁻¹ (inv_pos.mpr hΛ) (hsym x hx)
      (fun v => (he x hx v).1)).det_pos.ne'
  refine ⟨hcb, w, hwb, geod_unique k hs hn (fun t ht => ⟨(hc t ht).1, (hc t ht).2,
    mem_closedBall_zero_iff.mpr ((hcb t ht).trans (by linarith))⟩) (fun t ht => ?_)
    (by rw [hc0, hg0]) ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hg1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨h1, h2, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp h3).le.trans (by norm_num))⟩
  · rw [hgd.deriv, hw, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]

/-- The geodesic expression of a curve and of its rescaling. -/
theorem geod_rescale_eq {h k : MetricField n} {y : E n} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : IsRescale h k y a b) (c : ℝ → E n) (t : ℝ)
    (hk : ∀ i l, DifferentiableAt ℝ (fun ξ => k ξ i l) (aff y b (c t))) :
    deriv (deriv (fun s => aff y b (c s))) t +
        chr k (aff y b (c t)) (deriv (fun s => aff y b (c s)) t)
          (deriv (fun s => aff y b (c s)) t) =
      b • (deriv (deriv c) t + chr h (c t) (deriv c t) (deriv c t)) := by
  have hd : deriv (fun s => aff y b (c s)) = fun s => b • deriv c s := by
    funext s
    simp only [aff]
    rw [deriv_fun_const_smul_field, deriv_sub_const]
  have hchr : chr h (c t) (deriv c t) (deriv c t) =
      b • chr k (aff y b (c t)) (deriv c t) (deriv c t) := by
    have := chr_rescale ha hb hr hk (b • deriv c t) (deriv c t)
    rw [smul_smul, inv_mul_cancel₀ hb, one_smul] at this
    rw [this, chr_smul_left]
  rw [hd, deriv_fun_const_smul_field, hchr, chr_smul_left, chr_smul_right, smul_add]

theorem back_aff (y : E n) {b : ℝ} (hb : b ≠ 0) (z : E n) : y + b⁻¹ • aff y b z = z := by
  simp [aff, smul_smul, inv_mul_cancel₀ hb]

theorem gIn_rescale {h k : MetricField n} {y : E n} {a b : ℝ} (hr : IsRescale h k y a b)
    (x v w : E n) : gIn h x v w = (a ^ 2)⁻¹ * gIn k (aff y b x) v w := by
  unfold gIn
  exact gInner_rescale hr x _ _

/-- A bounded smooth curve starting along `U` with acceleration `-Γ`. -/
def bendW (η : ℝ) (z U Γ : E n) (e : ℝ) : E n :=
  z + (η * Real.sin (e / η)) • U - ((η * Real.sin (e / η)) * (η * Real.sin (e / η)) / 2) • Γ

theorem bendW_zero (η : ℝ) (z U Γ : E n) : bendW η z U Γ 0 = z := by
  simp [bendW]

theorem bendW_contDiff (η : ℝ) (z U Γ : E n) : ContDiff ℝ ∞ (bendW η z U Γ) := by
  have hψ : ContDiff ℝ ∞ (fun e : ℝ => η * Real.sin (e / η)) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const η))
  exact (contDiff_const.add (hψ.smul contDiff_const)).sub
    (((hψ.mul hψ).div_const 2).smul contDiff_const)

theorem bendW_hasDerivAt {η : ℝ} (hη : η ≠ 0) (z U Γ : E n) (e : ℝ) :
    HasDerivAt (bendW η z U Γ)
      (Real.cos (e / η) • U - ((η * Real.sin (e / η)) * Real.cos (e / η)) • Γ) e := by
  have hψ : ∀ e, HasDerivAt (fun e : ℝ => η * Real.sin (e / η)) (Real.cos (e / η)) e := by
    intro e
    have := ((Real.hasDerivAt_sin (e / η)).comp e ((hasDerivAt_id e).div_const η)).const_mul η
    exact this.congr_deriv (by field_simp)
  have h := ((hasDerivAt_const e z).add ((hψ e).smul_const U)).sub
    ((((hψ e).mul (hψ e)).div_const 2).smul_const Γ)
  exact h.congr_deriv (by simp only [zero_add]; congr 2; ring)

theorem bendW_deriv {η : ℝ} (hη : η ≠ 0) (z U Γ : E n) :
    deriv (bendW η z U Γ) =
      fun e => Real.cos (e / η) • U - ((η * Real.sin (e / η)) * Real.cos (e / η)) • Γ :=
  funext fun e => (bendW_hasDerivAt hη z U Γ e).deriv

theorem bendW_deriv0 {η : ℝ} (hη : η ≠ 0) (z U Γ : E n) : deriv (bendW η z U Γ) 0 = U := by
  rw [bendW_deriv hη]
  simp

theorem bendW_deriv2 {η : ℝ} (hη : η ≠ 0) (z U Γ : E n) :
    deriv (deriv (bendW η z U Γ)) 0 = -Γ := by
  rw [bendW_deriv hη]
  have hc : ∀ e, HasDerivAt (fun e : ℝ => Real.cos (e / η)) (-Real.sin (e / η) * (1 / η)) e :=
    fun e => by
      have := (Real.hasDerivAt_cos (e / η)).comp e ((hasDerivAt_id e).div_const η)
      exact this.congr_deriv (by simp)
  have hψ : ∀ e, HasDerivAt (fun e : ℝ => η * Real.sin (e / η)) (Real.cos (e / η)) e := by
    intro e
    have := ((Real.hasDerivAt_sin (e / η)).comp e ((hasDerivAt_id e).div_const η)).const_mul η
    exact this.congr_deriv (by field_simp)
  have h : HasDerivAt
      (fun e => Real.cos (e / η) • U - ((η * Real.sin (e / η)) * Real.cos (e / η)) • Γ)
      ((-Real.sin (0 / η) * (1 / η)) • U - (Real.cos (0 / η) * Real.cos (0 / η) +
        η * Real.sin (0 / η) * (-Real.sin (0 / η) * (1 / η))) • Γ) 0 :=
    ((hc 0).smul_const U).sub (((hψ 0).mul (hc 0)).smul_const Γ)
  rw [h.deriv]
  simp

theorem bendW_norm {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (z U Γ : E n) (e : ℝ) :
    ‖bendW η z U Γ e - z‖ ≤ η * (‖U‖ + ‖Γ‖) := by
  set ψ := η * Real.sin (e / η) with hψ
  have hψb : |ψ| ≤ η := by
    rw [hψ, abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le (Real.abs_sin_le_one _)
  have hψ2 : |ψ * ψ / 2| ≤ η := by
    rw [abs_div, abs_mul, abs_two]
    have h0 : 0 ≤ |ψ| := abs_nonneg ψ
    nlinarith
  have heq : bendW η z U Γ e - z = ψ • U - (ψ * ψ / 2) • Γ := by
    simp only [bendW, hψ]; abel
  rw [heq]
  calc ‖ψ • U - (ψ * ψ / 2) • Γ‖ ≤ ‖ψ • U‖ + ‖(ψ * ψ / 2) • Γ‖ := norm_sub_le _ _
    _ = |ψ| * ‖U‖ + |ψ * ψ / 2| * ‖Γ‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs]
    _ ≤ η * ‖U‖ + η * ‖Γ‖ := by gcongr
    _ = η * (‖U‖ + ‖Γ‖) := by ring

end LocalCalderon.Thm21.Geom.Idx
