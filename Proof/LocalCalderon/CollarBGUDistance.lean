module

public import Proof.LocalCalderon.CollarBGUMinimize
import Proof.LocalCalderon.CollarBGUJointInverse
import Proof.LocalCalderon.CollarBGUFlowJets
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Function Metric Filter
open scoped ContDiff Topology
variable {n : ℕ}

/-- Ordered pairs in the domain of the uniform shooting inverse. -/
def shortPairs (n : ℕ) (r : ℝ) : Set (E n × E n) :=
  {p | p.1 ∈ ball (0 : E n) (1 / 4) ∧ p.2 ∈ ball p.1 r}

theorem isOpen_shortPairs (n : ℕ) (r : ℝ) : IsOpen (shortPairs n r) := by
  change IsOpen (Prod.fst ⁻¹' ball (0 : E n) (1 / 4) ∩
    (fun p : E n × E n => dist p.2 p.1) ⁻¹' Iio r)
  exact (isOpen_ball.preimage continuous_fst).inter
    (isOpen_Iio.preimage (continuous_snd.dist continuous_fst))

/-- The uniform chart gives a jointly smooth log map on the short-pair domain,
with a distance formula that also holds along its diagonal. -/
theorem uniform_smooth_distance_coordinates (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) :
    ∃ r > (0 : ℝ), ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ k : MetricField n,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1)) →
      (∀ x ∈ ball (0 : E n) 1, (k x).IsSymm) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n,
        Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k x v v ∧ gIn k x v v ≤ Λ * ‖v‖ ^ 2) →
      (∀ j a b, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y a b) x‖ ≤ B j) →
      ∃ (G : GMetric n) (V : E n × E n → E n),
        EqOn G.g k (ball 0 (5 / 8)) ∧ ContDiffOn ℝ ∞ V (shortPairs n r) ∧
        (∀ j, 1 ≤ j → ∀ p ∈ shortPairs n r, ‖iteratedFDeriv ℝ j V p‖ ≤ C j) ∧
        ∀ p ∈ shortPairs n r, cdist k (ball 0 1) p.1 p.2 = gNorm k p.1 (V p) ∧
          cdist k (ball 0 1) p.1 p.2 = cdist G.g univ p.1 p.2 ∧
          ‖V p‖ ≤ 2 * ‖p.2 - p.1‖ ∧ (V p = 0 → p.2 = p.1) ∧
          (p.2 ≠ p.1 → shootingRiemGradNorm G p.1 p.2 = 1) := by
  obtain ⟨δ, hδ, r, hr, C, hC, h⟩ := uniform_minimizing_shooting (n := n) Λ B hΛ
  let M := 1 + (δ⁻¹ * 2) * (1 + C 1)
  have hM : 0 ≤ M := by
    have := hC 1
    dsimp [M]
    positivity
  obtain ⟨J, hJ, HJ⟩ := exists_positive_implicit_jet_bounds
    (X := E n × E n) (Y := E n × E n) (Z := E n × E n) M hM
    (fun j => 1 + C j) (fun _ => 1) (fun j => add_nonneg zero_le_one (hC j)) (fun _ => zero_le_one)
  refine ⟨r, hr, fun j => δ * J j, fun j => mul_nonneg hδ.le (hJ j), ?_⟩
  intro k hs hm he hb
  obtain ⟨G, γ, hG, hsm, hjet, hchart⟩ := h k hs hm he hb
  let S := ball (0 : E n) (1 / 4) ×ˢ ball (0 : E n) (1 / 4)
  let f : E n × E n → E n := fun q => δ⁻¹ • (γ (q, 1) - q.1)
  let N : E n × E n → E n × E n := fun p => (p.1, δ⁻¹ • (p.2 - p.1))
  let W : E n × E n → E n :=
    fun q => invFunOn (fun w => f (q.1, w)) (Prod.mk q.1 ⁻¹' S) q.2
  have hW : ContDiffOn ℝ ∞ W ((fun q => (q.1, f q)) '' S) := by
    have hf : ContDiff ℝ ∞ f :=
      ((hsm.comp (contDiff_id.prodMk (contDiff_const (c := (1 : ℝ))))).sub contDiff_fst).const_smul δ⁻¹
    have hSo : IsOpen S := isOpen_ball.prod isOpen_ball
    refine ContDiffOn.parametric_invFunOn (g := f) hf.contDiffOn hSo (by simp) ?_ ?_
    · intro x a ha b hb' heq
      have ha' : (x, a) ∈ S := ha
      have hb'' : (x, b) ∈ S := hb'
      have hx : ‖x‖ ≤ 1 / 4 := (mem_ball_zero_iff.mp ha'.1).le
      have he' := congrArg (fun z : E n => δ • z) heq
      have he'' : γ ((x, a), 1) - x = γ ((x, b), 1) - x := by
        simpa only [f, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul] using he'
      exact (hchart x hx).2.1 ha'.2 hb''.2 (sub_left_inj.mp he'')
    · intro q hq
      obtain ⟨L, hL, -⟩ := (hchart q.1 (mem_ball_zero_iff.mp hq.1).le).1 q.2 hq.2
      exact ⟨L, hL⟩
  have hpre (p : E n × E n) (hp : p ∈ shortPairs n r) :
      ∃ w : E n, (p.1, w) ∈ S ∧ γ ((p.1, w), 1) = p.2 ∧
        cdist k (ball 0 1) p.1 p.2 = gNorm k p.1 (δ • w) ∧
        cdist k (ball 0 1) p.1 p.2 = cdist G.g univ p.1 p.2 ∧
        ‖δ • w‖ ≤ 2 * ‖p.2 - p.1‖ ∧
        (p.2 ≠ p.1 → shootingRiemGradNorm G p.1 p.2 = 1) := by
    have hp' : p.1 ∈ ball (0 : E n) (1 / 4) ∧ p.2 ∈ ball p.1 r := hp
    obtain ⟨w, hw, -, -, h1, -, -, hd, hg, hv, heik, -⟩ :=
      (hchart p.1 (mem_ball_zero_iff.mp hp'.1).le).2.2 p.2 hp'.2
    exact ⟨w, ⟨hp'.1, hw⟩, h1, hd, hg, hv, heik⟩
  have hN : MapsTo N (shortPairs n r) ((fun q => (q.1, f q)) '' S) := by
    intro p hp
    obtain ⟨w, hw, h1, -⟩ := hpre p hp
    exact ⟨(p.1, w), hw, Prod.ext rfl (by simp [f, N, h1])⟩
  have hNd : ContDiff ℝ ∞ N :=
    contDiff_fst.prodMk ((contDiff_snd.sub contDiff_fst).const_smul δ⁻¹)
  have hwp p (hp : p ∈ shortPairs n r) (w : E n) (hw : (p.1, w) ∈ S)
      (h1 : γ ((p.1, w), 1) = p.2) : W (N p) = w := by
    let e := fun a => f (p.1, a)
    let T := Prod.mk p.1 ⁻¹' S
    have ht : w ∈ T := hw
    have hf : e w = (N p).2 := by simp [e, f, N, h1]
    have hLi : InjOn e T := by
      intro a ha b hb' heq
      have ha' : (p.1, a) ∈ S := ha
      have hb'' : (p.1, b) ∈ S := hb'
      have he' := congrArg (fun z : E n => δ • z) heq
      have he'' : γ ((p.1, a), 1) - p.1 = γ ((p.1, b), 1) - p.1 := by
        simpa only [e, f, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul] using he'
      exact (hchart p.1 (mem_ball_zero_iff.mp ha'.1).le).2.1 ha'.2 hb''.2 (sub_left_inj.mp he'')
    change invFunOn e T (N p).2 = w
    rw [← hf]
    exact hLi.leftInvOn_invFunOn ht
  let V : E n × E n → E n := fun p => δ • W (N p)
  have hWs := hW.comp hNd.contDiffOn hN
  have hV : ContDiffOn ℝ ∞ V (shortPairs n r) := hWs.const_smul δ
  refine ⟨G, V, hG, hV, ?_, ?_⟩
  · intro j hj p hp
    let e : E n × E n → E n := fun z => γ (z, 1)
    let A : E n × E n → E n × E n := fun z => (z.1, e z)
    let W' : E n × E n → E n × E n := fun z => (z.1, W (N z))
    have hWs' : ContDiffAt ℝ ∞ W' p :=
      (contDiff_fst.contDiffOn.prodMk hWs).contDiffAt ((isOpen_shortPairs n r).mem_nhds hp)
    have hAw : A ∘ W' =ᶠ[𝓝 p] (ContinuousLinearMap.id ℝ (E n × E n)) := by
      filter_upwards [(isOpen_shortPairs n r).mem_nhds hp] with q hq
      obtain ⟨w, hw, h1, -⟩ := hpre q hq
      change (q.1, γ ((q.1, W (N q)), 1)) = q
      rw [hwp q hq w hw h1, h1]
    have hAt : ContDiff ℝ ∞ e :=
      hsm.comp (contDiff_id.prodMk (contDiff_const (c := (1 : ℝ))))
    obtain ⟨w, hw, h1, -⟩ := hpre p hp
    have hWpoint : W' p = (p.1, w) := by simp [W', hwp p hp w hw h1]
    have hz : W' p ∈ S := hWpoint.symm ▸ hw
    have hx : ‖(W' p).1‖ ≤ 1 / 4 := (mem_ball_zero_iff.mp hz.1).le
    let ef := fun u : E n => e ((W' p).1, u)
    obtain ⟨L, hL, hLnorm⟩ := (hchart (W' p).1 hx).1 (W' p).2 hz.2
    have hD : fderiv ℝ (fun u => δ⁻¹ • (ef u - (W' p).1)) (W' p).2 =
        δ⁻¹ • fderiv ℝ ef (W' p).2 := by
      have hf : DifferentiableAt ℝ ef (W' p).2 := by
        change DifferentiableAt ℝ (e ∘ fun u => ((W' p).1, u)) (W' p).2
        exact (hAt.differentiable (by simp) _).comp _
          ((differentiableAt_const _).prodMk differentiableAt_id)
      exact ((hf.hasFDerivAt.sub_const _).const_smul δ⁻¹).fderiv
    let R : E n →L[ℝ] E n := δ⁻¹ • (L.symm : E n →L[ℝ] E n)
    have hR : R.comp (fderiv ℝ ef (W' p).2) = ContinuousLinearMap.id ℝ (E n) := by
      apply ContinuousLinearMap.ext
      intro u
      change δ⁻¹ • L.symm (fderiv ℝ ef (W' p).2 u) = u
      have hh := DFunLike.congr_fun (hL.trans hD) u
      rw [← map_smul]
      change L u = δ⁻¹ • fderiv ℝ ef (W' p).2 u at hh
      rw [← hh, L.symm_apply_apply]
    have hRnorm : ‖R‖ ≤ δ⁻¹ * 2 := by
      rw [show R = δ⁻¹ • (L.symm : E n →L[ℝ] E n) from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hδ)]
      exact mul_le_mul_of_nonneg_left hLnorm (inv_nonneg.mpr hδ.le)
    obtain ⟨I, hI, hInorm⟩ := exists_shooting_left_inverse
      (hAt.differentiable (by simp) (W' p)) R hR
    have hInorm' : ‖I‖ ≤ M := by
      refine hInorm.trans (add_le_add le_rfl (mul_le_mul hRnorm (add_le_add le_rfl ?_)
        (by positivity) (by positivity)))
      simpa only [← norm_iteratedFDeriv_one] using hjet 1 le_rfl (W' p) hz
    have hAj i (hi : 1 ≤ i) : ‖iteratedFDeriv ℝ i A (W' p)‖ ≤ 1 + C i :=
      (norm_shooting_jet_le hi hAt.contDiffAt).trans (add_le_add le_rfl (hjet i hi _ hz))
    have hjoint := HJ (f := A) (a := ContinuousLinearMap.id ℝ (E n × E n))
      ((contDiff_fst.prodMk hAt).contDiffAt) hWs' hAw I hI hInorm' hAj
      (fun i hi => (norm_positive_linear_jet_le _ i hi p).trans ContinuousLinearMap.norm_id_le) j hj
    let Q := δ • ContinuousLinearMap.snd ℝ (E n) (E n)
    change ‖iteratedFDeriv ℝ j (Q ∘ W') p‖ ≤ _
    rw [Q.iteratedFDeriv_comp_left hWs' (by simp)]
    have hQ : ‖Q‖ ≤ δ := by
      rw [show Q = δ • ContinuousLinearMap.snd ℝ (E n) (E n) from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_pos hδ]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.norm_snd_le ℝ (E n) (E n)) hδ.le
    exact (Q.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul hQ hjoint (norm_nonneg _) hδ.le)
  · intro p hp
    obtain ⟨w, hw, h1, hd, hg, hv, heik⟩ := hpre p hp
    dsimp only [V]
    rw [hwp p hp w hw h1]
    refine ⟨hd, hg, hv, fun hz => ?_, heik⟩
    have hn : w = 0 := (smul_eq_zero.mp hz).resolve_left hδ.ne'
    have hx : p.1 ∈ ball (0 : E n) (1 / 4) := hw.1
    have hx' : p.1 ∈ ball p.1 r := mem_ball_self hr
    obtain ⟨z, -, h2, -, -, hzv, -⟩ := hpre (p.1, p.1)
      (show (p.1, p.1) ∈ shortPairs n r from ⟨hx, hx'⟩)
    have hz₀ : δ • z = 0 := norm_le_zero_iff.mp (by simpa using hzv)
    have hz' : z = 0 := (smul_eq_zero.mp hz₀).resolve_left hδ.ne'
    rw [hn] at h1
    rw [hz'] at h2
    exact h1.symm.trans h2

end LocalCalderon.Thm21.Geom.BG
