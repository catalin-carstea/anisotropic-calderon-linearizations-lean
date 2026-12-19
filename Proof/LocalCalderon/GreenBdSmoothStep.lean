module

public import Proof.LocalCalderon.GreenBdSmoothQ
public import Proof.LocalCalderon.GreenBdSmoothHessian
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB.SM

open MeasureTheory TopologicalSpace Metric Set Filter
open scoped ContDiff ENNReal

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem hess_clm {g : E n → ℂ} {z : E n} (hg : ContDiffAt ℝ 2 g z) (s : ℂ →L[ℝ] ℝ) (u v : E n) :
    fderiv ℝ (fderiv ℝ (fun y => s (g y))) z u v = s (fderiv ℝ (fderiv ℝ g) z u v) := by
  have h1 := iteratedFDeriv_two_apply (𝕜 := ℝ) (fun y => s (g y)) z (![u, v] : Fin 2 → E n)
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) g z (![u, v] : Fin 2 → E n)
  have h3 : iteratedFDeriv ℝ 2 (s ∘ g) z = s.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 g z) :=
    s.iteratedFDeriv_comp_left hg le_rfl
  have h4 : iteratedFDeriv ℝ 2 (fun y => s (g y)) z (![u, v] : Fin 2 → E n) =
      s (iteratedFDeriv ℝ 2 g z (![u, v] : Fin 2 → E n)) := by
    have := congrArg (fun F => F (![u, v] : Fin 2 → E n)) h3
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at this
    exact this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  rw [← h1, ← h2]
  exact h4

theorem Good.norm_le {S : Set (E n)} {N : ℕ} {K : ℝ} {f : E n → ℂ} (h : Good S N K f) {z : E n}
    (hz : z ∈ S) : ‖f z‖ ≤ K := by
  simpa using h.2 0 (Nat.zero_le _) z hz

theorem Good.continuousOn {S : Set (E n)} {N : ℕ} {K : ℝ} {f : E n → ℂ} (h : Good S N K f) :
    ContinuousOn f S := h.1.continuousOn

theorem evalSum_continuousOn {w : E n → ℂ} {S : Set (E n)} (hS : IsOpen S)
    (hw : ContDiffOn ℝ ∞ w S) (ts : List (Term n)) (hcs : ∀ t ∈ ts, ContDiffOn ℝ ∞ t.coef S) :
    ContinuousOn (fun y => evalSum w ts y) S := fun z hz =>
  (evalSum_differentiableAt (hw.contDiffAt (hS.mem_nhds hz)) ts fun t ht =>
    ((hcs t ht).contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)).continuousAt.continuousWithinAt

theorem hess_comp (hp : 1 < p) (hpt : p ≠ ⊤) {lam K : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) :
    ∃ δ > 0, ∃ Ch ≥ 0, ∀ {k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {w : E n → ℂ} {m : E n → Matrix (Fin n) (Fin n) ℝ} {b : E n → Fin n → ℂ} {c : E n → ℂ},
      ContDiffOn ℝ ∞ w (ball (0 : E n) 1) →
      (∀ i j, Good (ball (0 : E n) 1) k K (fun z => (m z i j : ℂ))) →
      (∀ i, Good (ball (0 : E n) 1) k K (fun z => b z i)) →
      Good (ball (0 : E n) 1) k K c →
      (∀ y ∈ ball (0 : E n) 1, ∀ i j, |m y i j - A i j| ≤ δ) →
      (∀ z ∈ ball (0 : E n) 1, ∑ i, ∑ j, (m z i j : ℂ) * jet w 2 ![i, j] z =
        ∑ i, b z i * jet w 1 ![i] z + c z * w z) →
      ∀ {l : ℕ}, l ≤ k → ∀ (p' : Fin l → Fin n) (s : ℂ →L[ℝ] ℝ), (∀ x, ‖s x‖ ≤ ‖x‖) →
      ∀ {R r : ℝ}, 0 ≤ r → r < R → R ≤ 3 / 4 →
      (R - r) ^ 2 * lpNorm (fun y => ‖fderiv ℝ (fderiv ℝ (fun z => s (jet w l p' z))) y‖) p
          (volume.restrict (ball (0 : E n) r)) ≤
        Ch * ((Mlen n l * K + 1) * lpNorm (Qf w (l + 1)) p (volume.restrict (ball (0 : E n) R))) := by
  obtain ⟨δ, hδ, C, hC, hest⟩ := GB.classical_hessian_ball (n := n) (p := p) hp hpt hlam hK
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro k A hA w m b c hw hm hb hc hosc heq l hl p' s hs R r hr hrR hR
  have hS : IsOpen (ball (0 : E n) 1) := isOpen_ball
  have hRsub : closedBall (0 : E n) R ⊆ ball (0 : E n) 1 := fun x hx => by
    rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hx; linarith
  have hBsub : ball (0 : E n) R ⊆ ball (0 : E n) 1 := ball_subset_closedBall.trans hRsub
  have hRR : closedBall (0 : E n) (3 / 4) ⊆ ball (0 : E n) 1 := fun x hx => by
    rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hx; linarith
  obtain ⟨ts, hE, hG, hlen⟩ := lift hS hw hm hb hc heq l hl p'
  -- the smooth function
  have hgc : ∀ z ∈ ball (0 : E n) 1, ContDiffAt ℝ ∞ (jet w l p') z := fun z hz =>
    contDiffAt_jet (hw.contDiffAt (hS.mem_nhds hz)) l p'
  have hvc : ∀ z ∈ ball (0 : E n) 1, ContDiffAt ℝ ∞ (fun y => s (jet w l p' y)) z := fun z hz =>
    s.contDiff.contDiffAt.comp z (hgc z hz)
  have hv2 : ContDiffOn ℝ 2 (fun y => s (jet w l p' y)) (closedBall (0 : E n) R) := fun z hz =>
    ((hvc z (hRsub hz)).of_le (by norm_num)).contDiffWithinAt
  have hmeas : AEStronglyMeasurable (fun y => (fun i j => m y i j : Fin n → Fin n → ℝ))
      (volume.restrict (ball (0 : E n) R)) := by
    have : ContinuousOn (fun y => (fun i j => m y i j : Fin n → Fin n → ℝ)) (ball (0 : E n) R) := by
      refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
      have := ((hm i j).1.continuousOn.mono hBsub)
      exact Complex.continuous_re.comp_continuousOn this |>.congr fun z _ => by simp
    exact this.aestronglyMeasurable measurableSet_ball
  have hf_cont : ContinuousOn (fun y => s (evalSum w ts y)) (ball (0 : E n) R) :=
    s.continuous.comp_continuousOn
      ((evalSum_continuousOn hS hw ts fun t ht => (hG t ht).1.1).mono hBsub)
  have hg_cont : ContinuousOn (fun y => s (jet w l p' y)) (ball (0 : E n) R) := fun z hz =>
    (hvc z (hBsub hz)).continuousAt.continuousWithinAt
  have hmain := hest hA hr hrR (by linarith) hmeas
    (fun y hy i j => hosc y (hBsub hy) i j)
    (fun y hy i j => by
      have := (hm i j).norm_le (hBsub hy)
      simpa using this) hv2 (f := fun y => s (evalSum w ts y)) ?_
  · -- bound the forcing and the function in terms of `Qf`
    have hQ : MemLp (Qf w (l + 1)) p (volume.restrict (ball (0 : E n) R)) :=
      memLp_Qf hS hw hR hRR (l + 1)
    have hf_le : lpNorm (fun y => s (evalSum w ts y)) p (volume.restrict (ball (0 : E n) R)) ≤
        (Mlen n l * K) * lpNorm (Qf w (l + 1)) p (volume.restrict (ball (0 : E n) R)) := by
      refine lpNorm_le_mul_lpNorm_of_ae_le_mul
        (hf_cont.aestronglyMeasurable measurableSet_ball) hQ ?_
      filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : E n)) (ε := R))] with y hy
      have hy1 := hBsub hy
      have h1 := norm_evalSum_le w y hK (T := l + 1) ts fun t ht =>
        ⟨(hG t ht).1.norm_le hy1, (hG t ht).2⟩
      have h2 : ((ts.length : ℝ)) ≤ Mlen n l := by exact_mod_cast hlen
      rw [Real.norm_of_nonneg (Qf_nonneg w (l + 1) y)]
      calc ‖s (evalSum w ts y)‖ ≤ ‖evalSum w ts y‖ := hs _
        _ ≤ _ := h1
        _ ≤ (Mlen n l * K) * Qf w (l + 1) y := by
          unfold Qf
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hK)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hg_le : lpNorm (fun y => s (jet w l p' y)) p (volume.restrict (ball (0 : E n) R)) ≤
        1 * lpNorm (Qf w (l + 1)) p (volume.restrict (ball (0 : E n) R)) := by
      refine lpNorm_le_mul_lpNorm_of_ae_le_mul
        (hg_cont.aestronglyMeasurable measurableSet_ball) hQ ?_
      filter_upwards with y
      calc ‖s (jet w l p' y)‖ ≤ ‖jet w l p' y‖ := hs _
        _ ≤ ‖iteratedFDeriv ℝ l w y‖ := norm_jet_le w l p' y
        _ ≤ Qf w (l + 1) y := norm_le_Qf w (by omega) y
        _ = 1 * ‖Qf w (l + 1) y‖ := by
          rw [one_mul, Real.norm_of_nonneg (Qf_nonneg w _ y)]
    have hR0 : 0 ≤ R := by linarith
    have hR2 : R ^ 2 ≤ 1 := by nlinarith
    have hX := lpNorm_nonneg (f := Qf w (l + 1)) (p := p) (μ := volume.restrict (ball (0 : E n) R))
    have hfn := lpNorm_nonneg (f := fun y => s (evalSum w ts y)) (p := p)
      (μ := volume.restrict (ball (0 : E n) R))
    calc _ ≤ _ := hmain
      _ ≤ C * (1 * ((Mlen n l * K) * lpNorm (Qf w (l + 1)) p (volume.restrict (ball (0 : E n) R))) +
          1 * lpNorm (Qf w (l + 1)) p (volume.restrict (ball (0 : E n) R))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC
        · exact mul_le_mul hR2 hf_le hfn zero_le_one
        · exact hg_le
      _ = _ := by ring
  · intro y hy
    have hy1 := hBsub hy
    have hgy : ContDiffAt ℝ 2 (jet w l p') y := (hgc y hy1).of_le (by norm_num)
    have hterm : ∀ i j, fderiv ℝ (fderiv ℝ (fun z => s (jet w l p' z))) y (axis i) (axis j) =
        s (jet w (l + 2) (Fin.cons i (Fin.cons j p')) y) := fun i j => by
      rw [hess_clm hgy, jet_two hS hw hy1]
    simp only [hterm]
    rw [← hE y hy1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.real_smul, map_smul, smul_eq_mul]

theorem re_norm_le (x : ℂ) : ‖Complex.reCLM x‖ ≤ ‖x‖ := by
  simpa using Complex.abs_re_le_norm x

theorem im_norm_le (x : ℂ) : ‖Complex.imCLM x‖ ≤ ‖x‖ := by
  simpa using Complex.abs_im_le_norm x

/-- Hessian norm of a real component of a jet. -/
def Hn (w : E n → ℂ) (s : ℂ →L[ℝ] ℝ) (l : ℕ) (p' : Fin l → Fin n) (y : E n) : ℝ :=
  ‖fderiv ℝ (fderiv ℝ (fun z => s (jet w l p' z))) y‖

theorem continuousOn_Hn {w : E n → ℂ} (hw : ContDiffOn ℝ ∞ w (ball (0 : E n) 1))
    (s : ℂ →L[ℝ] ℝ) (l : ℕ) (p' : Fin l → Fin n) :
    ContinuousOn (Hn w s l p') (ball (0 : E n) 1) := by
  have hS : IsOpen (ball (0 : E n) 1) := isOpen_ball
  have hv : ContDiffOn ℝ ∞ (fun y => s (jet w l p' y)) (ball (0 : E n) 1) := fun z hz =>
    (s.contDiff.contDiffAt.comp z (contDiffAt_jet (hw.contDiffAt (hS.mem_nhds hz)) l p')
      ).contDiffWithinAt
  have h1 := hv.fderiv_of_isOpen hS (m := ∞) (by simp)
  have h2 := h1.fderiv_of_isOpen hS (m := ∞) (by simp)
  exact h2.continuousOn.norm

theorem jet_le_hess {w : E n → ℂ} (hw : ContDiffOn ℝ ∞ w (ball (0 : E n) 1)) {y : E n}
    (hy : y ∈ ball (0 : E n) 1) (l : ℕ) (p' : Fin l → Fin n) (c b : Fin n) :
    ‖jet w (l + 2) (Fin.cons c (Fin.cons b p')) y‖ ≤
      Hn w Complex.reCLM l p' y + Hn w Complex.imCLM l p' y := by
  have hS : IsOpen (ball (0 : E n) 1) := isOpen_ball
  have hgy : ContDiffAt ℝ 2 (jet w l p') y :=
    (contDiffAt_jet (hw.contDiffAt (hS.mem_nhds hy)) l p').of_le (by norm_num)
  rw [jet_two hS hw hy]
  set z := fderiv ℝ (fderiv ℝ (jet w l p')) y (axis c) (axis b)
  have hre := hess_clm hgy Complex.reCLM (axis c) (axis b)
  have him := hess_clm hgy Complex.imCLM (axis c) (axis b)
  have hb : ∀ (s : ℂ →L[ℝ] ℝ), |fderiv ℝ (fderiv ℝ (fun z => s (jet w l p' z))) y (axis c) (axis b)|
      ≤ Hn w s l p' y := fun s => by
    have := (fderiv ℝ (fderiv ℝ (fun z => s (jet w l p' z))) y).le_opNorm₂ (axis c) (axis b)
    simpa [Hn, axis] using this
  have h1 := hb Complex.reCLM
  have h2 := hb Complex.imCLM
  rw [hre] at h1
  rw [him] at h2
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at h1 h2
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add h1 h2)

theorem cons_cons_tail {l : ℕ} (q : Fin (l + 2) → Fin n) :
    q = Fin.cons (q 0) (Fin.cons (q 1) (fun j : Fin l => q j.succ.succ)) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp

theorem step_Qf (hp : 1 < p) (hpt : p ≠ ⊤) {lam K : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) :
    ∃ δ > 0, ∃ Ch ≥ 0, ∀ {k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {w : E n → ℂ} {m : E n → Matrix (Fin n) (Fin n) ℝ} {b : E n → Fin n → ℂ} {c : E n → ℂ},
      ContDiffOn ℝ ∞ w (ball (0 : E n) 1) →
      (∀ i j, Good (ball (0 : E n) 1) k K (fun z => (m z i j : ℂ))) →
      (∀ i, Good (ball (0 : E n) 1) k K (fun z => b z i)) →
      Good (ball (0 : E n) 1) k K c →
      (∀ y ∈ ball (0 : E n) 1, ∀ i j, |m y i j - A i j| ≤ δ) →
      (∀ z ∈ ball (0 : E n) 1, ∑ i, ∑ j, (m z i j : ℂ) * jet w 2 ![i, j] z =
        ∑ i, b z i * jet w 1 ![i] z + c z * w z) →
      ∀ {l : ℕ}, l ≤ k → ∀ {R r : ℝ}, 0 ≤ r → r < R → R ≤ 3 / 4 →
      lpNorm (Qf w (l + 2)) p (volume.restrict (ball (0 : E n) r)) ≤
        (1 + (n : ℝ) ^ (l + 2) * 2 * (Ch * (Mlen n l * K + 1)) * ((R - r) ^ 2)⁻¹) *
          lpNorm (Qf w (l + 1)) p (volume.restrict (ball (0 : E n) R)) := by
  obtain ⟨δ, hδ, Ch, hCh, hh⟩ := hess_comp (n := n) (p := p) hp hpt hlam hK
  refine ⟨δ, hδ, Ch, hCh, ?_⟩
  intro k A hA w m b c hw hm hb hc hosc heq l hl R r hr hrR hR
  have hS : IsOpen (ball (0 : E n) 1) := isOpen_ball
  have hRR : closedBall (0 : E n) (3 / 4) ⊆ ball (0 : E n) 1 := fun x hx => by
    rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hx; linarith
  have hrR' : r ≤ 3 / 4 := by linarith
  have hRr : 0 < (R - r) ^ 2 := by have : 0 < R - r := by linarith
                                   positivity
  set X := lpNorm (Qf w (l + 1)) p (volume.restrict (ball (0 : E n) R)) with hXdef
  have hX0 : 0 ≤ X := lpNorm_nonneg
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  let pq : (Fin (l + 2) → Fin n) → Fin l → Fin n := fun q j => q j.succ.succ
  have hHb : ∀ (s : ℂ →L[ℝ] ℝ), (∀ x, ‖s x‖ ≤ ‖x‖) → ∀ q : Fin (l + 2) → Fin n,
      lpNorm (Hn w s l (pq q)) p (volume.restrict (ball (0 : E n) r)) ≤
        ((R - r) ^ 2)⁻¹ * (Ch * ((Mlen n l * K + 1) * X)) := fun s hs q => by
    have := hh hA hw hm hb hc hosc heq hl (pq q) s hs hr hrR hR
    rw [inv_mul_eq_div, le_div_iff₀ hRr, mul_comm]
    exact this
  have hmemH : ∀ (s : ℂ →L[ℝ] ℝ) q, MemLp (Hn w s l (pq q)) p
      (volume.restrict (ball (0 : E n) r)) := fun s q =>
    memLp_of_continuousOn_closedBall hrR' ((continuousOn_Hn hw s l (pq q)).mono hRR)
  have hmemD : MemLp (fun y => ‖iteratedFDeriv ℝ (l + 2) w y‖) p
      (volume.restrict (ball (0 : E n) r)) :=
    memLp_norm_iteratedFDeriv hS hw hrR' hRR (l + 2)
  have hmemQ1 : MemLp (Qf w (l + 1)) p (volume.restrict (ball (0 : E n) r)) :=
    memLp_Qf hS hw hrR' hRR (l + 1)
  -- the top-order derivative
  have hD : lpNorm (fun y => ‖iteratedFDeriv ℝ (l + 2) w y‖) p
      (volume.restrict (ball (0 : E n) r)) ≤
      (n : ℝ) ^ (l + 2) * 2 * (((R - r) ^ 2)⁻¹ * (Ch * ((Mlen n l * K + 1) * X))) := by
    let g : (Fin (l + 2) → Fin n) → E n → ℝ := fun q => Hn w Complex.reCLM l (pq q) +
      Hn w Complex.imCLM l (pq q)
    have hg : ∀ q, MemLp (g q) p (volume.restrict (ball (0 : E n) r)) := fun q =>
      (hmemH _ q).add (hmemH _ q)
    have hsum : MemLp (∑ q, g q) p (volume.restrict (ball (0 : E n) r)) :=
      memLp_finsetSum' _ fun q _ => hg q
    have h1 := lpNorm_le_mul_lpNorm_of_ae_le_mul hmemD.aestronglyMeasurable hsum (c := 1) (by
      filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : E n)) (ε := r))] with y hy
      have hy1 : y ∈ ball (0 : E n) 1 := (ball_subset_ball (by linarith : r ≤ 1)) hy
      have hnn : 0 ≤ (∑ q, g q) y := by
        rw [Finset.sum_apply]
        exact Finset.sum_nonneg fun q _ => by simp only [g, Pi.add_apply, Hn]; positivity
      rw [one_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (norm_nonneg _), Finset.sum_apply]
      refine (norm_multilinear_le_sum (iteratedFDeriv ℝ (l + 2) w y)).trans ?_
      refine Finset.sum_le_sum fun q _ => ?_
      have hq := cons_cons_tail q
      have := jet_le_hess hw hy1 l (pq q) (q 0) (q 1)
      show ‖jet w (l + 2) q y‖ ≤ _
      rw [hq]
      exact this)
    have h2 := lpNorm_sum_le (s := Finset.univ) (fun q _ => hg q) hp1
    have h3 : ∀ q, lpNorm (g q) p (volume.restrict (ball (0 : E n) r)) ≤
        2 * (((R - r) ^ 2)⁻¹ * (Ch * ((Mlen n l * K + 1) * X))) := fun q =>
      (lpNorm_add_le (hmemH _ q) hp1).trans (by
        have := hHb Complex.reCLM re_norm_le q
        have := hHb Complex.imCLM im_norm_le q
        linarith)
    calc _ ≤ 1 * lpNorm (∑ q, g q) p (volume.restrict (ball (0 : E n) r)) := h1
      _ ≤ _ := by
        rw [one_mul]
        refine h2.trans ((Finset.sum_le_sum fun q _ => h3 q).trans ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring_nf
        exact le_rfl
  have hQ2 : Qf w (l + 2) = Qf w (l + 1) + fun y => ‖iteratedFDeriv ℝ (l + 2) w y‖ := by
    funext y; exact Qf_succ w (l + 1) y
  rw [hQ2]
  have hmono : lpNorm (Qf w (l + 1)) p (volume.restrict (ball (0 : E n) r)) ≤ X :=
    lpNorm_Qf_mono_radius hS hw hrR.le hR hRR (l + 1)
  calc _ ≤ _ := lpNorm_add_le hmemQ1 hp1
    _ ≤ X + (n : ℝ) ^ (l + 2) * 2 * (((R - r) ^ 2)⁻¹ * (Ch * ((Mlen n l * K + 1) * X))) :=
        add_le_add hmono hD
    _ = _ := by ring

end LocalCalderon.Thm21.GB.SM
