module

public import Proof.LocalCalderon.CollarBGUSprayJets
import Proof.LocalCalderon.CollarBGUFlowJets
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter
open scoped ContDiff Topology NNReal
variable {n : ℕ}

/-- Differentiating the Lipschitz deviation from the identity bounds its derivative. -/
theorem norm_id_sub_fderiv_of_approximates_id
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : X → X} {s : Set X} {w : X} {c : ℝ≥0}
    (ha : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ X) s c)
    (hs : s ∈ 𝓝 w) (hf : DifferentiableAt ℝ f w) :
    ‖ContinuousLinearMap.id ℝ X - fderiv ℝ f w‖ ≤ c := by
  have hd : HasFDerivAt (fun x => x - f x)
      (ContinuousLinearMap.id ℝ X - fderiv ℝ f w) w := (hasFDerivAt_id w).sub hf.hasFDerivAt
  have hL : LipschitzOnWith c (fun x => x - f x) s := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha' b hb'
    rw [dist_eq_norm, dist_eq_norm]
    have he : (a - f a) - (b - f b) = -(f a - f b - (a - b)) := by abel
    rw [he, norm_neg]
    exact ha a ha' b hb'
  exact hd.le_of_lipschitzOn hs hL

/-- A differential within `1/2` of the identity has an inverse of norm at most two. -/
theorem inverse_norm_of_norm_id_sub_le_half {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (D : X →L[ℝ] X)
    (hD : ‖ContinuousLinearMap.id ℝ X - D‖ ≤ 1 / 2) :
    ∃ L : X ≃L[ℝ] X, (L : X →L[ℝ] X) = D ∧ ‖(L.symm : X →L[ℝ] X)‖ ≤ 2 := by
  let A := ContinuousLinearMap.id ℝ X - D
  have hA : ‖A‖ ≤ 1 / 2 := hD
  have hlt : ‖A‖ < 1 := hA.trans_lt (by norm_num)
  have hI : D.IsInvertible := by
    apply ContinuousLinearMap.isInvertible_iff_isUnit.mpr
    simpa only [A, ContinuousLinearMap.one_def, sub_sub_cancel] using
      isUnit_one_sub_of_norm_lt_one (x := A) hlt
  obtain ⟨L, hL⟩ := hI
  refine ⟨L, hL, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  let v := L.symm w
  have hw : D v = w := by rw [← hL]; exact L.apply_symm_apply w
  have hAv : v - w = A v := by
    rw [← hw]
    rfl
  change ‖v‖ ≤ 2 * ‖w‖
  have hv : ‖v‖ ≤ ‖w‖ + ‖A‖ * ‖v‖ :=
    (norm_le_insert w v).trans (by
      rw [norm_sub_rev w v, hAv]
      exact add_le_add le_rfl (A.le_opNorm v))
  nlinarith [mul_le_mul_of_nonneg_right hA (norm_nonneg v)]

/-- A uniform smooth shooting chart and its geodesic trajectories. The
endpoint map is normalized by the scale of the initial velocity. -/
theorem uniform_smooth_shooting (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) :
    ∃ δ > (0 : ℝ), δ ≤ 1 / 8 ∧ ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ k : MetricField n,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1)) →
      (∀ x ∈ ball (0 : E n) 1, (k x).IsSymm) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n, Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k x v v) →
      (∀ j a b, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y a b) x‖ ≤ B j) →
      ∃ γ : (E n × E n) × ℝ → E n, ContDiff ℝ ∞ γ ∧
        (∀ j, 1 ≤ j → ∀ z ∈ ball (0 : E n) (1 / 4) ×ˢ ball (0 : E n) (1 / 4),
          ‖iteratedFDeriv ℝ j (fun q => γ (q, 1)) z‖ ≤ C j) ∧
        ∀ x : E n, ‖x‖ ≤ 1 / 4 →
          let s := ball (0 : E n) (1 / 4)
          let e := fun w => γ ((x, w), 1)
          let f := fun w => δ⁻¹ • (e w - x)
          (∀ w ∈ s, (∀ t ∈ Ioo (-1 : ℝ) 2,
            let c := fun r => γ ((x, w), r)
            ContDiffAt ℝ 2 c t ∧
              deriv (deriv c) t + chr k (c t) (deriv c t) (deriv c t) = 0 ∧
              c t ∈ ball 0 (5 / 8)) ∧ γ ((x, w), 0) = x ∧
            HasDerivAt (fun t => γ ((x, w), t)) (δ • w) 0 ∧
            ∀ t ∈ Icc (0 : ℝ) 1, γ ((x, w), t) ∈ ball 0 (1 / 2)) ∧
          (∀ w ∈ s, ∃ L : E n ≃L[ℝ] E n,
            (L : E n →L[ℝ] E n) = fderiv ℝ f w ∧ ‖(L.symm : E n →L[ℝ] E n)‖ ≤ 2) ∧
          (∀ w ∈ s, ‖δ • w‖ ≤ 2 * ‖e w - x‖) ∧
          InjOn e s ∧ closedBall x (δ / 16) ⊆ e '' s := by
  obtain ⟨δ, hδ, hδle, hshoot⟩ := uniform_scaled_spray_shooting (n := n) Λ B hΛ
  obtain ⟨B', hB', Hspray⟩ := uniform_scaled_spray_jet_bounds (n := n) Λ⁻¹ (inv_pos.mpr hΛ) B δ
  obtain ⟨C, hC, Hflow⟩ := exists_uniform_time_one_jet_bounds (X := E n × E n) B' hB'
  refine ⟨δ, hδ, hδle, C, hC, ?_⟩
  intro k hs hm he hb
  obtain ⟨hLip, hnorm, hshoot⟩ := hshoot k hs hm he hb
  have hn (x : E n) (hx : x ∈ ball 0 1) : (k x).det ≠ 0 :=
    (metric_posDef_of_elliptic k x Λ⁻¹ (inv_pos.mpr hΛ) (hm x hx) (he x hx)).det_pos.ne'
  obtain ⟨F, K, hK, hF, hFEq, hΨ, hEq⟩ := scaled_spray_smooth_flow k δ hs hn
  let Ψ := ODE.globalSolution F hK
  have hstate (z : E n × E n) (hz : ‖z‖ ≤ 1 / 4) (α : ℝ → E n × E n) (h0 : α 0 = z)
      (hd : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt α (scaledSpray k δ (α t)) t)
      (hball : ∀ t, ‖α t‖ ≤ 1 / 2) (t : ℝ) (ht : t ∈ Icc 0 1) :
      Ψ z t ∈ ball 0 (1 / 2) := by
    have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsame := hEq α hd hball (hsub ht)
    rw [h0] at hsame
    change α t = Ψ z t at hsame
    rw [← hsame]
    have hn' := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1) (f := α)
      (f' := fun r => scaledSpray k δ (α r)) (C := 1 / 8)
      (fun r hr => (hd r (hsub hr)).hasDerivWithinAt)
      (fun r _ => hnorm _ (mem_closedBall_zero_iff.mpr (hball r))) t ht
    rw [h0, sub_zero] at hn'
    apply mem_ball_zero_iff.mpr
    have ht' := mul_le_mul_of_nonneg_left ht.2 (show (0 : ℝ) ≤ 1 / 8 by norm_num)
    have hh : ‖α t‖ ≤ ‖α t - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (α t - z) z
    linarith
  refine ⟨fun p => (Ψ p.1 p.2).1, contDiff_fst.comp hΨ, ?_, ?_⟩
  · intro j hj z hz
    obtain ⟨G, hG, -⟩ := metric_extension k Λ⁻¹ (inv_pos.mpr hΛ) hs
      (fun x hx => metric_posDef_of_elliptic k x Λ⁻¹ (inv_pos.mpr hΛ) (hm x hx) (he x hx)) he
    have hx : ‖z.1‖ ≤ 1 / 4 := (mem_ball_zero_iff.mp hz.1).le
    obtain ⟨α, hα, -, -, -, -⟩ := hshoot z.1 hx
    obtain ⟨h0, hd, hball⟩ := hα z.2 hz.2
    have hz' : ‖z‖ ≤ 1 / 4 := max_le hx (mem_ball_zero_iff.mp hz.2).le
    have H t (ht : t ∈ Icc (0 : ℝ) 1) := hstate z hz' (α z.2) h0 hd hball t ht
    have heq t (ht : t ∈ Icc (0 : ℝ) 1) :
        F =ᶠ[𝓝 (Ψ z t)] scaledSpray k δ :=
      (hFEq.mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds (H t ht))
    have hsmall t (ht : t ∈ Icc (0 : ℝ) 1) : ‖fderiv ℝ F (Ψ z t)‖ ≤ 1 / 2 := by
      change ‖fderiv ℝ F (Ψ z t)‖ ≤ _
      rw [(heq t ht).fderiv_eq]
      have hs' : closedBall (0 : E n × E n) (1 / 2) ∈ 𝓝 (Ψ z t) :=
        mem_of_superset (isOpen_ball.mem_nhds (H t ht)) ball_subset_closedBall
      have hDiff : DifferentiableAt ℝ (scaledSpray k δ) (Ψ z t) :=
        ((hF.contDiffAt.congr_of_eventuallyEq (heq t ht).symm).differentiableAt (by simp))
      exact (hDiff.hasFDerivAt.le_of_lipschitzOn hs' hLip).trans (by norm_num)
    have hbound i (hi : 1 ≤ i) t (ht : t ∈ Icc (0 : ℝ) 1) :
        ‖iteratedFDeriv ℝ i F (Ψ z t)‖ ≤ B' i := by
      change ‖iteratedFDeriv ℝ i F (Ψ z t)‖ ≤ _
      rw [((heq t ht).iteratedFDeriv (𝕜 := ℝ) i).self_of_nhds]
      have hnorm' := mem_ball_zero_iff.mp (H t ht)
      exact Hspray k G hG he hb i hi (Ψ z t)
        (mem_ball_zero_iff.mpr ((norm_fst_le _).trans_lt (hnorm'.trans (by norm_num))))
        ((norm_snd_le _).trans (hnorm'.le.trans (by norm_num)))
    have htime := Hflow F hF K hK z hsmall hbound j hj
    let P := ContinuousLinearMap.fst ℝ (E n) (E n)
    change ‖iteratedFDeriv ℝ j (P ∘ fun z => Ψ z 1) z‖ ≤ C j
    have hsmooth : ContDiff ℝ ∞ (fun z => Ψ z 1) :=
      hΨ.comp (contDiff_id.prodMk (contDiff_const (c := (1 : ℝ))))
    rw [P.iteratedFDeriv_comp_left hsmooth.contDiffAt (by simp)]
    exact (P.norm_compContinuousMultilinearMap_le _).trans (by
      simpa only [one_mul] using mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ (E n) (E n))
        htime (norm_nonneg (iteratedFDeriv ℝ j (fun z => Ψ z 1) z)) zero_le_one)
  · intro x hx
    dsimp only
    obtain ⟨α, hα, hcenter, happ, hi, himg⟩ := hshoot x hx
    have heq w (hw : w ∈ ball (0 : E n) (1 / 4)) :
        EqOn (α w) (Ψ (x, w)) (Ioo (-1 : ℝ) 2) := by
      simpa only [(hα w hw).1] using hEq (α w) (hα w hw).2.1 (hα w hw).2.2
    have hend w (hw : w ∈ ball (0 : E n) (1 / 4)) : (α w 1).1 = (Ψ (x, w) 1).1 :=
      congrArg Prod.fst (heq w hw (by norm_num))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      let c := fun t => (α w t).1
      have hγ : EqOn c (fun t => (Ψ (x, w) t).1) (Ioo (-1 : ℝ) 2) :=
        fun t ht => congrArg Prod.fst (heq w hw ht)
      have h0 : c 0 = x := congrArg Prod.fst (hα w hw).1
      have hd t (ht : t ∈ Ioo (-1 : ℝ) 2) : HasDerivAt c (δ • (α w t).2) t :=
        (ContinuousLinearMap.fst ℝ (E n) (E n)).hasFDerivAt.comp_hasDerivAt t ((hα w hw).2.1 t ht)
      have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨?_, (hγ (by norm_num)).symm.trans h0, ?_, ?_⟩
      · intro t ht
        have hg := scaled_spray_geod_on k δ hs hn (α w) (hα w hw).2.1 (hα w hw).2.2 t ht
        have hv : c =ᶠ[𝓝 t] fun t => (Ψ (x, w) t).1 :=
          hγ.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
        refine ⟨hg.1.congr_of_eventuallyEq hv.symm, ?_, ?_⟩
        · simpa only [← hv.self_of_nhds, ← hv.deriv_eq, ← hv.deriv.deriv_eq] using hg.2
        · have hh : c t ∈ ball 0 (5 / 8) := mem_ball_zero_iff.mpr
            ((norm_fst_le (α w t)).trans_lt (((hα w hw).2.2 t).trans_lt (by norm_num)))
          exact (show c t = (Ψ (x, w) t).1 from hv.self_of_nhds) ▸ hh
      · have hd0 := hd 0 (by norm_num)
        rw [(hα w hw).1] at hd0
        exact hd0.congr_of_eventuallyEq
          (hγ.eventuallyEq_of_mem
            (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1) 2))).symm
      · intro t ht
        have hh := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
          (f := c) (f' := fun t => δ • (α w t).2) (C := δ / 2)
          (fun r hr => (hd r (hsub hr)).hasDerivWithinAt)
          (fun r _ => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ, div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans ((hα w hw).2.2 r)) hδ.le)
          t ht
        rw [h0, sub_zero] at hh
        change (fun t => (Ψ (x, w) t).1) t ∈ ball 0 (1 / 2)
        rw [← hγ (hsub ht)]
        apply mem_ball_zero_iff.mpr
        calc
          ‖c t‖ ≤ ‖c t - x‖ + ‖x‖ := by
            simpa only [sub_add_cancel] using norm_add_le (c t - x) x
          _ ≤ δ / 2 * t + 1 / 4 := add_le_add hh hx
          _ ≤ (1 : ℝ) / 8 / 2 * 1 + 1 / 4 := by
            refine add_le_add ?_ le_rfl
            calc
              δ / 2 * t ≤ ((1 : ℝ) / 8 / 2) * t :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδle (by norm_num)) ht.1
              _ ≤ _ := mul_le_mul_of_nonneg_left ht.2 (by norm_num)
          _ < 1 / 2 := by norm_num
    · intro w hw
      have ha' : ApproximatesLinearOn (fun v : E n => δ⁻¹ • ((Ψ (x, v) 1).1 - x))
          (ContinuousLinearMap.id ℝ _) (ball 0 (1 / 4)) (1 / 2) := by
        intro v hv u hu
        simpa only [hend v hv, hend u hu] using happ v hv u hu
      have hfixed : ContDiff ℝ ∞ (fun v : E n => (Ψ (x, v) 1).1) :=
        contDiff_fst.comp (hΨ.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const))
      exact inverse_norm_of_norm_id_sub_le_half _
        (norm_id_sub_fderiv_of_approximates_id ha' (isOpen_ball.mem_nhds hw)
          (((hfixed.sub (contDiff_const (c := x))).const_smul δ⁻¹).differentiable (by simp)).differentiableAt)
    · intro w hw
      have hzero : (0 : E n) ∈ ball 0 (1 / 4) := mem_ball_self (by norm_num)
      have hh := happ w hw 0 hzero
      simp only [ContinuousLinearMap.id_apply, sub_zero, hcenter, sub_self, smul_zero,
        hend w hw] at hh
      have hnorm := norm_le_insert (δ⁻¹ • ((Ψ (x, w) 1).1 - x) : E n) w
      have hle : ‖w‖ ≤ 2 * (δ⁻¹ * ‖(Ψ (x, w) 1).1 - x‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)] at hnorm
        norm_num at hh
        linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      calc
        _ ≤ δ * (2 * (δ⁻¹ * ‖(Ψ (x, w) 1).1 - x‖)) := mul_le_mul_of_nonneg_left hle hδ.le
        _ = _ := by field_simp
    · intro v hv w hw h
      exact hi hv hw ((hend v hv).trans (h.trans (hend w hw).symm))
    · intro y hy
      obtain ⟨w, hw, hew⟩ := himg hy
      exact ⟨w, hw, (hend w hw).symm.trans hew⟩

end LocalCalderon.Thm21.Geom.BG
