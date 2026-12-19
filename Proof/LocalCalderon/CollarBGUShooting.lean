module

public import Proof.LocalCalderon.CollarBGUEndpoint
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric
open scoped NNReal ContDiff
variable {n : ℕ}

/-- The small initial velocities give an injective endpoint map whose image
contains a ball of uniform radius around the initial position. -/
theorem scaled_spray_shooting (k : MetricField n) (A D : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : δ * (1 + (n : ℝ)^3 * A) ≤ 1 / 8)
    (hlip : δ * (1 + (n : ℝ)^3 * ((D : ℝ) + 2 * A)) ≤ 1 / 8)
    (hA : ∀ x ∈ ball (0 : E n) 1, ∀ i j l, |christoffel k x i j l| ≤ A)
    (hD : ∀ x ∈ ball (0 : E n) 1, ∀ y ∈ ball (0 : E n) 1, ∀ i j l,
      |christoffel k x i j l - christoffel k y i j l| ≤ D * ‖x - y‖)
    (x : E n) (hx : ‖x‖ ≤ 1 / 4) :
    ∃ α : E n → ℝ → E n × E n,
      (∀ w ∈ ball (0 : E n) (1 / 4), α w 0 = (x, w) ∧
        (∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt (α w) (scaledSpray k δ (α w t)) t) ∧
        ∀ t, ‖α w t‖ ≤ 1 / 2) ∧
      (α 0 1).1 = x ∧
      ApproximatesLinearOn (fun w => δ⁻¹ • ((α w 1).1 - x))
        (ContinuousLinearMap.id ℝ (E n)) (ball 0 (1 / 4)) (1 / 2) ∧
      InjOn (fun w => (α w 1).1) (ball 0 (1 / 4)) ∧
      closedBall x (δ / 16) ⊆ (fun w => (α w 1).1) '' ball 0 (1 / 4) := by
  let s := ball (0 : E n) (1 / 4)
  have hs : IsOpen s := isOpen_ball
  have hzero : (0 : E n) ∈ s := mem_ball_self (by norm_num)
  have hex (w : E n) (hw : w ∈ s) :
      ∃ α : ℝ → E n × E n, α 0 = (x, w) ∧
        (∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt α (scaledSpray k δ (α t)) t) ∧
        ∀ t, ‖α t‖ ≤ 1 / 2 := by
    apply scaled_spray_exists k A D δ hδ.le hsmall hA hD
    exact max_le hx (mem_ball_zero_iff.mp hw).le
  classical
  let α : E n → ℝ → E n × E n := fun w =>
    if hw : w ∈ s then if w = 0 then fun _ => (x, 0) else (hex w hw).choose else fun _ => 0
  have hα w (hw : w ∈ s) : α w 0 = (x, w) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt (α w) (scaledSpray k δ (α w t)) t) ∧
      ∀ t, ‖α w t‖ ≤ 1 / 2 := by
    by_cases h : w = 0
    · subst w
      have he : scaledSpray k δ (x, 0) = 0 := by simp [scaledSpray, chr]
      have hconst : α 0 = fun _ => (x, 0) := by simp [α, hw]
      rw [hconst]
      refine ⟨rfl, fun t _ => ?_, fun _ => ?_⟩
      · rw [he]
        exact hasDerivAt_const t _
      · simpa [Prod.norm_def] using hx.trans (show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num)
    simpa only [α, dite_eq_left hw, ite_eq_right h] using (hex w hw).choose_spec
  let K : ℝ≥0 := ⟨1 + (n : ℝ)^3 * ((D : ℝ) + 2 * A), by positivity⟩
  let c : ℝ≥0 := 1 / 2
  let f : E n → E n := fun w => δ⁻¹ • ((α w 1).1 - x)
  have hcenter : (α 0 1).1 = x := by simp [α, hzero]
  have hf₀ : f 0 = 0 := by simp [f, α, hzero]
  have hF : LipschitzOnWith K (scaledSpray k 1) (closedBall 0 (1 / 2)) := by
    have h := scaled_spray_lipschitz k A D 1 zero_le_one hA hD
    simpa only [K, one_mul] using h
  have ha := normalized_endpoint_approximation (scaledSpray k 1) s (closedBall 0 (1 / 2))
    x δ hδ K hF (fun z _ => by simp [scaledSpray]) α
    (fun w hw => (hα w hw).1)
    (fun w hw t _ => by simpa [dist_zero_right] using (hα w hw).2.2 t)
    (fun w hw t ht => by
      obtain ⟨ht₀, ht₁⟩ := ht
      simpa [scaledSpray] using (hα w hw).2.1 t ⟨by linarith, by linarith⟩)
  have hc : δ * (K : ℝ) * Real.exp (δ * K) ≤ (c : ℝ) := by
    have hk : δ * (K : ℝ) ≤ 1 / 8 := hlip
    have he := (Real.exp_le_exp.mpr (hk.trans (by norm_num))).trans Real.exp_one_lt_three.le
    calc
      _ ≤ (1 / 8 : ℝ) * 3 := mul_le_mul hk he (Real.exp_pos _).le (by norm_num)
      _ ≤ _ := by norm_num [c]
  let L : E n ≃L[ℝ] E n := ContinuousLinearEquiv.refl ℝ (E n)
  have happ : ApproximatesLinearOn f (L : E n →L[ℝ] E n) s c := by
    intro a ha' b hb'
    exact (ha a ha' b hb').trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rcases subsingleton_or_nontrivial (E n) with hE | hE
  · exact ⟨α, hα, hcenter, happ, fun a _ b _ _ => Subsingleton.elim a b,
      fun y _ => ⟨0, hzero, Subsingleton.elim _ _⟩⟩
  have hnorm : ‖(L.symm : E n →L[ℝ] E n)‖₊ = 1 := by
    apply NNReal.eq
    exact ContinuousLinearMap.norm_id
  have hsub : closedBall (0 : E n) (1 / 8) ⊆ s := closedBall_subset_ball (by norm_num)
  obtain ⟨hi, himg⟩ := quantitative_inverse_step f L s c happ
    (Or.inr (by rw [hnorm]; norm_num [c])) hs
    (show (0 : ℝ) ≤ 1 / 8 by norm_num) hsub
  refine ⟨α, hα, hcenter, happ, fun a ha' b hb' hab => hi ha' hb' (by simp [f, hab]), ?_⟩
  intro y hy
  have hy' : δ⁻¹ • (y - x) ∈ closedBall (f 0)
      (((‖(L.symm : E n →L[ℝ] E n)‖₊⁻¹ : ℝ) - (c : ℝ)) * (1 / 8)) := by
    rw [hf₀, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
    have hy'' : ‖y - x‖ ≤ δ / 16 := by simpa [dist_eq_norm] using hy
    calc
      _ ≤ δ⁻¹ * (δ / 16) := mul_le_mul_of_nonneg_left hy'' (inv_nonneg.mpr hδ.le)
      _ = 1 / 16 := by field_simp
      _ ≤ _ := by rw [hnorm]; norm_num [c]
  obtain ⟨w, hw, hw'⟩ := himg hy'
  refine ⟨w, hw, ?_⟩
  have he := congrArg (fun z : E n => δ • z) hw'
  have he' : (α w 1).1 - x = y - x := by
    simpa only [f, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul] using he
  exact sub_left_inj.mp he'

/-- Uniform inversion of the endpoint map for the metric family used in BG. -/
theorem uniform_scaled_spray_shooting (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) :
    ∃ δ > (0 : ℝ), δ ≤ 1 / 8 ∧ ∀ k : MetricField n,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1)) →
      (∀ x ∈ ball (0 : E n) 1, (k x).IsSymm) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n, Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k x v v) →
      (∀ j a b, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y a b) x‖ ≤ B j) →
      LipschitzOnWith (1 / 8) (scaledSpray k δ) (closedBall 0 (1 / 2)) ∧
      (∀ q ∈ closedBall (0 : E n × E n) (1 / 2), ‖scaledSpray k δ q‖ ≤ 1 / 8) ∧
      ∀ x : E n, ‖x‖ ≤ 1 / 4 →
        ∃ α : E n → ℝ → E n × E n,
          (∀ w ∈ ball (0 : E n) (1 / 4), α w 0 = (x, w) ∧
            (∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt (α w) (scaledSpray k δ (α w t)) t) ∧
            ∀ t, ‖α w t‖ ≤ 1 / 2) ∧
          (α 0 1).1 = x ∧
          ApproximatesLinearOn (fun w => δ⁻¹ • ((α w 1).1 - x))
            (ContinuousLinearMap.id ℝ (E n)) (ball 0 (1 / 4)) (1 / 2) ∧
          InjOn (fun w => (α w 1).1) (ball 0 (1 / 4)) ∧
          closedBall x (δ / 16) ⊆ (fun w => (α w 1).1) '' ball 0 (1 / 4) := by
  let A : ℝ≥0 := ⟨|D1.ccΓB n (jetConstant Λ B)|, abs_nonneg _⟩
  let D : ℝ≥0 := ⟨(n : ℝ) * (1 + |D1.ccDΓB n (jetConstant Λ B)|), by positivity⟩
  let Q : ℝ := 1 + (n : ℝ)^3 * ((D : ℝ) + 2 * A)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let δ : ℝ := (1 / 8) / Q
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδQ : δ * Q = 1 / 8 := div_mul_cancel₀ _ hQ.ne'
  have hsmall : δ * (1 + (n : ℝ)^3 * A) ≤ 1 / 8 := by
    rw [← hδQ]
    dsimp [Q]
    have hAD : (A : ℝ) ≤ (D : ℝ) + 2 * (A : ℝ) := by
      linarith [A.coe_nonneg, D.coe_nonneg]
    gcongr
  have hδle : δ ≤ 1 / 8 := by
    have hq : 1 ≤ Q := le_add_of_nonneg_right (by positivity)
    calc
      δ = δ * 1 := (mul_one δ).symm
      _ ≤ δ * Q := mul_le_mul_of_nonneg_left hq hδ.le
      _ = 1 / 8 := hδQ
  refine ⟨δ, hδ, hδle, fun k hs hm he hb => ?_⟩
  have hA (y : E n) (hy : y ∈ ball (0 : E n) 1) (i j l : Fin n) :
      |christoffel k y i j l| ≤ A :=
    (christoffel_bounds Λ B hΛ k hs hm he hb hy i j l l).1.trans (le_abs_self _)
  have hD (y : E n) (hy : y ∈ ball (0 : E n) 1) (z : E n) (hz : z ∈ ball (0 : E n) 1)
      (i j l : Fin n) : |christoffel k y i j l - christoffel k z i j l| ≤ D * ‖y - z‖ :=
    christoffel_difference_bound Λ B hΛ k hs hm he hb hz hy i j l
  have hLip := scaled_spray_lipschitz k A D δ hδ.le hA hD
  have hC : (⟨δ * (1 + (n : ℝ)^3 * ((D : ℝ) + 2 * A)), by positivity⟩ : ℝ≥0) = 1 / 8 := by
    apply NNReal.eq
    exact hδQ
  rw [hC] at hLip
  exact ⟨hLip, fun q hq => scaled_spray_norm_le k A δ hδ.le hsmall hA hq,
    scaled_spray_shooting k A D δ hδ hsmall hδQ.le hA hD⟩

end LocalCalderon.Thm21.Geom.BG
