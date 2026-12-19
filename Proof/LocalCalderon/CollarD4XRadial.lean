module

public import Proof.LocalCalderon.CollarD4XRay
public import Proof.LocalCalderon.CollarD4XExp
public import Proof.LocalCalderon.CollarD4ShortDist
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CollarD4Euclid
import Mathlib

/-! # The radial derivative of `ℓ` along `g`-rays (part of `short_radial`)

Along `t ↦ exp_y(t u)` the function `f(t) = ab ℓ` is the scaled distance `D(ξ(t))`; its
values are `(1 + o(1)) b t` (`short_dist`), and its second derivative is `O(b / t)` (jets of
`D` and the uniform ray bounds).  A second-order Taylor bound on `[τ - θτ, τ]` then gives
`f'(τ) = (1 + o(1)) b`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4X
open Set Filter Topology
open scoped ContDiff ENNReal
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
variable {n : ℕ}

/-- `10 z(y)` is uniformly small on `Y`. -/
theorem z_small (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, ∀ y ∈ C.Y,
      10 * C.z m s y ≤ ε := by
  obtain ⟨m₁, hm36, hm₁⟩ := BG.scale_m0
  refine ⟨max m₁ (⌈ε⁻¹⌉₊ + 1), fun m hm s hs C y hy => ?_⟩
  have hs0 := hs.1
  rw [C.Y_def] at hy
  obtain ⟨-, -, hψy⟩ := hy
  set w := wS s (C.t y) with hwdef
  have hw : 0 < w := RadiusAux.wS_pos s _ hs0
  have hty : C.t y ≤ 1 / 16 := by
    have := C.t₀_small; have := C.t₀_pos; simp only [Collar.t]; rw [abs_le] at hψy; linarith
  have hwW : w ≤ BG.W0 := BG.wS_le_W0 hs0 hs.2 hty
  have hry : C.r m s y = w ^ m := BG.Collar_r_eq C hs0 y
  have hzdef : C.z m s y = (w ^ m) ^ (1 / 18 : ℝ) := by simp [Collar.z, hry]
  have hz10 : 10 * (m : ℝ) * C.z m s y ≤ w := by
    rw [hzdef]; exact hm₁ m (le_of_max_le_left hm) w hw hwW
  have hw1 : w ≤ 1 := hwW.trans BG.W0_lt_one.le
  have hmε : ε⁻¹ < m := by
    have h1 : (⌈ε⁻¹⌉₊ + 1 : ℕ) ≤ m := le_of_max_le_right hm
    have h2 : ε⁻¹ ≤ ⌈ε⁻¹⌉₊ := Nat.le_ceil _
    have h3 : ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hm0 : (0 : ℝ) < m := (inv_pos.mpr hε).trans hmε
  have hz0 : 0 ≤ C.z m s y := by rw [hzdef]; positivity
  have h2 : 10 * C.z m s y ≤ 1 / m := by rw [le_div_iff₀ hm0]; nlinarith
  have h3 : 1 < ε * m := by
    have := mul_lt_mul_of_pos_left hmε hε
    rwa [mul_inv_cancel₀ hε.ne'] at this
  calc 10 * C.z m s y ≤ 1 / m := h2
    _ ≤ ε := by rw [div_le_iff₀ hm0]; exact h3.le

/-- The algebra of the radial estimate. -/
theorem radial_algebra {b τ θ η' M₀ fτ fa f'τ : ℝ} (hτ : 0 < τ) (hθ : 0 < θ)
    (h1 : |fτ - b * τ| ≤ η' * (b * τ)) (h2 : |fa - b * (τ - θ * τ)| ≤ η' * (b * τ))
    (h3 : |fτ - fa - θ * τ * f'τ| ≤ b * M₀ / τ * (θ * τ) ^ 2) :
    |f'τ - b| ≤ b * (2 * η' / θ + M₀ * θ) := by
  have hθτ : 0 < θ * τ := mul_pos hθ hτ
  have e : θ * τ * (f'τ - b) = (fτ - b * τ) - (fa - b * (τ - θ * τ)) -
      (fτ - fa - θ * τ * f'τ) := by ring
  have h4 : |θ * τ * (f'τ - b)| ≤ η' * (b * τ) + η' * (b * τ) + b * M₀ / τ * (θ * τ) ^ 2 := by
    rw [e]
    calc _ ≤ |(fτ - b * τ) - (fa - b * (τ - θ * τ))| + |fτ - fa - θ * τ * f'τ| :=
          abs_sub _ _
      _ ≤ |fτ - b * τ| + |fa - b * (τ - θ * τ)| + |fτ - fa - θ * τ * f'τ| := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by gcongr
  rw [abs_mul, abs_of_pos hθτ] at h4
  rw [← mul_le_mul_iff_of_pos_left hθτ]
  have : θ * τ * (b * (2 * η' / θ + M₀ * θ)) =
      η' * (b * τ) + η' * (b * τ) + b * M₀ / τ * (θ * τ) ^ 2 := by
    field_simp
    ring
  rw [this]; exact h4

set_option maxHeartbeats 1000000 in
/-- **Radial part of `short_radial`.** -/
theorem radial_deriv (K : ℕ → ℝ) :
    ∀ η > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ y ∈ C.Y, ∀ u : E n, gIn C.g y u u = 1 → ∀ τ : ℝ, 0 < τ → τ ≤ 10 * C.z m s y →
        DifferentiableAt ℝ (fun τ' => C.ell m s (C.ex y (τ' • u), y)) τ ∧
          |deriv (fun τ' => C.ell m s (C.ex y (τ' • u), y)) τ - (C.r m s y)⁻¹| ≤
            η * (C.r m s y)⁻¹ := by
  intro η hη
  obtain ⟨Λ, Bj, ρ, Cj, m₁, hΛ, hρ, hρ4, HP⟩ := near_pack (n := n) K
  set V := rayV n K
  set A := rayA n K
  set M₀ : ℝ := 4 * |Cj 2| * V ^ 2 + |Cj 1| * |A| with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set θ : ℝ := min (1 / 2) (η / (2 * (M₀ + 1))) with hθdef
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos hη (by linarith))
  have hθ2 : θ ≤ 1 / 2 := min_le_left _ _
  have hθM : M₀ * θ ≤ η / 2 := by
    have : θ ≤ η / (2 * (M₀ + 1)) := min_le_right _ _
    calc M₀ * θ ≤ M₀ * (η / (2 * (M₀ + 1))) := mul_le_mul_of_nonneg_left this hM₀0
      _ ≤ (M₀ + 1) * (η / (2 * (M₀ + 1))) := by gcongr; linarith
      _ = η / 2 := by field_simp
  set η' : ℝ := min (1 / 2) (η * θ / 4) with hη'def
  have hη' : 0 < η' := lt_min (by norm_num) (by positivity)
  have hη'2 : η' ≤ 1 / 2 := min_le_left _ _
  have hη'θ : 2 * η' / θ ≤ η / 2 := by
    have : η' ≤ η * θ / 4 := min_le_right _ _
    rw [div_le_iff₀ hθ]; linarith
  obtain ⟨m₂, H₂⟩ := short_dist (n := n) K η' hη'
  obtain ⟨m₃, H₃⟩ := z_small (n := n) (min 1 (1 / (|K 0| + 1))) (lt_min one_pos (by positivity))
  refine ⟨max m₁ (max m₂ m₃), fun m hm s hs C hC y hy u hu τ hτ hτz => ?_⟩
  have hm1 : m₁ ≤ m := le_of_max_le_left hm
  have hm2 : m₂ ≤ m := le_of_max_le_left (le_of_max_le_right hm)
  have hm3 : m₃ ≤ m := le_of_max_le_right (le_of_max_le_right hm)
  have hz := H₃ m hm3 s hs C y hy
  have hK0 : 0 < K 0 := D4Local.K0_pos C hC
  have hR : (K 0)⁻¹ ≤ C.R := hC.2.2.2.2.2.2.2.2.2.2.1
  have hτ1 : τ ≤ 1 := hτz.trans (hz.trans (min_le_left _ _))
  have hτR : τ < 2 * C.R := by
    have h1 : 1 / (|K 0| + 1) ≤ (K 0)⁻¹ := by
      rw [abs_of_pos hK0, one_div]
      exact inv_anti₀ hK0 (by linarith)
    have := hz.trans (min_le_right _ _)
    linarith [C.R_pos]
  set c := ray C y u with hc
  -- the pairs `(c t, y)` lie in `Near`
  have hnear : ∀ t, 0 < t → t ≤ τ → (c t, y) ∈ C.Near m s ∧ C.d (c t) y = t := by
    intro t ht0 htτ
    have htR : t < 2 * C.R := lt_of_le_of_lt htτ hτR
    have hed : C.ed (c t) y = ENNReal.ofReal t := by
      rw [Collar.ed, D4Local.cedist_comm']
      exact ray_cedist C hy hu ht0.le htR
    refine ⟨⟨hy, ray_ne C hy hu ht0 htR, ?_⟩, ?_⟩
    · show C.ed (c t) y ≤ _
      rw [hed]; exact ENNReal.ofReal_le_ofReal (htτ.trans hτz)
    · rw [Collar.d, cdist, ← Collar.ed, hed, ENNReal.toReal_ofReal ht0.le]
  -- the common scaled data
  obtain ⟨hpτ, hdτ⟩ := hnear τ hτ le_rfl
  obtain ⟨-, G, -, -, -, -, hgermτ⟩ := HP m hm1 s hs C hC _ hpτ
  set a := C.r m s y with ha
  set b := bS K C m s y with hbdef
  set k := kS K C m s y with hk
  have ha0 : 0 < a := G.a_pos
  have hb0 : 0 < b := G.b_pos
  -- the function `f`
  let γ : ℝ → P n := fun t => (aff y b (c t), (0 : E n))
  let γ' : ℝ → P n := fun t => (b • deriv c t, (0 : E n))
  let f : ℝ → ℝ := fun t => dB k (γ t)
  let f' : ℝ → ℝ := fun t => fderiv ℝ (dB k) (γ t) (γ' t)
  let f'' : ℝ → ℝ := fun t => fderiv ℝ (fderiv ℝ (dB k)) (γ t) (γ' t) (γ' t) +
    fderiv ℝ (dB k) (γ t) (b • deriv (deriv c) t, 0)
  -- values of `f`
  have hval : ∀ t, 0 < t → t ≤ τ → C.ell m s (c t, y) = (a * b)⁻¹ * f t := by
    intro t ht0 htτ
    obtain ⟨hp, -⟩ := hnear t ht0 htτ
    obtain ⟨-, -, -, -, -, -, hgerm⟩ := HP m hm1 s hs C hC _ hp
    have := hgerm.self_of_nhds
    simp only [aff_self] at this
    exact this
  have hfval : ∀ t, 0 < t → t ≤ τ → |f t - b * t| ≤ η' * (b * t) := by
    intro t ht0 htτ
    obtain ⟨hp, hd⟩ := hnear t ht0 htτ
    have h := H₂ m hm2 s hs C hC _ hp
    simp only [hd, hval t ht0 htτ] at h
    have e1 : f t - b * t = (a * b) * ((a * b)⁻¹ * f t - t / a) := by
      field_simp
    have e2 : η' * (b * t) = (a * b) * (η' * (t / a)) := by field_simp
    rw [e1, e2, abs_mul, abs_of_pos (mul_pos ha0 hb0)]
    exact mul_le_mul_of_nonneg_left h (mul_pos ha0 hb0).le
  -- derivatives of `f`
  have hderivs : ∀ t ∈ Icc (τ - θ * τ) τ, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t ∧
      |f'' t| ≤ b * M₀ / τ := by
    intro t ht
    have ht0 : 0 < t := by nlinarith [ht.1]
    have htτ : t ≤ τ := ht.2
    have ht2 : τ / 2 ≤ t := by nlinarith [ht.1]
    obtain ⟨hp, -⟩ := hnear t ht0 htτ
    obtain ⟨-, -, -, -, B1, -, -⟩ := HP m hm1 s hs C hC _ hp
    obtain ⟨hc1, hc2, hV, hA⟩ := ray_bounds C hC hy hu hτ hτR ⟨ht0.le, htτ⟩
    have hγ : HasDerivAt γ (γ' t) t := by
      have h1 : HasDerivAt (fun t => aff y b (c t)) (b • deriv c t) t :=
        (hc1.sub_const y).const_smul b
      exact h1.prodMk (hasDerivAt_const t (0 : E n))
    have hγ' : HasDerivAt γ' (b • deriv (deriv c) t, (0 : E n)) t :=
      (hc2.const_smul b).prodMk (hasDerivAt_const t (0 : E n))
    have hΦ : ContDiffAt ℝ 2 (dB k) (γ t) := B1.1.of_le (by simp)
    refine ⟨(hΦ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hγ,
      comp_two hΦ hγ hγ', ?_⟩
    -- the bound on `f''`
    have hft : b * τ / 4 ≤ f t := by
      have h := hfval t ht0 htτ
      rw [abs_le] at h
      have h1 : η' * (b * t) ≤ 1 / 2 * (b * t) :=
        mul_le_mul_of_nonneg_right hη'2 (by positivity)
      have h2 : b * (τ / 2) ≤ b * t := mul_le_mul_of_nonneg_left ht2 hb0.le
      linarith [h.1]
    have hfpos : 0 < f t := lt_of_lt_of_le (by positivity) hft
    have hj2 := B1.2.1 2 (by norm_num)
    have hj1 := B1.2.1 1 (by norm_num)
    change ‖iteratedFDeriv ℝ 2 (dB k) (γ t)‖ ≤ Cj 2 * f t ^ (1 - ((2 : ℕ) : ℤ)) at hj2
    change ‖iteratedFDeriv ℝ 1 (dB k) (γ t)‖ ≤ Cj 1 * f t ^ (1 - ((1 : ℕ) : ℤ)) at hj1
    norm_num at hj2 hj1
    have hb := comp_two_bound (dB k) (γ t) (γ' t) (b • deriv (deriv c) t, (0 : E n))
    have hV0 : 0 ≤ V := (norm_nonneg _).trans hV
    have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
    have hn1 : ‖γ' t‖ ≤ b * V := by
      simp only [γ', Prod.norm_mk, norm_zero, norm_smul, Real.norm_of_nonneg hb0.le]
      exact max_le (mul_le_mul_of_nonneg_left hV hb0.le) (mul_nonneg hb0.le hV0)
    have hn2 : ‖((b • deriv (deriv c) t, (0 : E n)) : P n)‖ ≤ b * A := by
      simp only [Prod.norm_mk, norm_zero, norm_smul, Real.norm_of_nonneg hb0.le]
      exact max_le (mul_le_mul_of_nonneg_left hA hb0.le) (mul_nonneg hb0.le hA0)
    have t2 : ‖iteratedFDeriv ℝ 2 (dB k) (γ t)‖ * ‖γ' t‖ ^ 2 ≤
        |Cj 2| * (4 / (b * τ)) * (b * V) ^ 2 := by
      have hinv : (f t)⁻¹ ≤ 4 / (b * τ) := by
        rw [inv_le_comm₀ hfpos (by positivity)]; rw [inv_div]; linarith
      have hc2' : Cj 2 * (f t)⁻¹ ≤ |Cj 2| * (4 / (b * τ)) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.mpr hfpos.le)).trans
          (mul_le_mul_of_nonneg_left hinv (abs_nonneg _))
      exact mul_le_mul (hj2.trans hc2') (pow_le_pow_left₀ (norm_nonneg _) hn1 2)
        (by positivity) (by positivity)
    have t1 : ‖iteratedFDeriv ℝ 1 (dB k) (γ t)‖ * ‖((b • deriv (deriv c) t, (0 : E n)) : P n)‖ ≤
        |Cj 1| * (b * A) :=
      mul_le_mul (by rw [norm_iteratedFDeriv_one]; exact hj1.trans (le_abs_self _)) hn2
        (norm_nonneg _) (abs_nonneg _)
    have : |f'' t| ≤ |Cj 2| * (4 / (b * τ)) * (b * V) ^ 2 + |Cj 1| * (b * A) :=
      hb.trans (add_le_add t2 t1)
    refine this.trans ?_
    have e : |Cj 2| * (4 / (b * τ)) * (b * V) ^ 2 = b * (4 * |Cj 2| * V ^ 2) / τ := by
      field_simp
    rw [e, hM₀, mul_add, add_div]
    gcongr
    rw [le_div_iff₀ hτ]
    have h1 : |Cj 1| * (b * A) ≤ b * (|Cj 1| * |A|) := by
      have := mul_le_mul_of_nonneg_left (le_abs_self A) (mul_nonneg (abs_nonneg (Cj 1)) hb0.le)
      linarith
    have h2 : 0 ≤ b * (|Cj 1| * |A|) := by positivity
    nlinarith
  -- Taylor
  have hθτ : τ - θ * τ ≤ τ := by nlinarith
  have hTay := taylor_left hθτ (fun t ht => (hderivs t ht).1) (fun t ht => (hderivs t ht).2.1)
    (fun t ht => (hderivs t ht).2.2)
  have hfa := hfval (τ - θ * τ) (by nlinarith) hθτ
  have hfa' : |f (τ - θ * τ) - b * (τ - θ * τ)| ≤ η' * (b * τ) :=
    hfa.trans (mul_le_mul_of_nonneg_left (by nlinarith) hη'.le)
  have hTay' : |f τ - f (τ - θ * τ) - θ * τ * f' τ| ≤ b * M₀ / τ * (θ * τ) ^ 2 := by
    have hs : τ - (τ - θ * τ) = θ * τ := by ring
    rw [hs] at hTay; exact hTay
  have hmain := radial_algebra hτ hθ (hfval τ hτ le_rfl) hfa' hTay'
  -- transfer to `ℓ`
  have hφ : ContinuousAt (fun t : ℝ => (c t, y)) τ :=
    ((ray_contDiffAt C hy hu (by rw [abs_of_pos hτ]; exact hτR)).continuousAt).prodMk
      continuousAt_const
  have hev : (fun τ' => C.ell m s (C.ex y (τ' • u), y)) =ᶠ[𝓝 τ] fun t => (a * b)⁻¹ * f t := by
    have h1 := hφ.eventually hgermτ
    filter_upwards [h1] with t ht
    simp only [aff_self] at ht
    exact ht
  have hF : HasDerivAt (fun τ' => C.ell m s (C.ex y (τ' • u), y)) ((a * b)⁻¹ * f' τ) τ :=
    (((hderivs τ ⟨hθτ, le_rfl⟩).1).const_mul _).congr_of_eventuallyEq hev
  refine ⟨hF.differentiableAt, ?_⟩
  rw [hF.deriv]
  have e : (a * b)⁻¹ * f' τ - a⁻¹ = (a * b)⁻¹ * (f' τ - b) := by field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ha0 hb0))]
  calc (a * b)⁻¹ * |f' τ - b| ≤ (a * b)⁻¹ * (b * (2 * η' / θ + M₀ * θ)) :=
        mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr (mul_pos ha0 hb0).le)
    _ ≤ (a * b)⁻¹ * (b * η) := by
        gcongr; linarith
    _ = η * a⁻¹ := by field_simp

end LocalCalderon.Thm21.Geom.D4X
