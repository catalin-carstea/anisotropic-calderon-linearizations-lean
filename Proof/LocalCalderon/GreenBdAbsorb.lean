module

public import Mathlib.Data.Real.Basic
import Mathlib

@[expose] public section
namespace LocalCalderon.Thm21.GB

/-- Interior absorption with two nested radii. Boundedness of the weighted
quantity permits taking the supremum of the one-step estimates. -/
theorem absorb_midpoint {r R M θ : ℝ} (hr : r < R) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    {F : ℝ → ℝ} (hF : BddAbove (F '' Set.Ico r R))
    (hstep : ∀ s ∈ Set.Ico r R, F s ≤ M + θ * F ((s + R) / 2)) :
    ∀ s ∈ Set.Ico r R, F s ≤ M / (1 - θ) := by
  let S := F '' Set.Ico r R
  have hrS : r ∈ Set.Ico r R := ⟨le_rfl, hr⟩
  have hS : S.Nonempty := ⟨F r, Set.mem_image_of_mem F hrS⟩
  have hsup : sSup S ≤ M + θ * sSup S := by
    apply csSup_le hS
    rintro _ ⟨s, hs, rfl⟩
    have hm : (s + R) / 2 ∈ Set.Ico r R :=
      ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩
    exact (hstep s hs).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (le_csSup hF (Set.mem_image_of_mem F hm)) hθ) _)
  intro s hs
  apply (le_csSup hF (Set.mem_image_of_mem F hs)).trans
  apply (le_div_iff₀ (sub_pos.mpr hθ')).mpr
  linarith

/-- Absorption for the two weighted jet norms. The Hessian input is the
localized Calderón–Zygmund estimate, and the gradient input is interpolation
on the same nested balls. -/
theorem absorb_first_second_norms_explicit {r R U A c N : ℝ} (hr : r < R)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hc : 0 ≤ c) (hN : 0 ≤ N)
    {G H : ℝ → ℝ} (hG : ∀ s ∈ Set.Ico r R, 0 ≤ G s)
    (hH : ∀ s ∈ Set.Ico r R, 0 ≤ H s)
    (hGb : BddAbove (G '' Set.Ico r R)) (hHb : BddAbove (H '' Set.Ico r R))
    (hCZ : ∀ s ∈ Set.Ico r R, ∀ t ∈ Set.Ico r R, s < t →
      (t - s) ^ 2 * H s ≤ A * ((t - s) * G t + U))
    (hInterp : ∀ s ∈ Set.Ico r R, ∀ t ∈ Set.Ico r R, s < t → ∀ ε > 0,
      G s ≤ ε * (H t + c / (t - s) * G t + c / (t - s) ^ 2 * U) + N / ε * U) :
    let η : ℝ := (16 * (A + 1))⁻¹
    let κ : ℝ := η / (16 * (c + 1))
    ∀ s ∈ Set.Ico r R, (R - s) * G s + (R - s) ^ 2 * H s ≤
      2 * (4 * η * A + 2 * κ * c + 2 * N / κ) / η * U := by
  intro η κ
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    dsimp [η]
    apply inv_le_one_of_one_le₀
    linarith
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hηA : 4 * η * A ≤ 1 / 4 := by
    dsimp [η]
    field_simp
    nlinarith
  have hκc : 2 * κ * c ≤ 1 / 4 := by
    have h : 2 * κ * c ≤ η / 4 := by
      dsimp [κ]
      field_simp
      nlinarith
    linarith
  have hκη : 2 * κ ≤ η / 2 := by
    dsimp [κ]
    field_simp
    nlinarith
  let F : ℝ → ℝ := fun s => (R - s) * G s + η * ((R - s) ^ 2 * H s)
  obtain ⟨BG, hBG⟩ := hGb
  obtain ⟨BH, hBH⟩ := hHb
  have hFb : BddAbove (F '' Set.Ico r R) := by
    refine ⟨(R - r) * BG + η * ((R - r) ^ 2 * BH), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hgap : 0 ≤ R - s := sub_nonneg.mpr hs.2.le
    have hg : G s ≤ BG := hBG (Set.mem_image_of_mem _ hs)
    have hh : H s ≤ BH := hBH (Set.mem_image_of_mem _ hs)
    have hgs : R - s ≤ R - r := sub_le_sub_left hs.1 _
    exact add_le_add (mul_le_mul hgs hg (hG s hs) (by linarith))
      (mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ hgap hgs 2) hh (hH s hs) (sq_nonneg _)) hη.le)
  let M := 4 * η * A + 2 * κ * c + 2 * N / κ
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hstep : ∀ s ∈ Set.Ico r R, F s ≤ M * U + (1 / 2 : ℝ) * F ((s + R) / 2) := by
    intro s hs
    let t := (s + R) / 2
    let d := R - t
    have hst : s < t := by dsimp [t]; linarith [hs.2]
    have ht : t ∈ Set.Ico r R := ⟨hs.1.trans hst.le, by dsimp [t]; linarith [hs.2]⟩
    have hd : 0 < d := sub_pos.mpr ht.2
    have he : t - s = d := by dsimp [d, t]; ring
    have hs' : R - s = 2 * d := by dsimp [d, t]; ring
    have h1 := mul_le_mul_of_nonneg_left (hCZ s hs t ht hst) (show 0 ≤ 4 * η by positivity)
    have h2 := mul_le_mul_of_nonneg_left
      (hInterp s hs t ht hst (κ * d) (mul_pos hκ hd)) (show 0 ≤ 2 * d by positivity)
    rw [he] at h1 h2
    have h2' : 2 * d * G s ≤
        (2 * κ) * (d ^ 2 * H t) + (2 * κ * c) * (d * G t) +
          (2 * κ * c + 2 * N / κ) * U := by
      refine h2.trans_eq ?_
      field_simp
      <;> ring
    change F s ≤ M * U + (1 / 2 : ℝ) * F t
    dsimp only [F]
    rw [hs']
    change 2 * d * G s + η * ((2 * d) ^ 2 * H s) ≤ M * U + (1 / 2 : ℝ) *
      (d * G t + η * (d ^ 2 * H t))
    have hg0 : 0 ≤ d * G t := mul_nonneg hd.le (hG t ht)
    have hh0 : 0 ≤ d ^ 2 * H t := mul_nonneg (sq_nonneg _) (hH t ht)
    have hA' := mul_le_mul_of_nonneg_right hηA hg0
    have hc' := mul_le_mul_of_nonneg_right hκc hg0
    have hκ' := mul_le_mul_of_nonneg_right hκη hh0
    dsimp only [M]
    linarith only [h1, h2', hA', hc', hκ']
  have hfinal := absorb_midpoint hr (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hFb hstep
  intro s hs
  change _ ≤ 2 * M / η * U
  have hgap : 0 ≤ R - s := sub_nonneg.mpr hs.2.le
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hη).mpr
  have hcomp := mul_le_mul_of_nonneg_right hη1 (mul_nonneg hgap (hG s hs))
  have hbound := hfinal s hs
  dsimp only [F] at hbound
  norm_num at hbound
  linarith only [hcomp, hbound]

end LocalCalderon.Thm21.GB
