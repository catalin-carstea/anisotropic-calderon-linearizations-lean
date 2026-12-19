module

public import Proof.LocalCalderon.H10Space
import Mathlib

/-! # The magnetic bilinear form on jets

`B(h, h') = ∫ Σ Gⁱʲ (hᵢ + i Aᵢ h₀)(h'ⱼ - i Aⱼ h'₀) + q h₀ h'₀` in the selected chart frame,
with its bound, the Gårding inequality and the transpose identity. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter Complex
open scoped ContDiff Manifold Topology ENNReal ComplexConjugate

section L2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

theorem L2_norm_sq (f : Lp F 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← @inner_self_eq_norm_sq ℂ, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact @inner_self_eq_norm_sq ℂ _ _ _ _ (f x)

theorem integrable_norm_sq (f : Lp F 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)

theorem integrable_norm_mul (f g : Lp F 2 μ) : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := by
  refine Integrable.mono' (((integrable_norm_sq f).add (integrable_norm_sq g)))
    ((Lp.aestronglyMeasurable f).norm.mul (Lp.aestronglyMeasurable g).norm)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

theorem integral_norm_mul_le (f g : Lp F 2 μ) : ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := (f : α → F)) (g := (g : α → F))
    Real.HolderConjugate.two_two (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)
  have e : ∀ k : Lp F 2 μ, (∫ a, ‖k a‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖k‖ := by
    intro k
    have h1 : (fun a => ‖k a‖ ^ (2 : ℝ)) = fun a => ‖k a‖ ^ 2 := by
      funext a; exact Real.rpow_two _
    rw [h1, ← L2_norm_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [e f, e g] at h
  exact h

end L2

/-! ### Pointwise Gårding inequality (pure algebra) -/

theorem garding_alg {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (A : Fin N → ℂ) (q : ℂ)
    {Λ Q L : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ) (hG : ∀ i j, |G i j| ≤ Λ) (hA : ∀ i, ‖A i‖ ≤ Λ)
    (hq : ‖q‖ ≤ Q)
    (hpos : ∀ a : Fin N → ℂ, L * ∑ i, ‖a i‖ ^ 2 ≤
      (∑ i, ∑ j, ((G i j : ℝ) : ℂ) * a i * conj (a j)).re)
    (c0 : ℂ) (c : Fin N → ℂ) :
    L / 4 * ∑ i, ‖c i‖ ^ 2 ≤
      ((∑ i, ∑ j, ((G i j : ℝ) : ℂ) * (c i + I * A i * c0) * (conj (c j) - I * A j * conj c0))
        + q * c0 * conj c0).re +
      (N * (2 * Λ ^ 4 * N ^ 2 / L) + L / 2 * N * Λ ^ 2 + Q) * ‖c0‖ ^ 2 := by
  set a : Fin N → ℂ := fun i => c i + I * A i * c0 with ha
  set t : Fin N → ℂ := fun j => ((2 * (A j).im : ℝ) : ℂ) * conj c0 with ht
  have h1 : ∀ j, conj (c j) - I * A j * conj c0 = conj (a j) + t j := by
    intro j
    apply Complex.ext <;> simp [ha, ht] <;> ring
  have hsplit : (∑ i, ∑ j, ((G i j : ℝ) : ℂ) * (c i + I * A i * c0) *
      (conj (c j) - I * A j * conj c0)) =
      (∑ i, ∑ j, ((G i j : ℝ) : ℂ) * a i * conj (a j)) +
        ∑ i, ∑ j, ((G i j : ℝ) : ℂ) * a i * t j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h1 j]; ring
  -- the cross term
  have hcross : ‖∑ i, ∑ j, ((G i j : ℝ) : ℂ) * a i * t j‖ ≤
      ∑ i, (2 * N * Λ ^ 2) * (‖a i‖ * ‖c0‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j, ‖((G i j : ℝ) : ℂ) * a i * t j‖ ≤ 2 * Λ ^ 2 * (‖a i‖ * ‖c0‖) := by
      intro j
      have him : ‖((2 * (A j).im : ℝ) : ℂ)‖ ≤ 2 * Λ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hA j)) two_pos.le
      have hGn : ‖((G i j : ℝ) : ℂ)‖ ≤ Λ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hG i j
      rw [norm_mul, norm_mul, ht]
      simp only [norm_mul, Complex.norm_conj]
      calc ‖((G i j : ℝ) : ℂ)‖ * ‖a i‖ * (‖((2 * (A j).im : ℝ) : ℂ)‖ * ‖c0‖) ≤
            Λ * ‖a i‖ * (2 * Λ * ‖c0‖) := by gcongr
        _ = _ := by ring
    calc _ ≤ ∑ _j : Fin N, 2 * Λ ^ 2 * (‖a i‖ * ‖c0‖) := Finset.sum_le_sum fun j _ => this j
      _ = _ := by simp; ring
  have hamgm : ∀ i, (2 * N * Λ ^ 2) * (‖a i‖ * ‖c0‖) ≤
      L / 2 * ‖a i‖ ^ 2 + 2 * Λ ^ 4 * N ^ 2 / L * ‖c0‖ ^ 2 := by
    intro i
    have h0 : 0 ≤ (L / 2) * (‖a i‖ - 2 * N * Λ ^ 2 / L * ‖c0‖) ^ 2 := by positivity
    have : (L / 2) * (‖a i‖ - 2 * N * Λ ^ 2 / L * ‖c0‖) ^ 2 =
        L / 2 * ‖a i‖ ^ 2 + 2 * Λ ^ 4 * N ^ 2 / L * ‖c0‖ ^ 2 -
          (2 * N * Λ ^ 2) * (‖a i‖ * ‖c0‖) := by
      field_simp; ring
    linarith
  have hcross' : -(L / 2 * ∑ i, ‖a i‖ ^ 2 + N * (2 * Λ ^ 4 * N ^ 2 / L) * ‖c0‖ ^ 2) ≤
      (∑ i, ∑ j, ((G i j : ℝ) : ℂ) * a i * t j).re := by
    have h2 := (Complex.abs_re_le_norm (∑ i, ∑ j, ((G i j : ℝ) : ℂ) * a i * t j)).trans
      (hcross.trans (Finset.sum_le_sum fun i _ => hamgm i))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have := neg_abs_le (∑ i, ∑ j, ((G i j : ℝ) : ℂ) * a i * t j).re
    linarith
  -- comparison of `c` and `a`
  have hca : ∑ i, ‖c i‖ ^ 2 ≤ 2 * ∑ i, ‖a i‖ ^ 2 + 2 * N * Λ ^ 2 * ‖c0‖ ^ 2 := by
    have : ∀ i, ‖c i‖ ^ 2 ≤ 2 * ‖a i‖ ^ 2 + 2 * Λ ^ 2 * ‖c0‖ ^ 2 := by
      intro i
      have hci : c i = a i - I * A i * c0 := by simp [ha]
      have hn : ‖I * A i * c0‖ ≤ Λ * ‖c0‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        exact mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _)
      have h3 : ‖c i‖ ≤ ‖a i‖ + Λ * ‖c0‖ := by
        rw [hci]; exact (norm_sub_le _ _).trans (add_le_add_right hn _)
      have h4 : 0 ≤ ‖c i‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖a i‖ - Λ * ‖c0‖), norm_nonneg (a i), norm_nonneg c0]
    calc _ ≤ ∑ i, (2 * ‖a i‖ ^ 2 + 2 * Λ ^ 2 * ‖c0‖ ^ 2) := Finset.sum_le_sum fun i _ => this i
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp; ring
  have hqre : -(Q * ‖c0‖ ^ 2) ≤ (q * c0 * conj c0).re := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_mul_ofReal]
    have : -‖q‖ ≤ q.re := by
      have := Complex.abs_re_le_norm q
      linarith [neg_abs_le q.re]
    nlinarith [sq_nonneg ‖c0‖]
  rw [hsplit, Complex.add_re, Complex.add_re]
  have hp := hpos a
  nlinarith [hcross', hca, hqre, hp]

section Form

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

namespace FinAtlas

variable (𝒜 : FinAtlas (m + 1) M) (g : Metric (m + 1) M)

/-- The inverse chart metric in the selected chart. -/
def Gm (x : M) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (coeff g (𝒜.sel x) (extChartAt J (𝒜.sel x) x))⁻¹

/-- The components of the magnetic potential in the selected chart frame. -/
def Ac (A : Form (m + 1) M) (x : M) (i : Fin (m + 1)) : ℂ := A x (fr (𝒜.sel x) x i)

/-- The pointwise magnetic form on jets. -/
def Epw (A : Form (m + 1) M) (q : M → ℂ) (x : M) (c c' : Jet (m + 1)) : ℂ :=
  (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ((𝒜.Gm g x i j : ℝ) : ℂ) *
    (c (some i) + I * 𝒜.Ac A x i * c none) * (c' (some j) - I * 𝒜.Ac A x j * c' none)) +
    q x * c none * c' none

theorem form_fr_eq (p : M) {x : M} (hx : x ∈ (extChartAt J p).source) (A : Form (m + 1) M)
    (i : Fin (m + 1)) :
    A x (fr p x i) = A ((extChartAt J p).symm (extChartAt J p x)) (frame p (extChartAt J p x) i) := by
  unfold fr
  rw [(extChartAt J p).left_inv hx]

theorem coeff_sel_eq (x : M) :
    coeff g (𝒜.sel x) (extChartAt J (𝒜.sel x) x) =
      coeff g (𝒜.pt (𝒜.idx x)) (extChartAt J (𝒜.pt (𝒜.idx x)) x) := rfl

/-- Uniform bounds for the chart metric, its inverse and the potential in the selected charts. -/
theorem exists_bounds {A : Form (m + 1) M} (hA : SmoothForm A) :
    ∃ Λ ≥ 1, ∀ x i j, |coeff g (𝒜.sel x) (extChartAt J (𝒜.sel x) x) i j| ≤ Λ ∧
      |𝒜.Gm g x i j| ≤ Λ ∧ ‖𝒜.Ac A x i‖ ≤ Λ := by
  have hb : ∀ a, ∃ Λ ≥ 1, ∀ y ∈ 𝒜.K a, ∀ i j,
      |coeff g (𝒜.pt a) y i j| ≤ Λ ∧ |(coeff g (𝒜.pt a) y)⁻¹ i j| ≤ Λ ∧
        ‖A ((extChartAt J (𝒜.pt a)).symm y) (frame (𝒜.pt a) y i)‖ ≤ Λ := by
    intro a
    obtain ⟨Λ₁, hΛ₁, mm, hmm, h1⟩ := exists_chart_bounds g (𝒜.pt a) (𝒜.isCompact_K a) (𝒜.K_sub a)
    have hA' : ∀ i, ∃ C, ∀ y ∈ 𝒜.K a,
        ‖A ((extChartAt J (𝒜.pt a)).symm y) (frame (𝒜.pt a) y i)‖ ≤ C := fun i =>
      (𝒜.isCompact_K a).exists_bound_of_continuousOn
        ((hA (𝒜.pt a) i).continuousOn.mono (𝒜.K_sub a))
    choose C hC using hA'
    have hC0 : 0 ≤ ∑ i, |C i| := by positivity
    refine ⟨Λ₁ + ∑ i, |C i|, by linarith, fun y hy i j => ⟨?_, ?_, ?_⟩⟩
    · have : 0 ≤ ∑ i, |C i| := by positivity
      linarith [((h1 y hy).1 i j).1]
    · have : 0 ≤ ∑ i, |C i| := by positivity
      linarith [((h1 y hy).1 i j).2]
    · have h2 : |C i| ≤ ∑ i, |C i| :=
        Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [hC i y hy, le_abs_self (C i), hΛ₁]
  choose Λ hΛ1 hΛ using hb
  have hΛ0 : 0 ≤ ∑ a, Λ a := Finset.sum_nonneg fun a _ => by linarith [hΛ1 a]
  refine ⟨1 + ∑ a, Λ a, by linarith, fun x i j => ?_⟩
  have hle : Λ (𝒜.idx x) ≤ 1 + ∑ a, Λ a := by
    have := Finset.single_le_sum (f := Λ) (fun a _ => by linarith [hΛ1 a])
      (Finset.mem_univ (𝒜.idx x))
    linarith
  obtain ⟨h1, h2, h3⟩ := hΛ (𝒜.idx x) _ (𝒜.sel_K x) i j
  refine ⟨h1.trans hle, h2.trans hle, ?_⟩
  unfold Ac
  rw [form_fr_eq (𝒜.sel x) (𝒜.sel_source x)]
  exact h3.trans hle

theorem norm_Epw_le {A : Form (m + 1) M} {q : M → ℂ} {x : M} {Λ Q : ℝ}
    (hΛ : ∀ i j, |𝒜.Gm g x i j| ≤ Λ ∧ ‖𝒜.Ac A x i‖ ≤ Λ) (hq : ‖q x‖ ≤ Q)
    (c c' : Jet (m + 1)) :
    ‖𝒜.Epw g A q x c c'‖ ≤ ((m + 1) ^ 2 * (Λ * (1 + Λ) ^ 2) + Q) * (‖c‖ * ‖c'‖) := by
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ 0 0).1
  have ha : ∀ i, ‖c (some i) + I * 𝒜.Ac A x i * c none‖ ≤ (1 + Λ) * ‖c‖ := fun i => by
    calc _ ≤ ‖c (some i)‖ + ‖I * 𝒜.Ac A x i * c none‖ := norm_add_le _ _
      _ = ‖c (some i)‖ + ‖𝒜.Ac A x i‖ * ‖c none‖ := by simp [norm_mul]
      _ ≤ ‖c‖ + Λ * ‖c‖ := add_le_add (PiLp.norm_apply_le c _)
          (mul_le_mul (hΛ i i).2 (PiLp.norm_apply_le c _) (norm_nonneg _) hΛ0)
      _ = (1 + Λ) * ‖c‖ := by ring
  have hb : ∀ j, ‖c' (some j) - I * 𝒜.Ac A x j * c' none‖ ≤ (1 + Λ) * ‖c'‖ := fun j => by
    calc _ ≤ ‖c' (some j)‖ + ‖I * 𝒜.Ac A x j * c' none‖ := norm_sub_le _ _
      _ = ‖c' (some j)‖ + ‖𝒜.Ac A x j‖ * ‖c' none‖ := by simp [norm_mul]
      _ ≤ ‖c'‖ + Λ * ‖c'‖ := add_le_add (PiLp.norm_apply_le c' _)
          (mul_le_mul (hΛ j j).2 (PiLp.norm_apply_le c' _) (norm_nonneg _) hΛ0)
      _ = (1 + Λ) * ‖c'‖ := by ring
  have ht : ∀ i j, ‖((𝒜.Gm g x i j : ℝ) : ℂ) * (c (some i) + I * 𝒜.Ac A x i * c none) *
      (c' (some j) - I * 𝒜.Ac A x j * c' none)‖ ≤ Λ * (1 + Λ) ^ 2 * (‖c‖ * ‖c'‖) := by
    intro i j
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ Λ * ((1 + Λ) * ‖c‖) * ((1 + Λ) * ‖c'‖) :=
          mul_le_mul (mul_le_mul (hΛ i j).1 (ha i) (norm_nonneg _) hΛ0) (hb j) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hq' : ‖q x * c none * c' none‖ ≤ Q * (‖c‖ * ‖c'‖) := by
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul hq (mul_le_mul (PiLp.norm_apply_le c _) (PiLp.norm_apply_le c' _)
      (norm_nonneg _) (norm_nonneg _)) (by positivity) ((norm_nonneg _).trans hq)
  unfold Epw
  calc _ ≤ ‖∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ((𝒜.Gm g x i j : ℝ) : ℂ) *
        (c (some i) + I * 𝒜.Ac A x i * c none) * (c' (some j) - I * 𝒜.Ac A x j * c' none)‖ +
        ‖q x * c none * c' none‖ := norm_add_le _ _
    _ ≤ (∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), Λ * (1 + Λ) ^ 2 * (‖c‖ * ‖c'‖)) +
        Q * (‖c‖ * ‖c'‖) := by
        refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) hq'
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ht i j)
    _ = _ := by simp; ring

theorem Epw_add_left (A : Form (m + 1) M) (q : M → ℂ) (x : M) (c₁ c₂ c' : Jet (m + 1)) :
    𝒜.Epw g A q x (c₁ + c₂) c' = 𝒜.Epw g A q x c₁ c' + 𝒜.Epw g A q x c₂ c' := by
  unfold Epw
  simp only [PiLp.add_apply]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · ring

theorem Epw_smul_left (A : Form (m + 1) M) (q : M → ℂ) (x : M) (a : ℂ) (c c' : Jet (m + 1)) :
    𝒜.Epw g A q x (a • c) c' = a * 𝒜.Epw g A q x c c' := by
  unfold Epw
  simp only [PiLp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · ring

theorem Epw_add_right (A : Form (m + 1) M) (q : M → ℂ) (x : M) (c c₁ c₂ : Jet (m + 1)) :
    𝒜.Epw g A q x c (c₁ + c₂) = 𝒜.Epw g A q x c c₁ + 𝒜.Epw g A q x c c₂ := by
  unfold Epw
  simp only [PiLp.add_apply]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · ring

theorem Epw_smul_right (A : Form (m + 1) M) (q : M → ℂ) (x : M) (a : ℂ) (c c' : Jet (m + 1)) :
    𝒜.Epw g A q x c (a • c') = a * 𝒜.Epw g A q x c c' := by
  unfold Epw
  simp only [PiLp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · ring

theorem aestronglyMeasurable_Gm {μ : Measure M} (i j : Fin (m + 1)) :
    AEStronglyMeasurable (fun x => 𝒜.Gm g x i j) μ := by
  refine 𝒜.aestronglyMeasurable_sel
    (fun a x => (coeff g (𝒜.pt a) (extChartAt J (𝒜.pt a) x))⁻¹ i j) fun a => ?_
  refine ContinuousOn.aestronglyMeasurable ?_ (𝒜.measurableSet_S a)
  exact ((coeff_inv_continuousOn g (𝒜.pt a) i j).comp (continuousOn_extChartAt _)
    (fun x hx => (extChartAt J (𝒜.pt a)).map_source hx)).mono fun _ hx => 𝒜.S_sub_source hx

theorem aestronglyMeasurable_Ac {μ : Measure M} {A : Form (m + 1) M} (hA : SmoothForm A)
    (i : Fin (m + 1)) : AEStronglyMeasurable (fun x => 𝒜.Ac A x i) μ := by
  refine 𝒜.aestronglyMeasurable_sel (fun a x => A x (fr (𝒜.pt a) x i)) fun a => ?_
  refine ContinuousOn.aestronglyMeasurable ?_ (𝒜.measurableSet_S a)
  refine (((hA (𝒜.pt a) i).continuousOn.comp (continuousOn_extChartAt _)
    (fun x hx => (extChartAt J (𝒜.pt a)).map_source hx)).congr fun x hx => ?_).mono
    fun _ hx => 𝒜.S_sub_source hx
  exact form_fr_eq (𝒜.pt a) hx A i

theorem aestronglyMeasurable_Epw {μ : Measure M} {A : Form (m + 1) M} (hA : SmoothForm A)
    {q : M → ℂ} (hq : AEStronglyMeasurable q μ) {f f' : M → Jet (m + 1)}
    (hf : AEStronglyMeasurable f μ) (hf' : AEStronglyMeasurable f' μ) :
    AEStronglyMeasurable (fun x => 𝒜.Epw g A q x (f x) (f' x)) μ := by
  have hc : ∀ o, AEStronglyMeasurable (fun x => f x o) μ := fun o =>
    (PiLp.continuous_apply 2 _ o).comp_aestronglyMeasurable hf
  have hc' : ∀ o, AEStronglyMeasurable (fun x => f' x o) μ := fun o =>
    (PiLp.continuous_apply 2 _ o).comp_aestronglyMeasurable hf'
  have hG : ∀ i j, AEStronglyMeasurable (fun x => ((𝒜.Gm g x i j : ℝ) : ℂ)) μ := fun i j =>
    Complex.continuous_ofReal.comp_aestronglyMeasurable (𝒜.aestronglyMeasurable_Gm g i j)
  have hAc := fun i => 𝒜.aestronglyMeasurable_Ac (μ := μ) hA i
  unfold Epw
  refine AEStronglyMeasurable.add ?_ ((hq.mul (hc none)).mul (hc' none))
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
  refine ((hG i j).mul ((hc (some i)).add ?_)).mul ((hc' (some j)).sub ?_)
  · exact (aestronglyMeasurable_const.mul (hAc i)).mul (hc none)
  · exact (aestronglyMeasurable_const.mul (hAc j)).mul (hc' none)

theorem Gm_symm (x : M) (i j : Fin (m + 1)) : 𝒜.Gm g x j i = 𝒜.Gm g x i j := by
  have hs : Matrix.transpose (coeff g (𝒜.sel x) (extChartAt J (𝒜.sel x) x)) =
      coeff g (𝒜.sel x) (extChartAt J (𝒜.sel x) x) := by
    ext a b; exact g.symm _ _ _
  have := congrFun (congrFun (show Matrix.transpose (𝒜.Gm g x) = 𝒜.Gm g x by
    unfold Gm; rw [Matrix.transpose_nonsing_inv, hs]) i) j
  simpa using this

/-- The transpose of the magnetic form is the form with the opposite potential. -/
theorem Epw_neg_swap (A : Form (m + 1) M) (q : M → ℂ) (x : M) (c c' : Jet (m + 1)) :
    𝒜.Epw g (-A) q x c' c = 𝒜.Epw g A q x c c' := by
  unfold Epw Ac
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Gm_symm]
    have e : ∀ w, (-A) x w = -(A x w) := fun w => rfl
    rw [e, e]
    ring
  · ring

/-- Contraction with the inverse Gram matrix in the selected chart frame. -/
theorem contraction_sel (x : M) (α β : TangentSpace J x →L[ℝ] ℂ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((gram g x)⁻¹ i j : ℝ) : ℂ) *
        α (basisAt x i) * β (basisAt x j)) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ((𝒜.Gm g x i j : ℝ) : ℂ) *
        α (fr (𝒜.sel x) x i) * β (fr (𝒜.sel x) x j) := by
  have hx := 𝒜.sel_source x
  have hy := (extChartAt J (𝒜.sel x)).map_source hx
  have h := gram_contraction_eq_coeff g (𝒜.sel x) hy α β
  rw [(extChartAt J (𝒜.sel x)).left_inv hx] at h
  exact h

/-- The Green pairing is the integral of the pointwise magnetic form of the jets. -/
theorem greenPair_eq (μ : Measure M) (A : Form (m + 1) M) (q u : M → ℂ) (Du : Form (m + 1) M)
    (v : M → ℂ) :
    greenPair g μ A q u Du v = ∫ x, 𝒜.Epw g A q x (𝒜.jet u Du x) (𝒜.jet v (dform v) x) ∂μ := by
  unfold greenPair
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h := 𝒜.contraction_sel g x (Du x + (I * u x) • A x) (dform v x - (I * v x) • A x)
  simp only [_root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul] at h
  have hL : ∀ i j : Fin (m + 1), (((gram g x)⁻¹ i j : ℝ) : ℂ) *
      (Du x (basisAt x i) + Complex.I * A x (basisAt x i) * u x) *
      ((show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v x (basisAt x j)) -
        Complex.I * A x (basisAt x j) * v x) =
      (((gram g x)⁻¹ i j : ℝ) : ℂ) * (Du x (basisAt x i) + I * u x * A x (basisAt x i)) *
        (dform v x (basisAt x j) - I * v x * A x (basisAt x j)) := by
    intro i j
    have hd : dform v x (basisAt x j) =
        (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v x (basisAt x j)) := rfl
    linear_combination (-((((gram g x)⁻¹ i j : ℝ) : ℂ) *
      (Du x (basisAt x i) + I * u x * A x (basisAt x i)))) * hd
  simp only [hL]
  rw [h]
  unfold Epw Ac jet
  simp only [jetAt_none, jetAt_some]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem garding_pw {Λ Q : ℝ} {A : Form (m + 1) M} {q : M → ℂ} {x : M} (hΛ1 : 1 ≤ Λ)
    (hΛ : ∀ i j, |coeff g (𝒜.sel x) (extChartAt J (𝒜.sel x) x) i j| ≤ Λ ∧
      |𝒜.Gm g x i j| ≤ Λ ∧ ‖𝒜.Ac A x i‖ ≤ Λ) (hq : ‖q x‖ ≤ Q) (c : Jet (m + 1)) :
    1 / ((m + 1) * Λ) / 4 * ‖c‖ ^ 2 ≤ (𝒜.Epw g A q x c (cj c)).re +
      ((m + 1) * (2 * Λ ^ 4 * (m + 1) ^ 2 / (1 / ((m + 1) * Λ))) +
        1 / ((m + 1) * Λ) / 2 * (m + 1) * Λ ^ 2 + Q + 1 / ((m + 1) * Λ) / 4) * ‖c none‖ ^ 2 := by
  have hL : 0 < 1 / (((m : ℝ) + 1) * Λ) := by positivity
  have hx := 𝒜.sel_source x
  have hpos : ∀ a : Fin (m + 1) → ℂ, 1 / ((m + 1) * Λ) * ∑ i, ‖a i‖ ^ 2 ≤
      (∑ i, ∑ j, ((𝒜.Gm g x i j : ℝ) : ℂ) * a i * conj (a j)).re := by
    intro a
    have h1 := sum_sq_le_fns g (𝒜.sel x) hx (Λ := Λ)
      (fun i => (le_abs_self _).trans (hΛ i i).1) (recon (𝒜.sel x) x a)
    rw [fns_eq_coeff g (𝒜.sel x) hx] at h1
    simp only [recon_fr _ hx] at h1
    have h2 : (∑ i, ∑ j, ((𝒜.Gm g x i j : ℝ) : ℂ) * a i * conj (a j)).re =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (coeff g (𝒜.sel x) (extChartAt J (𝒜.sel x) x))⁻¹ i j * (a i * conj (a j)).re := by
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, Complex.re_ofReal_mul]; rfl
    rw [h2]
    push_cast at h1
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have h := garding_alg (𝒜.Gm g x) (fun i => 𝒜.Ac A x i) (q x) hL (by linarith)
    (fun i j => (hΛ i j).2.1) (fun i => (hΛ i i).2.2) hq hpos (c none) (fun i => c (some i))
  have hn := norm_sq_jet c
  have hE : 𝒜.Epw g A q x c (cj c) =
      (∑ i, ∑ j, ((𝒜.Gm g x i j : ℝ) : ℂ) * (c (some i) + I * 𝒜.Ac A x i * c none) *
        (conj (c (some j)) - I * 𝒜.Ac A x j * conj (c none))) + q x * c none * conj (c none) := by
    unfold Epw; simp only [cj_apply]
  rw [hE]
  push_cast at h ⊢
  rw [hn]
  nlinarith [h, sq_nonneg ‖c none‖]

/-! ### The bilinear form on `L²` jet fields -/

/-- Hypotheses on the coefficients: smooth potential, essentially bounded `q`, and uniform
bounds in the selected charts. -/
structure Coeffs (μ : Measure M) (A : Form (m + 1) M) (q : M → ℂ) (Λ Q : ℝ) : Prop where
  hA : SmoothForm A
  hq : AEStronglyMeasurable q μ
  hQ : ∀ᵐ x ∂μ, ‖q x‖ ≤ Q
  hQ0 : 0 ≤ Q
  hΛ1 : 1 ≤ Λ
  hΛ : ∀ x i j, |coeff g (𝒜.sel x) (extChartAt J (𝒜.sel x) x) i j| ≤ Λ ∧
      |𝒜.Gm g x i j| ≤ Λ ∧ ‖𝒜.Ac A x i‖ ≤ Λ

variable {𝒜 g} in
theorem Coeffs.neg {μ : Measure M} {A : Form (m + 1) M} {q : M → ℂ} {Λ Q : ℝ}
    (h : 𝒜.Coeffs g μ A q Λ Q) : 𝒜.Coeffs g μ (-A) q Λ Q where
  hA := fun p i => (h.hA p i).neg
  hq := h.hq
  hQ := h.hQ
  hQ0 := h.hQ0
  hΛ1 := h.hΛ1
  hΛ := fun x i j => ⟨(h.hΛ x i j).1, (h.hΛ x i j).2.1, by
    have := (h.hΛ x i j).2.2
    unfold Ac at this ⊢
    simpa using this⟩

/-- The constant in the bound of the magnetic form. -/
def CB (Λ Q : ℝ) : ℝ := (m + 1) ^ 2 * (Λ * (1 + Λ) ^ 2) + Q

variable {μ : Measure M} [IsFiniteMeasure μ] {A : Form (m + 1) M} {q : M → ℂ} {Λ Q : ℝ}

/-- The magnetic form on `L²` jet fields. -/
def Bfun (A : Form (m + 1) M) (q : M → ℂ) (f f' : Lp (Jet (m + 1)) 2 μ) : ℂ :=
  ∫ x, 𝒜.Epw g A q x (f x) (f' x) ∂μ

variable {𝒜 g}

theorem Coeffs.CB_nonneg (h : 𝒜.Coeffs g μ A q Λ Q) : 0 ≤ CB (m := m) Λ Q := by
  unfold CB; have := h.hΛ1; have := h.hQ0; positivity

theorem Coeffs.norm_Epw_le (h : 𝒜.Coeffs g μ A q Λ Q) (f f' : M → Jet (m + 1)) :
    ∀ᵐ x ∂μ, ‖𝒜.Epw g A q x (f x) (f' x)‖ ≤ CB (m := m) Λ Q * (‖f x‖ * ‖f' x‖) := by
  filter_upwards [h.hQ] with x hx
  exact FinAtlas.norm_Epw_le 𝒜 g (fun i j => ⟨(h.hΛ x i j).2.1, (h.hΛ x i i).2.2⟩) hx _ _

theorem Coeffs.integrable_Epw (h : 𝒜.Coeffs g μ A q Λ Q) (f f' : Lp (Jet (m + 1)) 2 μ) :
    Integrable (fun x => 𝒜.Epw g A q x (f x) (f' x)) μ :=
  Integrable.mono' ((integrable_norm_mul f f').const_mul (CB (m := m) Λ Q))
    (aestronglyMeasurable_Epw 𝒜 g h.hA h.hq (Lp.aestronglyMeasurable f)
      (Lp.aestronglyMeasurable f'))
    (h.norm_Epw_le _ _)

theorem Coeffs.norm_Bfun_le (h : 𝒜.Coeffs g μ A q Λ Q) (f f' : Lp (Jet (m + 1)) 2 μ) :
    ‖𝒜.Bfun g A q f f'‖ ≤ CB (m := m) Λ Q * ‖f‖ * ‖f'‖ := by
  calc ‖𝒜.Bfun g A q f f'‖ ≤ ∫ x, CB (m := m) Λ Q * (‖f x‖ * ‖f' x‖) ∂μ :=
        norm_integral_le_of_norm_le ((integrable_norm_mul f f').const_mul _)
          (h.norm_Epw_le _ _)
    _ = CB (m := m) Λ Q * ∫ x, ‖f x‖ * ‖f' x‖ ∂μ := integral_const_mul _ _
    _ ≤ CB (m := m) Λ Q * (‖f‖ * ‖f'‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_mul_le f f') h.CB_nonneg
    _ = _ := by ring

theorem Coeffs.Bfun_add_left (h : 𝒜.Coeffs g μ A q Λ Q) (f₁ f₂ f' : Lp (Jet (m + 1)) 2 μ) :
    𝒜.Bfun g A q (f₁ + f₂) f' = 𝒜.Bfun g A q f₁ f' + 𝒜.Bfun g A q f₂ f' := by
  unfold Bfun
  rw [← integral_add (h.integrable_Epw f₁ f') (h.integrable_Epw f₂ f')]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
  rw [hx, Pi.add_apply, Epw_add_left 𝒜 g]

theorem Coeffs.Bfun_smul_left (h : 𝒜.Coeffs g μ A q Λ Q) (a : ℂ) (f f' : Lp (Jet (m + 1)) 2 μ) :
    𝒜.Bfun g A q (a • f) f' = a • 𝒜.Bfun g A q f f' := by
  unfold Bfun
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul a f] with x hx
  rw [hx, Pi.smul_apply, Epw_smul_left 𝒜 g]

theorem Coeffs.Bfun_add_right (h : 𝒜.Coeffs g μ A q Λ Q) (f f₁ f₂ : Lp (Jet (m + 1)) 2 μ) :
    𝒜.Bfun g A q f (f₁ + f₂) = 𝒜.Bfun g A q f f₁ + 𝒜.Bfun g A q f f₂ := by
  unfold Bfun
  rw [← integral_add (h.integrable_Epw f f₁) (h.integrable_Epw f f₂)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
  rw [hx, Pi.add_apply, Epw_add_right 𝒜 g]

theorem Coeffs.Bfun_smul_right (h : 𝒜.Coeffs g μ A q Λ Q) (a : ℂ) (f f' : Lp (Jet (m + 1)) 2 μ) :
    𝒜.Bfun g A q f (a • f') = a • 𝒜.Bfun g A q f f' := by
  unfold Bfun
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul a f'] with x hx
  rw [hx, Pi.smul_apply, Epw_smul_right 𝒜 g]

/-- The magnetic form as a continuous bilinear form on `L²` jet fields. -/
def Coeffs.Bt (h : 𝒜.Coeffs g μ A q Λ Q) :
    Lp (Jet (m + 1)) 2 μ →L[ℂ] Lp (Jet (m + 1)) 2 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ (𝒜.Bfun g A q) h.Bfun_add_left h.Bfun_smul_left
    h.Bfun_add_right h.Bfun_smul_right) (CB (m := m) Λ Q) h.norm_Bfun_le

theorem Coeffs.Bt_apply (h : 𝒜.Coeffs g μ A q Λ Q) (f f' : Lp (Jet (m + 1)) 2 μ) :
    h.Bt f f' = ∫ x, 𝒜.Epw g A q x (f x) (f' x) ∂μ := rfl

/-- The value component of jet fields. -/
def valLp (μ : Measure M) : Lp (Jet (m + 1)) 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (EuclideanSpace.proj (𝕜 := ℂ) (none : Option (Fin (m + 1)))).compLpL 2 μ

omit [IsFiniteMeasure μ] in
theorem coeFn_valLp (z : Lp (Jet (m + 1)) 2 μ) :
    (valLp μ z : M → ℂ) =ᵐ[μ] fun x => z x none := by
  unfold valLp
  exact ContinuousLinearMap.coeFn_compLpL _ z

/-- Gårding constants. -/
def cG (Λ : ℝ) : ℝ := 1 / ((m + 1) * Λ) / 4

def CG (Λ Q : ℝ) : ℝ := (m + 1) * (2 * Λ ^ 4 * (m + 1) ^ 2 / (1 / ((m + 1) * Λ))) +
  1 / ((m + 1) * Λ) / 2 * (m + 1) * Λ ^ 2 + Q + 1 / ((m + 1) * Λ) / 4

theorem Coeffs.cG_pos (h : 𝒜.Coeffs g μ A q Λ Q) : 0 < cG (m := m) Λ := by
  unfold cG; have := h.hΛ1; positivity

theorem Coeffs.CG_nonneg (h : 𝒜.Coeffs g μ A q Λ Q) : 0 ≤ CG (m := m) Λ Q := by
  unfold CG; have := h.hΛ1; have := h.hQ0; positivity

theorem Coeffs.garding (h : 𝒜.Coeffs g μ A q Λ Q) (z : Lp (Jet (m + 1)) 2 μ) :
    cG (m := m) Λ * ‖z‖ ^ 2 ≤ (h.Bt z (conjLp μ z)).re + CG (m := m) Λ Q * ‖valLp μ z‖ ^ 2 := by
  rw [L2_norm_sq, L2_norm_sq, h.Bt_apply, ← RCLike.re_to_complex,
    ← integral_re (h.integrable_Epw _ _), ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h.integrable_Epw _ _).re ((integrable_norm_sq _).const_mul _)]
  refine integral_mono_ae ((integrable_norm_sq _).const_mul _)
    ((h.integrable_Epw _ _).re.add ((integrable_norm_sq _).const_mul _)) ?_
  filter_upwards [coeFn_conjLp μ z, coeFn_valLp (μ := μ) z, h.hQ] with x h1 h2 hq
  rw [h1, h2]
  have := garding_pw 𝒜 g h.hΛ1 (h.hΛ x) hq (z x)
  unfold cG CG
  simpa using this

end FinAtlas

end Form

end LocalCalderon
