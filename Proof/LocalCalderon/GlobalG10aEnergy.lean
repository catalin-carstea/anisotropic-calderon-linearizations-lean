module

public import Proof.LocalCalderon.GlobalG10aGlobal
public import Proof.LocalCalderon.DirichletMain
import Mathlib

/-! # G10a, energy step: a weak Dirichlet solution of the Laplacian has `Du = 0`

Test the equation with the conjugate of the solution, through the Hilbert space `H` of
`H¹₀` jets (`H10Assembly`), and use the pointwise coercivity of the metric. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter Complex
open scoped ContDiff Manifold Topology ENNReal ComplexConjugate

section Energy

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

namespace FinAtlas

variable (𝒜 : FinAtlas (m + 1) M) (g : Metric (m + 1) M)

theorem epw_laplace_re_ge {Λ : ℝ} (hΛ1 : 1 ≤ Λ) {x : M}
    (hΛ : ∀ i j, |coeff g (𝒜.sel x) (extChartAt J (𝒜.sel x) x) i j| ≤ Λ) (c : Jet (m + 1)) :
    1 / ((m + 1) * Λ) * ∑ i : Fin (m + 1), ‖c (some i)‖ ^ 2 ≤
      (𝒜.Epw g (0 : Form (m + 1) M) (0 : M → ℂ) x c (cj c)).re := by
  have hL : 0 < 1 / (((m : ℝ) + 1) * Λ) := by positivity
  have hx := 𝒜.sel_source x
  have hpos : ∀ a : Fin (m + 1) → ℂ, 1 / ((m + 1) * Λ) * ∑ i, ‖a i‖ ^ 2 ≤
      (∑ i, ∑ j, ((𝒜.Gm g x i j : ℝ) : ℂ) * a i * conj (a j)).re := by
    intro a
    have h1 := sum_sq_le_fns g (𝒜.sel x) hx (Λ := Λ)
      (fun i => (le_abs_self _).trans (hΛ i i)) (recon (𝒜.sel x) x a)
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
  have hE : 𝒜.Epw g (0 : Form (m + 1) M) (0 : M → ℂ) x c (cj c) =
      ∑ i, ∑ j, ((𝒜.Gm g x i j : ℝ) : ℂ) * c (some i) * conj (c (some j)) := by
    simp [Epw, Ac]
  rw [hE]
  exact hpos (fun i => c (some i))

end FinAtlas

variable [CompactSpace M]

open FinAtlas

theorem G10a.Du_zero {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (hden : SmoothDensity g μ) {u : M → ℂ} {Du : Form (m + 1) M}
    (hw : WeakDirichlet g μ (0 : Form (m + 1) M) (0 : M → ℂ) u Du 0) :
    ∀ᵐ x ∂μ, Du x = 0 := by
  haveI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := M)
  have hA : SmoothForm (0 : Form (m + 1) M) := fun p i => by
    show ContDiffOn ℝ ∞ (fun _ => (0 : ℂ)) _
    exact contDiffOn_const
  have hq : MemLp (0 : M → ℂ) ⊤ μ := MemLp.zero
  obtain ⟨Λ, hc⟩ := 𝒜.exists_coeffs g hA hq
  obtain ⟨a, haH, hae⟩ := 𝒜.exists_mem_H_of_density hμ (fun x i j => (hc.hΛ x i j).1) hden hw.1
  have hB : ∀ y, hc.BH ⟨a, haH⟩ y = 0 := by
    intro y
    have := FinAtlas.H_ext 𝒜 μ (hc.BH ⟨a, haH⟩).continuous continuous_const
      (g := fun _ => (0 : ℂ)) (fun v => by
        rw [hc.BH_apply, ← FinAtlas.greenPair_of_ae ⟨a, haH⟩ hae v, hw.2 v v.2.1 v.2.2]
        simp)
    exact congrFun this y
  have h0 := hB (𝒜.σ μ ⟨a, haH⟩)
  rw [hc.BH_apply] at h0
  have hint : ∫ x, 𝒜.Epw g (0 : Form (m + 1) M) (0 : M → ℂ) x (a x) (cj (a x)) ∂μ = 0 := by
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_conjLp μ a] with x hx
    show _ = 𝒜.Epw g _ _ x (a x) ((conjLp μ a) x)
    rw [hx]
  have hi : Integrable (fun x => 𝒜.Epw g (0 : Form (m + 1) M) (0 : M → ℂ) x (a x) (cj (a x))) μ := by
    have hi := hc.integrable_Epw a (FinAtlas.conjLp μ a)
    refine hi.congr ?_
    filter_upwards [FinAtlas.coeFn_conjLp μ a] with x hx
    rw [hx]
  have hre : ∫ x, (𝒜.Epw g (0 : Form (m + 1) M) (0 : M → ℂ) x (a x) (cj (a x))).re ∂μ = 0 := by
    have h := integral_re hi
    rw [hint] at h
    simpa using h
  have hnn : 0 ≤ᵐ[μ] fun x => (𝒜.Epw g (0 : Form (m + 1) M) (0 : M → ℂ) x (a x) (cj (a x))).re := by
    refine Eventually.of_forall fun x => ?_
    have h := 𝒜.epw_laplace_re_ge g hc.hΛ1 (fun i j => (hc.hΛ x i j).1) (a x)
    have : 0 ≤ 1 / (((m : ℝ) + 1) * Λ) * ∑ i : Fin (m + 1), ‖a x (some i)‖ ^ 2 := by
      have := hc.hΛ1; positivity
    exact this.trans h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hi.re).1 hre
  filter_upwards [hae, hz] with x hx1 hx2
  have hL : 0 < 1 / (((m : ℝ) + 1) * Λ) := by have := hc.hΛ1; positivity
  have hle := 𝒜.epw_laplace_re_ge g hc.hΛ1 (fun i j => (hc.hΛ x i j).1) (a x)
  have hsum : ∑ i : Fin (m + 1), ‖a x (some i)‖ ^ 2 ≤ 0 := by
    have h2 : (𝒜.Epw g (0 : Form (m + 1) M) (0 : M → ℂ) x (a x) (cj (a x))).re = 0 := hx2
    rw [h2] at hle
    by_contra hpos
    replace hpos := not_le.1 hpos
    have := mul_pos hL hpos
    linarith
  have hcomp : ∀ j, Du x (fr (𝒜.sel x) x j) = 0 := fun j => by
    have h1 : (a : M → Jet (m + 1)) x (some j) = Du x (fr (𝒜.sel x) x j) := by
      have := congrArg (fun z => z (some j)) hx1
      simpa [FinAtlas.jet] using this
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1
      (le_antisymm hsum (Finset.sum_nonneg fun i _ => by positivity)) j (Finset.mem_univ j)
    rw [← h1]
    exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h3)
  rw [← recon_self (𝒜.sel x) (𝒜.sel_source x) (Du x)]
  simp only [hcomp]
  ext w
  simp [recon_apply]

end Energy

end LocalCalderon
