module

public import Proof.LocalCalderon.GlobalN2SignedExtension
public import Proof.LocalCalderon.GlobalCapMetricMk
import Mathlib

/-! # N2: common signed metric extensions are positive on a small collar -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N2

open Set Filter Cap
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]

local notation "J" => 𝓡∂ n

private def symBilin (B : BilinE n) : BilinE n := (1 / 2 : ℝ) • (B + flipL n B)

private theorem symBilin_symm (B : BilinE n) (v w : E n) :
    symBilin B v w = symBilin B w v := by
  simp only [symBilin, smul_apply, add_apply, flipL_apply, smul_eq_mul]
  ring

private theorem symBilin_of_symm {B : BilinE n} (hB : ∀ v w, B v w = B w v) :
    symBilin B = B := by
  ext v w
  simp only [symBilin, smul_apply, add_apply, flipL_apply, smul_eq_mul]
  rw [hB w v]
  ring

private theorem contDiff_symBilin : ContDiff ℝ ∞ (symBilin (n := n)) := by
  unfold symBilin
  have h : ContDiff ℝ ∞ (fun B : BilinE n => B + flipL n B) :=
    contDiff_id.add (flipL n).contDiff
  exact (contDiff_const (c := (1 / 2 : ℝ))).smul h

/-- Smooth symmetric metric fields with matching jets and positive values at the center
give positive symmetric extensions that agree on the exterior side of a smaller collar. -/
theorem exists_common_signed_metrics {O : Set (E n)} (hO : IsOpen O)
    {x : E n} (hx : x ∈ O ∩ range J) {f₁ f₂ : E n → BilinE n}
    (hf₁ : ContDiffOn ℝ ∞ f₁ (O ∩ range J)) (hf₂ : ContDiffOn ℝ ∞ f₂ (O ∩ range J))
    (hSym₁ : ∀ y ∈ O ∩ range J, ∀ v w, f₁ y v w = f₁ y w v)
    (hSym₂ : ∀ y ∈ O ∩ range J, ∀ v w, f₂ y v w = f₂ y w v)
    (hPos₁ : ∀ v ≠ 0, 0 < f₁ x v v) (hPos₂ : ∀ v ≠ 0, 0 < f₂ x v v)
    (hjets : ∀ y ∈ O, y 0 = 0 → ∀ k : ℕ,
      iteratedFDerivWithin ℝ k f₁ (range J) y = iteratedFDerivWithin ℝ k f₂ (range J) y) :
    ∃ (r : ℝ) (F₁ F₂ : E n → BilinE n), 0 < r ∧ Metric.ball x r ⊆ O ∧
      ContDiffOn ℝ ∞ F₁ (Metric.ball x r) ∧ ContDiffOn ℝ ∞ F₂ (Metric.ball x r) ∧
      (∀ y ∈ Metric.ball x r, ∀ v w, F₁ y v w = F₁ y w v) ∧
      (∀ y ∈ Metric.ball x r, ∀ v w, F₂ y v w = F₂ y w v) ∧
      (∀ y ∈ Metric.ball x r, ∀ v ≠ 0, 0 < F₁ y v v) ∧
      (∀ y ∈ Metric.ball x r, ∀ v ≠ 0, 0 < F₂ y v v) ∧
      EqOn F₁ f₁ (Metric.ball x r ∩ range J) ∧ EqOn F₂ f₂ (Metric.ball x r ∩ range J) ∧
      EqOn F₁ F₂ (Metric.ball x r ∩ (range J)ᶜ) := by
  obtain ⟨r, F₁, F₂, hr, hrO, hF₁, hF₂, he₁, he₂, he⟩ :=
    exists_common_signed_extension hO hx.1 hf₁ hf₂ hjets
  let G₁ := symBilin ∘ F₁
  let G₂ := symBilin ∘ F₂
  have hG₁ := contDiff_symBilin.comp_contDiffOn hF₁
  have hG₂ := contDiff_symBilin.comp_contDiffOn hF₂
  have hge₁ : EqOn G₁ f₁ (Metric.ball x r ∩ range J) :=
    fun y hy => (congrArg symBilin (he₁ hy)).trans (symBilin_of_symm (hSym₁ y ⟨hrO hy.1, hy.2⟩))
  have hge₂ : EqOn G₂ f₂ (Metric.ball x r ∩ range J) :=
    fun y hy => (congrArg symBilin (he₂ hy)).trans (symBilin_of_symm (hSym₂ y ⟨hrO hy.1, hy.2⟩))
  have hx₁ := hge₁ (show x ∈ Metric.ball x r ∩ range J from ⟨Metric.mem_ball_self hr, hx.2⟩)
  have hx₂ := hge₂ (show x ∈ Metric.ball x r ∩ range J from ⟨Metric.mem_ball_self hr, hx.2⟩)
  have hP₁ : ∀ v ≠ 0, 0 < G₁ x v v := by rwa [hx₁]
  have hP₂ : ∀ v ≠ 0, 0 < G₂ x v v := by rwa [hx₂]
  have h₁ : ∀ᶠ y in 𝓝 x, ∀ v ≠ 0, 0 < G₁ y v v :=
    (hG₁.continuousOn.continuousAt (Metric.ball_mem_nhds _ hr)).eventually (eventually_posDef hP₁)
  have h₂ : ∀ᶠ y in 𝓝 x, ∀ v ≠ 0, 0 < G₂ y v v :=
    (hG₂.continuousOn.continuousAt (Metric.ball_mem_nhds _ hr)).eventually (eventually_posDef hP₂)
  have hh : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x r ∧ (∀ v ≠ 0, 0 < G₁ y v v) ∧ (∀ v ≠ 0, 0 < G₂ y v v) := by
    filter_upwards [Metric.ball_mem_nhds x hr, h₁, h₂] with y hy hy₁ hy₂
    exact ⟨hy, hy₁, hy₂⟩
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hh
  have hB : Metric.ball x ρ ⊆ Metric.ball x r := fun _ hy => (hρsub hy).1
  refine ⟨ρ, G₁, G₂, hρ, hB.trans hrO, hG₁.mono hB, hG₂.mono hB, ?_, ?_,
    fun y hy => (hρsub hy).2.1, fun y hy => (hρsub hy).2.2,
    hge₁.mono (inter_subset_inter_left _ hB), hge₂.mono (inter_subset_inter_left _ hB), ?_⟩
  · exact fun y _ => symBilin_symm (F₁ y)
  · exact fun y _ => symBilin_symm (F₂ y)
  · exact fun y hy => congrArg symBilin (he ⟨hB hy.1, hy.2⟩)

end LocalCalderon.Global.N2
