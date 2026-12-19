module

public import Proof.LocalCalderon.GreenBdForcing
public import Proof.LocalCalderon.GreenBdSystemEstimate
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open Set MeasureTheory Filter TopologicalSpace Metric TauCeti
open scoped ENNReal InnerProductSpace

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Uniform local control of the real and imaginary weak jets of a normalized
complex homogeneous equation, at a fixed integrability exponent. -/
theorem normalized_complex_jet_ball (hp : 1 < p) (hpt : p ≠ ⊤)
    {lam Λ B : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {Ω : Opens (E n)} {x : E n} {R : ℝ}, 0 < R → R ≤ 1 → ball x R ⊆ Ω →
      ∀ {L : Op n} {m : E n → Matrix (Fin n) (Fin n) ℝ},
      (∀ y ∈ Ω, L.a y = cplx (m y)) →
      AEStronglyMeasurable m (volume.restrict (ball x R)) →
      (∀ᵐ y, y ∈ ball x R → ∀ i j, |m y i j - A i j| ≤ δ) →
      (∀ᵐ y, y ∈ ball x R → ∀ i j, |m y i j| ≤ Λ) →
      (∀ i, MemLp (fun y => L.b y i) ⊤ (volume.restrict (ball x R))) →
      MemLp L.c ⊤ (volume.restrict (ball x R)) →
      (∀ᵐ y ∂volume.restrict (ball x R), ∀ i, ‖L.b y i‖ ≤ B) →
      (∀ᵐ y ∂volume.restrict (ball x R), ‖L.c y‖ ≤ B) →
      ∀ {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ},
      HasWeakFDerivOn volume Ω u Du → HasWeakFDerivOn volume Ω Du D2u →
      (∀ᵐ y ∂volume.restrict (Ω : Set (E n)), L.jet u Du D2u y = 0) →
      ∀ (w : Bool → Wkp (volume : Measure (E n)) Ω p 2),
      ((Wkp.value 2 (w false) : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] fun y => (u y).re) →
      ((Wkp.value 2 (w true) : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] fun y => (u y).im) →
      ∀ r ∈ Ioo 0 R, (R - r) *
        (∑ k, lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (w k))) p
          (volume.restrict (ball x r))) +
        (R - r) ^ 2 * (∑ k, lpNorm (Wkp.iteratedGradient 1 (w k)) p
          (volume.restrict (ball x r))) ≤
        C * ∑ k, lpNorm (Wkp.value 2 (w k)) p (volume.restrict (ball x R)) := by
  obtain ⟨δ, hδ, C, hC, hsys⟩ := system_jet_ball (n := n) (ι := Bool) hp hpt hlam hΛ
    (show 0 ≤ 2 * B * ((n : ℝ) + 1) by positivity)
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro A hA Ω x R hR hR1 hΩ L m hm hme hosc hmB hb hc hbB hcB u Du D2u hu hDu heq w hr hi
  let s : Bool → ℂ →L[ℝ] ℝ := fun k => if k then Complex.imCLM else Complex.reCLM
  have hs (k : Bool) (z : ℂ) : ‖s k z‖ ≤ ‖z‖ := by
    cases k
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
  let f := fun k y => s k ((∑ i, L.b y i * Du y (axis i)) + L.c y * u y)
  have hsub t (ht : t ≤ R) : (volume : Measure (E n)).restrict (ball x t) ≤
      volume.restrict (ball x R) := Measure.restrict_mono (ball_subset_ball ht) le_rfl
  have hf t (ht : t ≤ R) k := normalized_forcing_bound
    ((hsub t ht).trans (Measure.restrict_mono hΩ le_rfl)) hB
    (fun i => (hb i).mono_measure (hsub t ht)) (hc.mono_measure (hsub t ht))
    (ae_mono (hsub t ht) hbB) (ae_mono (hsub t ht) hcB)
    hu hDu (w false) (w true) hr hi (s k) (hs k)
  refine hsys hA hR hR1 hΩ hme hosc hmB w f (fun k => (hf R le_rfl k).1) ?_ ?_
  · intro k
    have hw : (Wkp.value 2 (w k) : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))]
        fun y => s k (u y) := by
      cases k
      · exact hr
      · exact hi
    exact ae_restrict_of_ae_restrict_of_subset hΩ (normalized_component_equation hm hu hDu heq
      (s k) (w k) hw)
  · intro t ht
    let V := fun q => ∑ k, lpNorm (Wkp.value 2 (w k)) p (volume.restrict (ball x q))
    let G := ∑ k, lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (w k))) p
      (volume.restrict (ball x t))
    have hle k : lpNorm (f k) p (volume.restrict (ball x t)) ≤ B * ((n : ℝ) * G + V t) := by
      refine (hf t ht.2 k).2.trans_eq ?_
      simp only [G, V, Fintype.sum_bool]
      ring
    have hV : V t ≤ V R := Finset.sum_le_sum fun k _ => lpNorm_mono_measure
      ((Lp.memLp (Wkp.value 2 (w k))).mono_measure (Measure.restrict_mono hΩ le_rfl))
      (hsub t ht.2)
    have hV0 : 0 ≤ V R := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
    have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
    change (∑ k, lpNorm (f k) p (volume.restrict (ball x t))) ≤ 2 * B * ((n : ℝ) + 1) * (G + V R)
    rw [Fintype.sum_bool]
    calc
      _ ≤ B * ((n : ℝ) * G + V t) + B * ((n : ℝ) * G + V t) :=
        add_le_add (hle true) (hle false)
      _ ≤ 2 * B * ((n : ℝ) * G + V R) := by
        linarith [mul_le_mul_of_nonneg_left hV hB]
      _ ≤ 2 * B * ((n : ℝ) + 1) * (G + V R) := by
        rw [mul_assoc (2 * B)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hV0]

end LocalCalderon.Thm21.GB
