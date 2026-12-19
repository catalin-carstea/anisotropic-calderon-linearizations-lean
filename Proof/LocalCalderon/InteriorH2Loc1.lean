module

public import Proof.LocalCalderon.InteriorH2Loc2
import Mathlib

/-! First stage: `H¹` regularity of the truncated solution. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

theorem memLp_cmul_cs {c u : E n → ℂ} (hc : Continuous c) (hcs : HasCompactSupport c)
    (hu : MemLp u 2 volume) : MemLp (fun x => c x * u x) 2 volume := by
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hcs
  refine hu.of_le_mul (c := B) (hc.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

theorem stage1_abs {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m)
    {zt : Fin n → E n → ℂ} (hz : ∀ i, ContDiff ℝ ∞ (zt i)) (hzc : ∀ i, HasCompactSupport (zt i))
    {O : Set (E n)} (hO : IsOpen O) {K S : Set (E n)} (hK : IsCompact K) (hS : IsCompact S)
    (hKS : K ⊆ interior S) (hSO : S ⊆ O) (hpd : ∀ x ∈ S, (m x).PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u g : E n → ℂ), MemLp u 2 volume → MemLp g 2 volume →
      (∀ ψ : E n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
        ∫ x, u x * (-(Zt m ψ x) - ∑ i, d1 (fun z => zt i z * ψ z) i x) = ∫ x, g x * ψ x) →
      ∃ w : Fin n → E n → ℂ, (∀ k, MemLp (w k) 2 (volume.restrict K)) ∧
        (∀ V : TopologicalSpace.Opens (E n), (V : Set (E n)) ⊆ K →
          TauCeti.HasWeakFDerivOn volume V u (fun x => ofCoords fun k => w k x)) ∧
        ∫ x in K, ∑ k, ‖w k x‖ ^ 2 ≤ C * ∫ x in S, (‖u x‖ ^ 2 + ‖g x‖ ^ 2) := by
  obtain ⟨C1, hC1, H⟩ := h1_reg hm hO hK hS hKS hSO hpd
  obtain ⟨M0, hM0⟩ := hS.exists_bound_of_continuousOn (continuous_Phi hm hz).continuousOn
  set M : ℝ := max M0 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have hPM : ∀ x ∈ S, Phi m zt x ≤ M := fun x hx =>
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hM0 x hx)).trans (le_max_left _ _)
  set B1 : ℝ := 3 + 2 * M ^ 2 + n * M ^ 2 with hB1
  have hB10 : 0 ≤ B1 := by positivity
  refine ⟨C1 * B1, by positivity, ?_⟩
  intro u g hu hg hrel
  have hdz : ∀ i, Continuous (d1 (zt i) i) := fun i => (contDiff_d1_top (hz i) i).continuous
  have hdzc : ∀ i, HasCompactSupport (d1 (zt i) i) := fun i => hasCompactSupport_d1 (hzc i) i
  have hGc : MemLp (fun x => g x + (∑ i, d1 (zt i) i x) * u x) 2 volume := by
    refine hg.add (memLp_cmul_cs (c := fun x => ∑ i, d1 (zt i) i x)
      (continuous_finsetSum _ fun i _ => hdz i) (hcs_sumC _ fun i _ => hdzc i) hu)
  have hHc : ∀ i, MemLp (fun x => -(zt i x) * u x) 2 volume := fun i =>
    memLp_cmul_cs (c := fun x => -(zt i x)) (hz i).continuous.neg (hzc i).neg hu
  have hT1 : T1Hyp m u (fun x => g x + (∑ i, d1 (zt i) i x) * u x) (fun i x => -(zt i x) * u x) O :=
    { hm := hm, hv := hu, hG := hGc, hH := hHc
      weak := fun ψ hψ hψc hψO => weakAt_of_eq hm hz hu hg hrel hψ hψc hψO }
  obtain ⟨w, hw1, hw2, hw3⟩ := H u _ _ hT1
  refine ⟨w, hw1, hw2, hw3.trans ?_⟩
  have hST : ∀ x ∈ S, ‖u x‖ ^ 2 + ‖g x + (∑ i, d1 (zt i) i x) * u x‖ ^ 2 +
      ∑ i, ‖-(zt i x) * u x‖ ^ 2 ≤ B1 * (‖u x‖ ^ 2 + ‖g x‖ ^ 2) := by
    intro x hx
    have hP := hPM x hx
    have hn1 : 0 ≤ ∑ i, ‖zt i x‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hn2 : 0 ≤ ∑ i, ∑ l, ‖d1 (zt i) l x‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _
    have hn3 : 0 ≤ ∑ i, ∑ k, ∑ l, |d1 (fun y => m y i k) l x| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
        Finset.sum_nonneg fun l _ => abs_nonneg _
    have hP' : (∑ i, ‖zt i x‖) + (∑ i, ∑ l, ‖d1 (zt i) l x‖) +
        ∑ i, ∑ k, ∑ l, |d1 (fun y => m y i k) l x| ≤ M := hP
    have hA : ‖∑ i, d1 (zt i) i x‖ ≤ M := by
      refine (norm_sum_le _ _).trans ?_
      have : ∑ i, ‖d1 (zt i) i x‖ ≤ ∑ i, ∑ l, ‖d1 (zt i) l x‖ :=
        Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun l => ‖d1 (zt i) l x‖)
          (fun l _ => norm_nonneg _) (Finset.mem_univ i)
      linarith
    have hzk : ∀ k, ‖zt k x‖ ≤ M := fun k =>
      (Finset.single_le_sum (f := fun i => ‖zt i x‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ k)).trans (by linarith)
    have hGn : ‖g x + (∑ i, d1 (zt i) i x) * u x‖ ≤ ‖g x‖ + M * ‖u x‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have hGs : ‖g x + (∑ i, d1 (zt i) i x) * u x‖ ^ 2 ≤ 2 * ‖g x‖ ^ 2 + 2 * M ^ 2 * ‖u x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hGn 2
      nlinarith [sq_nonneg (‖g x‖ - M * ‖u x‖)]
    have hHs : ∑ i, ‖-(zt i x) * u x‖ ^ 2 ≤ n * (M ^ 2 * ‖u x‖ ^ 2) := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun i => ‖-(zt i x) * u x‖ ^ 2)
        (M ^ 2 * ‖u x‖ ^ 2) (fun i _ => by
          rw [norm_mul, norm_neg, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hzk i) 2)
            (by positivity))
      simpa using this
    have h1 : 0 ≤ ‖u x‖ ^ 2 := by positivity
    have h2 : 0 ≤ ‖g x‖ ^ 2 := by positivity
    have h3 : 0 ≤ M ^ 2 * ‖u x‖ ^ 2 := by positivity
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [hB1]
    have h4 : 0 ≤ M ^ 2 * ‖g x‖ ^ 2 := by positivity
    nlinarith [mul_nonneg hn h3, mul_nonneg hn h4]
  have iL : Integrable (fun x => ‖u x‖ ^ 2 + ‖g x + (∑ i, d1 (zt i) i x) * u x‖ ^ 2 +
      ∑ i, ‖-(zt i x) * u x‖ ^ 2) (volume.restrict S) :=
    ((hu.norm.integrable_sq.add hGc.norm.integrable_sq).add
      (integrable_finsetSum _ fun i _ => (hHc i).norm.integrable_sq)).integrableOn
  have iR : Integrable (fun x => B1 * (‖u x‖ ^ 2 + ‖g x‖ ^ 2)) (volume.restrict S) :=
    ((hu.norm.integrable_sq.add hg.norm.integrable_sq).const_mul B1).integrableOn
  have := setIntegral_mono_on iL iR hS.measurableSet hST
  rw [integral_const_mul] at this
  calc C1 * _ ≤ C1 * (B1 * ∫ x in S, (‖u x‖ ^ 2 + ‖g x‖ ^ 2)) := mul_le_mul_of_nonneg_left this hC1
    _ = _ := by ring

end LocalCalderon.Thm21.IH
