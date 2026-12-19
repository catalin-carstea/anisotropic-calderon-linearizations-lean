module

public import Proof.LocalCalderon.GreenBdBlockReduction
public import Proof.LocalCalderon.GreenBdH10Projection
public import Proof.LocalCalderon.Thm21CrossOps
public import Proof.LocalCalderon.InhomJets
import TauCeti.MeasureTheory.Function.Lp.Norm
import Proof.LocalCalderon.GreenBdCutoffCoefficients
import Proof.LocalCalderon.GreenBdWeakCutoff
import Proof.LocalCalderon.GreenBdShellDatum
import Proof.LocalCalderon.InteriorH2
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Filter Set
open LocalCalderon.Thm21.GK0
open LocalCalderon.Thm21.Cross LocalCalderon.Thm21.Inhom
open scoped ENNReal

variable {n : ℕ}

/-- Turn a variational solution for a small supported datum into a sharp
restricted estimate for the given global Green operator. -/
theorem green_block_on_cutoff_patch (hn : 2 ≤ n) {L : Op n} {U B V : Opens (E n)}
    (hL : L.Admissible U) {G : P n → ℂ} (hG : GreenKernel L U G)
    (hBU : B ≤ U) (hVU : V ≤ U) (hB : volume (B : Set (E n)) ≠ ⊤)
    {A K S S' : Set (E n)} (hA : IsCompact A) (hAU : A ⊆ U) (hSA : S ⊆ A)
    (hK : IsCompact K) (hKB : K ⊆ B) (hKV : K ⊆ V)
    (hS : IsCompact S) (hS' : IsCompact S') (hS'B : S' ⊆ B)
    (hSS' : S ⊆ interior S') (hdisj : Disjoint K S') (hSV : Disjoint S V)
    {χ : E n → ℂ} (hχ : TestFn B χ) (hχK : EqOn χ 1 K)
    (h₁ : ∀ i, tsupport (d1 χ i) ⊆ S) (h₂ : ∀ i j, tsupport (d2 χ i j) ⊆ S)
    {D : ℝ} (hD : 0 ≤ D)
    (hsolve : ∀ {y : E n} {r : ℝ}, 0 < r → Metric.ball y r ⊆ K →
      ∀ {f : E n → ℂ}, MemLp f 2 volume → (∀ z ∉ Metric.ball y r, f z = 0) →
      ∃ w : euclidH10 (B : Set (E n)) hB,
        ‖w‖ ≤ D * r ^ alpha n * lpNorm f 2 volume ∧
        VeryWeakSol L B (euclidCoord hB none w) f) :
    ∃ C ≥ (0 : ℝ), ∀ (x : E n), ∀ y ∈ K, ∀ r ∈ Ioc (0 : ℝ) 1,
      Metric.ball x r ⊆ K → Metric.ball y r ⊆ K →
      ∀ f : E n → ℂ, AdmD A f → (∀ z ∉ Metric.ball y r, f z = 0) →
        lpNorm (kernelOp U G f) 2 (volume.restrict (Metric.ball x r)) ≤
          C * r ^ (2 * alpha n) * lpNorm f 2 volume := by
  have hSB : S ⊆ B := hSS'.trans (interior_subset.trans hS'B)
  have hLB : L.Admissible B := admissible_mono hL hBU
  obtain ⟨b, c, hb, hc, hcomm⟩ := transpose_cutoff_coefficients hBU hL hχ hS hSB h₁ h₂
  obtain ⟨M, hM, hdatum⟩ := cutoff_datum_l2 hS hSB hb hc
  obtain ⟨J, hJ⟩ := interiorH2Estimate n L B hLB S S' hS hS' hS'B hSS'
  obtain ⟨E₀, hE₀, hrestrict⟩ := euclidH10_ball_restriction hn hB hK hKB
  apply green_block_of_localized_solution hn hL hG hA hAU hVU hK hKV
    (D := (E₀ + M * (1 + max J 0)) * D) (by positivity)
  intro x y hy r hr hxB hyB f hf hfs
  obtain ⟨w, hw, hu⟩ := hsolve hr.1 hyB hf.1 hfs
  let u : E n → ℂ := euclidCoord hB none w
  have huB : MemLp u 2 (volume.restrict (B : Set (E n))) := Lp.memLp _
  have hfB : L2Loc (B : Set (E n)) f := fun T _ _ => hf.1.restrict T
  obtain ⟨Du, DDu, hu₂, -⟩ := interiorH2 n L B hLB u f hfB hu
  have huNorm {T : Set (E n)} (hTB : T ⊆ B) :
      lpNorm u 2 (volume.restrict T) ≤ ‖w‖ := by
    apply le_trans _ (coordinate_norm_le hB w none)
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono huB.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono hTB le_rfl))
  have hfzero : eLpNorm f 2 (volume.restrict S') = 0 := by
    rw [eLpNorm_congr_ae ((ae_restrict_iff' hS'.measurableSet).2
      (.of_forall fun z hz => hfs z fun hz' => Set.disjoint_left.mp hdisj (hyB hz') hz))]
    simp
  have hDj := hJ u f Du DDu hfB hu hu₂
  rw [hfzero, zero_add] at hDj
  have hm' := huB.mono_measure (Measure.restrict_mono hS'B le_rfl)
  have hDn : lpNorm Du 2 (volume.restrict S) ≤ max J 0 * ‖w‖ := by
    have htop : ENNReal.ofReal J * eLpNorm u 2 (volume.restrict S') ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm'.eLpNorm_ne_top
    refine (ENNReal.toReal_mono htop ((le_add_of_nonneg_left bot_le).trans hDj)).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal']
    exact mul_le_mul_of_nonneg_left (huNorm hS'B) (le_max_right _ _)
  obtain ⟨he, heNorm⟩ := hdatum (hu₂.1.1 S hSB hS) (hu₂.1.2.1 S hSB hS)
  let e := fun z => (∑ i, (d1 (b i) i z * u z + b i z * Du z (axis i))) - c z * u z
  let v := fun z => χ z * u z
  have hχf : (fun z => χ z * f z) = f := by
    funext z
    by_cases hz : z ∈ Metric.ball y r
    · rw [hχK (hyB hz)]; simp
    · rw [hfs z hz, mul_zero]
  have hv := weak_cutoff_transfer hBU hL hu hfB hu₂.1.2.2 hχ hc.1 (fun i => (hb i).1) hcomm
  have hv' : VeryWeakSol L U v ((fun z => χ z * f z) + e) := by
    convert hv using 2
    simp only [Pi.add_apply, e, u]
    ring
  rw [hχf] at hv'
  obtain ⟨dv, ddv, hv₂, hvEq⟩ := interiorH2 n L U hL v (f + e)
    (fun T _ _ => (hf.1.add he.1).restrict T) hv'
  refine ⟨v, e, dv, ddv, hv₂, hχ.2.1.mul_right,
    tsupport_mul_subset_left.trans (hχ.2.2.trans hBU), ⟨he.1, fun z hz => he.2 z (fun hzS => hz (hSA hzS))⟩,
    fun z hz => he.2 z (fun hzs => Set.disjoint_left.mp hSV hzs hz), hvEq, ?_, ?_⟩
  · have hae : v =ᵐ[volume.restrict (Metric.ball x r)] u :=
      (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (.of_forall fun z hz => by simp [v, hχK (hxB hz)])
    rw [lpNorm_congr_ae hae]
    have hres := hrestrict x hr.1 hxB w
    rw [Lp.norm_eq_lpNorm_of_ae_eq (Lp.coeFn_restrictOfSubsetL (hxB.trans hKB) _)] at hres
    refine hres.trans ((mul_le_mul_of_nonneg_left hw (mul_nonneg hE₀ (Real.rpow_nonneg hr.1.le _))).trans ?_)
    calc
      E₀ * r ^ alpha n * (D * r ^ alpha n * lpNorm f 2 volume) =
          E₀ * D * (r ^ alpha n * r ^ alpha n) * lpNorm f 2 volume := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hr.1, ← two_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hM (by positivity))) hD)
          (Real.rpow_nonneg hr.1.le _)) lpNorm_nonneg
  · refine heNorm.trans ((mul_le_mul_of_nonneg_left (add_le_add (huNorm hSB) hDn) hM).trans ?_)
    have hmain := mul_le_mul_of_nonneg_left hw (mul_nonneg hM (by positivity : 0 ≤ 1 + max J 0))
    calc
      M * (‖w‖ + max J 0 * ‖w‖) = (M * (1 + max J 0)) * ‖w‖ := by ring
      _ ≤ _ := hmain.trans (by
        calc
          M * (1 + max J 0) * (D * r ^ alpha n * lpNorm f 2 volume) =
              (M * (1 + max J 0) * D) * r ^ alpha n * lpNorm f 2 volume := by ring
          _ ≤ _ := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE₀) hD)
              (Real.rpow_nonneg hr.1.le _)) lpNorm_nonneg)

end LocalCalderon.Thm21.GB
