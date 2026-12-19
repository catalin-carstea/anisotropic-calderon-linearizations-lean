module

public import Proof.LocalCalderon.GreenBdVariationalSource
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Set Filter TauCeti
open LocalCalderon.Thm21.Inhom LocalCalderon.Thm21.PU
open scoped ENNReal ContDiff

variable {n : ℕ}

/-- The fixed-patch variational estimate also applies before dividing the
equation by its smooth nowhere-zero principal multiplier. -/
theorem admissible_dirichlet_small_source (hn : 2 ≤ n) {L : Op n} {Ω : Opens (E n)}
    (hL : L.Admissible Ω) {x₀ : E n} (hx₀ : x₀ ∈ Ω) :
    ∃ R > 0, ∀ ρ ∈ Ioo 0 R, Metric.ball x₀ ρ ⊆ Ω ∧
      ∀ {S : Set (E n)}, IsCompact S → S ⊆ Metric.ball x₀ ρ →
      ∃ hB : volume (Metric.ball x₀ ρ) ≠ ⊤, ∃ C ≥ (0 : ℝ),
        ∀ {y : E n} {r : ℝ}, 0 < r → Metric.ball y r ⊆ S →
          ∀ {f : E n → ℂ}, MemLp f 2 volume → (∀ z ∉ Metric.ball y r, f z = 0) →
          ∃ w : euclidH10 (Metric.ball x₀ ρ) hB,
            ‖w‖ ≤ C * r ^ alpha n * lpNorm f 2 volume ∧
            VeryWeakSol L (Metric.ball x₀ ρ) (euclidCoord hB none w) f := by
  obtain ⟨κ, hκ, hκ0, ha, hb, hc, m, hm, hp⟩ := Nrm_data hL
  let N := Nrm κ L
  have hN : N.Admissible Ω :=
    ⟨ha, hb, hc, fun _ => 1, m, contDiffOn_const, fun _ _ => one_ne_zero, hm,
      fun z hz => by rw [hp z hz, one_smul]⟩
  obtain ⟨R, hR, hsolve⟩ := normalized_dirichlet_small_source hn hN hm hp hx₀
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  refine ⟨min R R₀, lt_min hR hR₀, ?_⟩
  intro ρ hρ
  have hBΩ : Metric.ball x₀ ρ ⊆ Ω :=
    (Metric.ball_subset_ball (hρ.2.le.trans (min_le_right _ _))).trans hball
  refine ⟨hBΩ, ?_⟩
  intro S hS hSB
  have hSΩ := hSB.trans hBΩ
  obtain ⟨hB, C, hC, hlocal⟩ := hsolve ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩ hS hSB
  have hinv := (hκ.inv hκ0).continuousOn.mono hSΩ
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hinv
  let q := S.indicator (fun z => (κ z)⁻¹)
  let M₀ := max M 0
  have hq : ∀ z, ‖q z‖ ≤ M₀ := by
    intro z
    by_cases hz : z ∈ S
    · dsimp only [q]; rw [indicator_of_mem hz]; exact (hM z hz).trans (le_max_left M 0)
    · simp [q, hz, M₀]
  have hqmeas : AEStronglyMeasurable q volume := by
    exact (aestronglyMeasurable_indicator_iff hS.measurableSet).2
      (hinv.aestronglyMeasurable hS.measurableSet)
  have hqLp := memLp_top_of_bound hqmeas M₀ (.of_forall hq)
  refine ⟨hB, C * M₀, mul_nonneg hC (le_max_right _ _), ?_⟩
  intro y r hr hy f hf hfs
  let g := q * f
  have hg : MemLp g 2 volume := hqLp.mul (r := 2) hf
  have hg0 (z : E n) (hz : z ∉ Metric.ball y r) : g z = 0 := by simp [g, hfs z hz]
  have hgn : lpNorm g 2 volume ≤ M₀ * lpNorm f 2 volume :=
    lpNorm_le_mul_lpNorm_of_ae_le_mul hg.aestronglyMeasurable hf
      (.of_forall fun z => (norm_mul_le (q z) (f z)).trans
        (mul_le_mul_of_nonneg_right (hq z) (norm_nonneg _)))
  obtain ⟨w, hw, hW⟩ := hlocal hr hy hg hg0
  refine ⟨w, hw.trans ((mul_le_mul_of_nonneg_left hgn (mul_nonneg hC
    (Real.rpow_nonneg hr.le _))).trans_eq (by ring)), hW.1, ?_⟩
  intro φ hφ hφc hs
  have hψ : ContDiff ℝ ∞ (fun z => κ z * φ z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Ω
    · exact (hκ.contDiffAt (Ω.isOpen.mem_nhds hz)).mul hφ.contDiffAt
    · have hzero : φ =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hBΩ (hs h)))
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (hzero.mono fun t ht => by have ht' : φ t = 0 := ht; simp [ht'])
  have hrec : (fun z => (κ z)⁻¹ * (κ z * φ z)) = φ := by
    funext z
    by_cases hz : z ∈ Metric.ball x₀ ρ
    · rw [← mul_assoc, inv_mul_cancel₀ (hκ0 z (hBΩ hz)), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hs h)), mul_zero, mul_zero]
  have hdata : (fun z => g z * (κ z * φ z)) = fun z => f z * φ z := by
    funext z
    by_cases hz : z ∈ Metric.ball y r
    · have hzS := hy hz
      change q z * f z * (κ z * φ z) = _
      rw [show q z = (κ z)⁻¹ by simp [q, hzS]]
      calc
        (κ z)⁻¹ * f z * (κ z * φ z) = ((κ z)⁻¹ * κ z) * (f z * φ z) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (hκ0 z (hSΩ hzS)), one_mul]
    · rw [hg0 z hz, hfs z hz, zero_mul, zero_mul]
  have hh := hW.2 _ hψ hφc.mul_left (tsupport_mul_subset_right.trans hs)
  change (∫ z, _ * (Nrm κ L).appT (fun z => κ z * φ z) z) = _ at hh
  rw [Nrm_appT, hrec, hdata] at hh
  exact hh

end LocalCalderon.Thm21.GB
