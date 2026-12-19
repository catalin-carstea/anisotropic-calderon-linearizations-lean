module

public import Proof.LocalCalderon.GreenBdVariationalBlock
public import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.GreenB0Bound
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set TauCeti
open LocalCalderon.Thm21.Inhom LocalCalderon.Thm21.Cross LocalCalderon.Thm21.PU
open LocalCalderon.Thm21.GK0
open scoped ENNReal ContDiff

variable {n : ℕ}

set_option maxHeartbeats 1500000 in
/-- On a fixed small ball, the local solution to a datum supported in a smaller
ball has Dirichlet jet norm bounded by one Sobolev power of the source radius. -/
theorem normalized_dirichlet_small_source (hn : 2 ≤ n) {L : Op n} {Ω : Opens (E n)}
    (hL : L.Admissible Ω) {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : SmoothElliptic Ω m)
    (hprincipal : ∀ x ∈ Ω, L.a x = cplx (m x)) {x₀ : E n} (hx₀ : x₀ ∈ Ω) :
    ∃ R > 0, ∀ ρ ∈ Ioo 0 R,
      ∀ {S : Set (E n)}, IsCompact S → S ⊆ Metric.ball x₀ ρ →
      ∃ hB : volume (Metric.ball x₀ ρ) ≠ ⊤, ∃ C ≥ (0 : ℝ),
        ∀ {y : E n} {r : ℝ}, 0 < r → Metric.ball y r ⊆ S →
          ∀ {f : E n → ℂ}, MemLp f 2 volume → (∀ z ∉ Metric.ball y r, f z = 0) →
          ∃ w : euclidH10 (Metric.ball x₀ ρ) hB,
            ‖w‖ ≤ C * r ^ alpha n * lpNorm f 2 volume ∧
            VeryWeakSol L (Metric.ball x₀ ρ) (euclidCoord hB none w) f := by
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨D, hD, R₁, hR₁, hsolve⟩ := normalized_small_ball_variational_inverse i₀
    (Lt_admissible Ω.isOpen hL) hm hprincipal isCompact_singleton (singleton_subset_iff.mpr hx₀)
  obtain ⟨R₂, hR₂, hRΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, ?_⟩
  intro ρ hρ S hS hSB
  let B : Opens (E n) := ⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩
  have hBΩ : (B : Set (E n)) ⊆ Ω := (Metric.ball_subset_ball (hρ.2.le.trans (min_le_right _ _))).trans hRΩ
  obtain ⟨hB, Q, hQ, hRight⟩ := hsolve x₀ (mem_singleton _) ρ hρ.1
    (hρ.2.trans_le (min_le_left _ _))
  obtain ⟨C, hC, hload⟩ := euclidH10_adjoint_ball_bound hn (Ω := B) hB hS hSB
  refine ⟨hB, D * C, mul_nonneg hD hC, ?_⟩
  intro y r hr hsmall f hf hsupport
  let A := Metric.ball y r
  have hAB : A ⊆ (B : Set (E n)) := hsmall.trans hSB
  let g := (hf.restrict A).toLp f
  let fB := extendByZeroLpₗᵢ ℂ volume measurableSet_ball.nullMeasurableSet hAB g
  let P := euclidCoord hB none
  let w := Q (P.adjoint fB)
  have hfm : (fB : E n → ℂ) =ᵐ[volume.restrict B] f := by
    refine (coeFn_extendByZeroLpₗᵢ ℂ measurableSet_ball.nullMeasurableSet hAB g).trans ?_
    have hh := indicator_ae_congr measurableSet_ball (hf.restrict A).coeFn_toLp
    exact (Filter.EventuallyEq.trans (ae_restrict_of_ae hh)) (Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ A
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]; exact (hsupport x hx).symm)
  have hg : ‖g‖ ≤ lpNorm f 2 volume := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hload' := hload y hr hsmall g
  have hw : ‖w‖ ≤ D * C * r ^ alpha n * lpNorm f 2 volume := by
    exact (Q.le_of_opNorm_le hQ _).trans ((mul_le_mul_of_nonneg_left
      (hload'.trans (mul_le_mul_of_nonneg_left hg (by positivity))) hD).trans_eq (by ring))
  refine ⟨w, hw, ⟨fun K hK _ => (Lp.memLp (P w)).mono_measure (Measure.restrict_mono hK le_rfl), ?_⟩⟩
  intro χ hχ hχc hχB
  have hχU := hχB.trans hBΩ
  have heq x (hx : x ∈ (B : Set (E n))) : L.appT χ x = (Lt L).app χ x :=
    Op.appT_eq L Ω.isOpen hL.1 hL.2.1 ((hχ.of_le (by simp)).contDiffAt) (hBΩ hx)
  have hset1 : (∫ z, P w z * L.appT χ z) = ∫ z in (B : Set (E n)), P w z * L.appT χ z := by
    simpa only [Measure.restrict_univ] using
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := (volume : Measure (E n)))
        (f := fun z => P w z * L.appT χ z) MeasurableSet.univ (subset_univ (B : Set (E n)))
        (fun z hz => by rw [(app_appT_zero L (fun h => hz.2 (hχB h))).2, mul_zero]))
  have hset2 : (∫ z, f z * χ z) = ∫ z in (B : Set (E n)), f z * χ z := by
    simpa only [Measure.restrict_univ] using
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := (volume : Measure (E n)))
        (f := fun z => f z * χ z) MeasurableSet.univ (subset_univ (B : Set (E n)))
        (fun z hz => by rw [image_eq_zero_of_notMem_tsupport (fun h => hz.2 (hχB h)), mul_zero]))
  change (∫ z, P w z * L.appT χ z) = ∫ z, f z * χ z
  rw [hset1, hset2]
  calc
    _ = ∫ z in (B : Set (E n)), P w z * (Lt L).app χ z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with z hz
      rw [heq z hz]
    _ = ∫ z in (B : Set (E n)), fB z * χ z := hRight fB χ ⟨hχ, hχc, hχB⟩
    _ = _ := integral_congr_ae (hfm.mono fun z hz => congrArg (· * χ z) hz)

end LocalCalderon.Thm21.GB
