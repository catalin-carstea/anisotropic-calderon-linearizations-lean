module

public import Proof.LocalCalderon.Sobolev
public import Proof.LocalCalderon.CarlemanComplex
public import Proof.LocalCalderon.UCPSetup
public import Proof.LocalCalderon.UCPAlgebra
public import Proof.LocalCalderon.UCPCoeff
import Mathlib

/-! The cutoff commutator `F` and its elementary properties. -/

@[expose] public section

noncomputable section
open MeasureTheory Metric Filter Topology Set TopologicalSpace Finset
open scoped ContDiff ENNReal

namespace LocalCalderon.Carleman

variable {d : ℕ} {x₁ : E d}

theorem memLp_mul_cont {S : Set (E d)} (hS : IsCompact S) (w : E d → ℂ) (hw : Continuous w)
    (hwS : ∀ x, x ∉ S → w x = 0) {F : E d → ℂ} (hF : MemLp F 2 (volume.restrict S)) :
    MemLp (fun x => w x * F x) 2 volume := by
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hF' : MemLp (S.indicator F) 2 volume :=
    (memLp_indicator_iff_restrict hSm.nullMeasurableSet).2 hF
  have hwn : Continuous fun x => ‖w x‖ := hw.norm
  obtain ⟨M, hM0, hM⟩ := exists_bound_on hS hwn
  have e : (fun x => w x * F x) = fun x => w x * S.indicator F x := by
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, hwS x hx]
  rw [e]
  refine hF'.of_le_mul (c := M) (hw.aestronglyMeasurable.mul hF'.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ S
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using hM x hx) (norm_nonneg _)
  · simp [hx]

theorem cut_const (χ : ContDiffBump x₁) {x : E d} (hx : x ∈ ball x₁ χ.rIn) :
    (∀ k, dchi χ k x = 0) ∧ ∀ i k, ddchi χ i k x = 0 := by
  have h1 : ∀ y ∈ ball x₁ χ.rIn, fderiv ℝ (χ : E d → ℝ) y = 0 := fun y hy => by
    have : (χ : E d → ℝ) =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun w hw =>
        χ.one_of_mem_closedBall (ball_subset_closedBall hw)
    rw [this.fderiv_eq]; simp
  have h2 : ∀ k, dchi χ k =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun k =>
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy => by simp [dchi, h1 y hy]
  refine ⟨fun k => by simp [dchi, h1 x hx], fun i k => ?_⟩
  simp [ddchi, (h2 k).fderiv_eq]

/-- The commutator forcing term. -/
def Fcomm (a' : Fin d → Fin d → E d → ℝ) (b' : Fin d → E d → ℂ) (χ : ContDiffBump x₁)
    (u : E d → ℂ) (h : Fin d → E d → ℂ) (x : E d) : ℂ :=
  ∑ k, (alphaC (fun i k => a' i k x) (fun i => dchi χ i x) k : ℂ) * h k x +
    gammaC (fun i k => a' i k x) (fun k => b' k x) (fun i => dchi χ i x)
      (fun i k => ddchi χ i k x) * u x

theorem Fcomm_zero_of_cut {a' : Fin d → Fin d → E d → ℝ} {b' : Fin d → E d → ℂ}
    {χ : ContDiffBump x₁} {u : E d → ℂ} {h : Fin d → E d → ℂ} {x : E d}
    (h1 : ∀ k, dchi χ k x = 0) (h2 : ∀ i k, ddchi χ i k x = 0) : Fcomm a' b' χ u h x = 0 := by
  simp [Fcomm, alphaC, gammaC, h1, h2]

theorem Fcomm_zero_of_vanish {a' : Fin d → Fin d → E d → ℝ} {b' : Fin d → E d → ℂ}
    {χ : ContDiffBump x₁} {u : E d → ℂ} {h : Fin d → E d → ℂ} {x : E d}
    (h1 : ∀ k, h k x = 0) (h2 : u x = 0) : Fcomm a' b' χ u h x = 0 := by
  simp [Fcomm, h1, h2]

theorem memLp_Fcomm {a' : Fin d → Fin d → E d → ℝ} {b' : Fin d → E d → ℂ}
    (ha' : ∀ i k, ContDiff ℝ ∞ (a' i k)) (hb' : ∀ k, ContDiff ℝ ∞ (b' k))
    (χ : ContDiffBump x₁) {u : E d → ℂ} {h : Fin d → E d → ℂ} {S : Set (E d)}
    (hS : IsCompact S) (hSχ : closedBall x₁ χ.rOut ⊆ S)
    (hu : MemLp u 2 (volume.restrict S)) (hh : ∀ k, MemLp (h k) 2 (volume.restrict S)) :
    MemLp (Fcomm a' b' χ u h) 2 volume := by
  have c1 : ∀ k, Continuous (dchi χ k) := fun k => (contDiff_dchi χ k).continuous
  have c2 : ∀ i k, Continuous (ddchi χ i k) := fun i k => (contDiff_ddchi χ i k).continuous
  have ca : ∀ i k, Continuous (a' i k) := fun i k => (ha' i k).continuous
  have cb : ∀ k, Continuous (b' k) := fun k => (hb' k).continuous
  have z1 : ∀ k x, x ∉ S → dchi χ k x = 0 := fun k x hx =>
    (cut_zero χ (fun h' => hx (hSχ h'))).2.1 k
  have z2 : ∀ i k x, x ∉ S → ddchi χ i k x = 0 := fun i k x hx =>
    (cut_zero χ (fun h' => hx (hSχ h'))).2.2 i k
  have hα : ∀ k, Continuous fun x => ((alphaC (fun i k => a' i k x) (fun i => dchi χ i x) k : ℝ) : ℂ) :=
    fun k => Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun i _ => ((ca i k).add (ca k i)).mul (c1 i))
  have hγ : Continuous fun x => gammaC (fun i k => a' i k x) (fun k => b' k x)
      (fun i => dchi χ i x) (fun i k => ddchi χ i k x) := by
    unfold gammaC
    refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_).sub
      (continuous_finsetSum _ fun k _ => (cb k).mul (Complex.continuous_ofReal.comp (c1 k)))
    exact (Complex.continuous_ofReal.comp (ca i k)).mul (Complex.continuous_ofReal.comp (c2 i k))
  have hαz : ∀ k x, x ∉ S → ((alphaC (fun i k => a' i k x) (fun i => dchi χ i x) k : ℝ) : ℂ) = 0 :=
    fun k x hx => by simp [alphaC, z1 _ x hx]
  have hγz : ∀ x, x ∉ S → gammaC (fun i k => a' i k x) (fun k => b' k x)
      (fun i => dchi χ i x) (fun i k => ddchi χ i k x) = 0 := fun x hx => by
    simp [gammaC, z1 _ x hx, z2 _ _ x hx]
  unfold Fcomm
  refine (memLp_finsetSum _ fun k _ => ?_).add ?_
  · exact memLp_mul_cont hS _ (hα k) (hαz k) (hh k)
  · exact memLp_mul_cont hS _ hγ hγz hu

end LocalCalderon.Carleman
