module

public import Proof.LocalCalderon.InteriorH2Conv
import Mathlib

/-! `L²` convergence of the mollified data. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution ComplexConjugate ENNReal

variable {n : ℕ}

theorem tendsto_add0 {μ : Measure (E n)} {f g : ℕ → E n → ℂ}
    (hf : Tendsto (fun j => eLpNorm (f j) 2 μ) atTop (𝓝 0))
    (hg : Tendsto (fun j => eLpNorm (g j) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => f j x + g j x) 2 μ) atTop (𝓝 0) := by
  have h := hf.add hg
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun j => bot_le) fun j => ?_
  exact eLpNorm_add_le (f := f j) (g := g j) (by norm_num)

theorem tendsto_neg0 {μ : Measure (E n)} {f : ℕ → E n → ℂ}
    (hf : Tendsto (fun j => eLpNorm (f j) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => -f j x) 2 μ) atTop (𝓝 0) := by
  refine hf.congr fun j => ?_
  exact (eLpNorm_neg (f j) 2 μ).symm

theorem tendsto_sub0 {μ : Measure (E n)} {f g : ℕ → E n → ℂ}
    (hf : Tendsto (fun j => eLpNorm (f j) 2 μ) atTop (𝓝 0))
    (hg : Tendsto (fun j => eLpNorm (g j) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => f j x - g j x) 2 μ) atTop (𝓝 0) := by
  have := tendsto_add0 hf (tendsto_neg0 hg)
  simpa [sub_eq_add_neg] using this

theorem tendsto_sum0 {μ : Measure (E n)} {ι : Type*} (s : Finset ι) {f : ι → ℕ → E n → ℂ}
    (h : ∀ i ∈ s, Tendsto (fun j => eLpNorm (f i j) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => ∑ i ∈ s, f i j x) 2 μ) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := tendsto_add0 h1 h2
    simpa [Finset.sum_insert ha] using this

theorem hcs_sum {ι : Type*} (s : Finset ι) {f : ι → E n → ℝ}
    (h : ∀ i ∈ s, HasCompactSupport (f i)) : HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (HasCompactSupport.zero : HasCompactSupport (0 : E n → ℝ))
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact this

variable {m : E n → Matrix (Fin n) (Fin n) ℝ}

theorem memLp_nuv_mul (hm : MCoef m) {v : E n → ℂ} (hv : MemLp v 2 volume) (i : Fin n) :
    MemLp (fun y => ((nuv m i y : ℝ) : ℂ) * v y) 2 volume := by
  have hc : Continuous (nuv m i) := by
    unfold nuv
    exact continuous_finsetSum _ fun k _ => (contDiff_d1_top (hm.smooth i k) k).continuous
  have hcs : HasCompactSupport (nuv m i) := by
    unfold nuv
    exact hcs_sum Finset.univ fun k _ => hasCompactSupport_d1 (hm.compact i k) k
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hc
  refine MemLp.of_le_mul (g := v) (c := B) hv ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact (Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul hv.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)

theorem tendsto_Hmol (hm : MCoef m) {δ : ℝ} (hδ : 0 < δ) {v : E n → ℂ} (hv : MemLp v 2 volume)
    {H : Fin n → E n → ℂ} (hH : ∀ i, MemLp (H i) 2 volume) (i : Fin n) :
    Tendsto (fun j => eLpNorm (Hmol m (kern δ hδ j) v H i - H i) 2 volume) atTop (𝓝 0) := by
  have hvl : LocallyIntegrable v volume := hv.locallyIntegrable (by norm_num)
  have hl1 : ∀ j, ContDiff ℝ ∞ (kern (n := n) δ hδ j) := kern_smooth δ hδ
  have hl2 : ∀ j, HasCompactSupport (kern (n := n) δ hδ j) := kern_compact δ hδ
  have hν := memLp_nuv_mul hm hv i
  have t1 := tendsto_mol hδ (hH i)
  have t3 := tendsto_mol hδ hν
  have t2 := tendsto_sum0 (μ := volume) Finset.univ (f := fun k j => cm m (kern δ hδ j) v i k -
      fun x => ((d1 (fun z => m z i k) k x : ℝ) : ℂ) * v x) (fun k _ => tendsto_cm hm hδ hv i k)
  have t13 := tendsto_sub0 (tendsto_add0 t1 t2) t3
  refine t13.congr fun j => ?_
  congr 1
  funext x
  simp only [Hmol, Pi.sub_apply, nuv, Finset.sum_sub_distrib]
  push_cast
  simp only [Finset.sum_mul]
  ring

end LocalCalderon.Thm21.IH
