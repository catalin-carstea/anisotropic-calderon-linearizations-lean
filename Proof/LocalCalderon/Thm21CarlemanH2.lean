module

public import Proof.LocalCalderon.Thm21CarlemanSmooth
public import Proof.LocalCalderon.CarlemanMollify
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import Mathlib

/-! Passage from smooth to `H²` data for the weight `e^{τψ}` (compact support in `K`, smooth
estimate on a thickening of `K`).

Adapted from `Proof/LocalCalderon/CarlemanMollify.lean` (Leanflow-v2 paper
`anisotropic-calderon-linearizations`). -/

@[expose] public section

noncomputable section
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal
namespace LocalCalderon.Carleman

variable {d : ℕ}

theorem tw_tsupport_mol_subset (φ : ContDiffBump (0 : E d)) {f : E d → ℝ} {K : Set (E d)}
    (hf : ∀ y, y ∉ K → f y = 0) : tsupport (mol φ f) ⊆ cthickening φ.rOut K := by
  refine closure_minimal ?_ isClosed_cthickening
  intro x hx
  have h1 := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (f := φ.normed volume) (g := f) hx
  obtain ⟨y, hy, z, hz, rfl⟩ := h1
  rw [φ.support_normed_eq] at hy
  have hz' : z ∈ K := by
    by_contra hzc
    exact hz (hf z hzc)
  rw [mem_ball, dist_zero_right] at hy
  refine mem_cthickening_of_dist_le _ z _ _ hz' ?_
  rw [dist_eq_norm]
  have : y + z - z = y := by abel
  rw [this]; exact hy.le

/-- **`H²` form of the Carleman estimate** from the smooth one on a thickening of `K`. -/
theorem tw_carleman_H2 {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) {K₀ : Set (E d)} (hK₀ : IsCompact K₀) {δ : ℝ}
    (hδ : 0 < δ) (τ C : ℝ)
    (hmain : ∀ w : E d → ℝ, ContDiff ℝ ∞ w → tsupport w ⊆ cthickening δ K₀ →
      τ ^ 3 * (∫ x, Real.exp (2 * τ * ψ x) * w x ^ 2) +
        τ * (∫ x, Real.exp (2 * τ * ψ x) * nsq (grad w x)) ≤
      C * ∫ x, Real.exp (2 * τ * ψ x) * Lop a w x ^ 2)
    (f : E d → ℝ) (h : Fin d → E d → ℝ) (g : Fin d → Fin d → E d → ℝ) (hd : H2Data f h g)
    (hs : ∀ x, x ∉ K₀ → f x = 0 ∧ (∀ k, h k x = 0) ∧ ∀ i k, g i k x = 0) :
    τ ^ 3 * (∫ x, Real.exp (2 * τ * ψ x) * f x ^ 2) +
      τ * (∫ x, Real.exp (2 * τ * ψ x) * ∑ k, h k x ^ 2) ≤
    C * ∫ x, Real.exp (2 * τ * ψ x) * Pjet a h g x ^ 2 := by
  set K := cthickening δ K₀ with hK
  have hKc : IsCompact K := hK₀.cthickening
  let φ : ℕ → ContDiffBump (0 : E d) := fun n => ⟨δ / (2 * (n + 2)), δ / (n + 2),
    by positivity, by
      have : (0:ℝ) < n + 2 := by positivity
      exact div_lt_div_of_pos_left hδ this (by linarith)⟩
  have hrle : ∀ n, (φ n).rOut ≤ δ := fun n => by
    show δ / ((n:ℝ) + 2) ≤ δ
    exact div_le_self hδ.le (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hrlim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    show Tendsto (fun n : ℕ => δ / ((n:ℝ) + 2)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hfl : LocallyIntegrable f volume := hd.memLp_f.locallyIntegrable (by norm_num)
  have hhl : ∀ k, LocallyIntegrable (h k) volume := fun k =>
    (hd.memLp_h k).locallyIntegrable (by norm_num)
  have hsm : ∀ n, ContDiff ℝ ∞ (mol (φ n) f) := fun n => contDiff_mol (φ n) hfl
  have hsupp : ∀ n, tsupport (mol (φ n) f) ⊆ K := fun n =>
    (tw_tsupport_mol_subset (φ n) (fun y hy => (hs y hy).1)).trans
      (cthickening_mono (hrle n) _)
  have hsuppH : ∀ n k, tsupport (mol (φ n) (h k)) ⊆ K := fun n k =>
    (tw_tsupport_mol_subset (φ n) (fun y hy => (hs y hy).2.1 k)).trans
      (cthickening_mono (hrle n) _)
  have hsuppG : ∀ n i k, tsupport (mol (φ n) (g i k)) ⊆ K := fun n i k =>
    (tw_tsupport_mol_subset (φ n) (fun y hy => (hs y hy).2.2 i k)).trans
      (cthickening_mono (hrle n) _)
  have hpd1 : ∀ n k, pd k (mol (φ n) f) = mol (φ n) (h k) := fun n k =>
    pd_mol (φ n) k (hd.first k) hfl
  have hpd2 : ∀ n i k, pd i (mol (φ n) (h k)) = mol (φ n) (g i k) := fun n i k =>
    pd_mol (φ n) i (hd.second i k) (hhl k)
  have key : ∀ n, τ ^ 3 * (∫ x, Real.exp (2 * τ * ψ x) * (mol (φ n) f x) ^ 2) +
      τ * (∫ x, Real.exp (2 * τ * ψ x) * ∑ k, (mol (φ n) (h k) x) ^ 2) ≤
      C * ∫ x, Real.exp (2 * τ * ψ x) *
        (Pjet a (fun k => mol (φ n) (h k)) (fun i k => mol (φ n) (g i k)) x) ^ 2 := by
    intro n
    have := hmain (mol (φ n) f) (hsm n) (hsupp n)
    simpa only [nsq, grad, hpd1, Lop_eq ha (hsm n), hpd2, Pjet] using this
  -- Compactness, memberships and vanishing.
  have hcs : ∀ (F : E d → ℝ), tsupport F ⊆ K → HasCompactSupport F := fun F hF =>
    IsCompact.of_isClosed_subset hKc (isClosed_tsupport _) hF
  have hvan : ∀ (F : E d → ℝ), tsupport F ⊆ K → ∀ x, x ∉ K → F x = 0 := fun F hF x hx =>
    image_eq_zero_of_notMem_tsupport (fun h' => hx (hF h'))
  have hmemF : ∀ n, MemLp (mol (φ n) f) 2 volume := fun n =>
    (hsm n).continuous.memLp_of_hasCompactSupport (hcs _ (hsupp n))
  have hmemH : ∀ n k, MemLp (mol (φ n) (h k)) 2 volume := fun n k =>
    (contDiff_mol (φ n) (hhl k)).continuous.memLp_of_hasCompactSupport (hcs _ (hsuppH n k))
  have hmemG : ∀ n i k, MemLp (mol (φ n) (g i k)) 2 volume := fun n i k =>
    (contDiff_mol (φ n) ((hd.memLp_g i k).locallyIntegrable (by norm_num))).continuous.memLp_of_hasCompactSupport
      (hcs _ (hsuppG n i k))
  have hvanF : ∀ n x, x ∉ K → mol (φ n) f x = 0 := fun n => hvan _ (hsupp n)
  have hvanH : ∀ n k x, x ∉ K → mol (φ n) (h k) x = 0 := fun n k => hvan _ (hsuppH n k)
  have hvanG : ∀ n i k x, x ∉ K → mol (φ n) (g i k) x = 0 := fun n i k => hvan _ (hsuppG n i k)
  have hsK : ∀ x, x ∉ K → f x = 0 ∧ (∀ k, h k x = 0) ∧ ∀ i k, g i k x = 0 := fun x hx =>
    hs x (fun hx' => hx (self_subset_cthickening _ hx'))
  -- L² convergence of the mollified jets.
  have hconvF : Tendsto (fun n => eLpNorm (mol (φ n) f - f) 2 volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num) hrlim hd.memLp_f
  have hconvH : ∀ k, Tendsto (fun n => eLpNorm (mol (φ n) (h k) - h k) 2 volume) atTop (𝓝 0) :=
    fun k => TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num) hrlim (hd.memLp_h k)
  have hconvG : ∀ i k, Tendsto (fun n => eLpNorm (mol (φ n) (g i k) - g i k) 2 volume) atTop (𝓝 0) :=
    fun i k => TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num) hrlim (hd.memLp_g i k)
  -- The weight.
  set Eτ : E d → ℝ := fun x => Real.exp (τ * ψ x) with hEτ
  have hφc : Continuous ψ := hψ.continuous
  have hEc : Continuous Eτ := by simp only [hEτ]; fun_prop
  have hexp : ∀ F : E d → ℝ, (fun x => Real.exp (2 * τ * ψ x) * F x ^ 2) =
      fun x => (Eτ x * F x) ^ 2 := fun F => by
    funext x
    simp only [hEτ]
    rw [show 2 * τ * ψ x = 2 * (τ * ψ x) by ring, exp_two_mul_mul_sq]
  have hEb : ∃ M, 0 ≤ M ∧ ∀ x ∈ K, |Eτ x| ≤ M := exists_bound_on hKc hEc
  have hmem0 : ∀ F : E d → ℝ, MemLp F 2 volume → (∀ x, x ∉ K → F x = 0) →
      MemLp (fun x => Eτ x * F x) 2 volume := fun F hF hFK => memLp_weight_mul hKc hEc hF hFK
  -- First term.
  have hA : Tendsto (fun n => ∫ x, Real.exp (2 * τ * ψ x) * (mol (φ n) f x) ^ 2) atTop
      (𝓝 (∫ x, Real.exp (2 * τ * ψ x) * f x ^ 2)) := by
    simp only [hexp]
    exact tendsto_integral_sq_of_eLpNorm (G := fun n x => Eτ x * mol (φ n) f x)
      (G₀ := fun x => Eτ x * f x) (fun n => hmem0 _ (hmemF n) (hvanF n))
      (hmem0 _ hd.memLp_f (fun x hx => (hsK x hx).1))
      (tendsto_eLpNorm_weight1 hEc hEb (fun n => (hmemF n).aestronglyMeasurable)
        hd.memLp_f.aestronglyMeasurable (hvanF) (fun x hx => (hsK x hx).1) hconvF)
  -- Second term.
  have hsumint : ∀ (F : Fin d → E d → ℝ), (∀ k, MemLp (fun x => Eτ x * F k x) 2 volume) →
      (∫ x, Real.exp (2 * τ * ψ x) * ∑ k, F k x ^ 2) =
        ∑ k, ∫ x, (Eτ x * F k x) ^ 2 := by
    intro F hF
    rw [← integral_finsetSum _ (fun k _ => (hF k).integrable_sq)]
    congr 1; funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrFun (hexp (F k)) x
  have hB : Tendsto (fun n => ∫ x, Real.exp (2 * τ * ψ x) *
      ∑ k, (mol (φ n) (h k) x) ^ 2) atTop
      (𝓝 (∫ x, Real.exp (2 * τ * ψ x) * ∑ k, h k x ^ 2)) := by
    simp only [hsumint (fun k => mol (φ _) (h k)) (fun k => hmem0 _ (hmemH _ k) (hvanH _ k)),
      hsumint h (fun k => hmem0 _ (hd.memLp_h k) (fun x hx => (hsK x hx).2.1 k))]
    refine tendsto_finsetSum _ fun k _ => ?_
    exact tendsto_integral_sq_of_eLpNorm (G := fun n x => Eτ x * mol (φ n) (h k) x)
      (G₀ := fun x => Eτ x * h k x) (fun n => hmem0 _ (hmemH n k) (hvanH n k))
      (hmem0 _ (hd.memLp_h k) (fun x hx => (hsK x hx).2.1 k))
      (tendsto_eLpNorm_weight1 hEc hEb (fun n => (hmemH n k).aestronglyMeasurable)
        (hd.memLp_h k).aestronglyMeasurable (fun n => hvanH n k) (fun x hx => (hsK x hx).2.1 k)
        (hconvH k))
  -- Third term.
  have hβc : ∀ k, Continuous (fun x => ∑ i, pd i (a i k) x) := fun k => by
    have : ∀ i, ContDiff ℝ ∞ (pd i (a i k)) := fun i => contDiff_pd (ha i k)
    fun_prop
  have hRn : ∀ n x, Eτ x * Pjet a (fun k => mol (φ n) (h k)) (fun i k => mol (φ n) (g i k)) x =
      ∑ j : Fin d × Fin d, (Eτ x * a j.1 j.2 x) * mol (φ n) (g j.1 j.2) x +
        ∑ k : Fin d, (Eτ x * ∑ i, pd i (a i k) x) * mol (φ n) (h k) x := by
    intro n x
    simp only [Pjet, mul_add, Fintype.sum_prod_type]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  have hR0 : ∀ x, Eτ x * Pjet a h g x =
      ∑ j : Fin d × Fin d, (Eτ x * a j.1 j.2 x) * g j.1 j.2 x +
        ∑ k : Fin d, (Eτ x * ∑ i, pd i (a i k) x) * h k x := by
    intro x
    simp only [Pjet, mul_add, Fintype.sum_prod_type]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  have hWa : ∀ j : Fin d × Fin d, Continuous (fun x => Eτ x * a j.1 j.2 x) := fun j =>
    hEc.mul (ha _ _).continuous
  have hWβ : ∀ k, Continuous (fun x => Eτ x * ∑ i, pd i (a i k) x) := fun k => hEc.mul (hβc k)
  have hLpG : ∀ n, MemLp (fun x => Eτ x * Pjet a (fun k => mol (φ n) (h k))
      (fun i k => mol (φ n) (g i k)) x) 2 volume := by
    intro n
    simp only [hRn]
    refine (memLp_finsetSum _ fun j _ => memLp_weight_mul hKc (hWa j) (hmemG n _ _)
      (hvanG n _ _)).add (memLp_finsetSum _ fun k _ => memLp_weight_mul hKc (hWβ k) (hmemH n k)
      (hvanH n k))
  have hLpG0 : MemLp (fun x => Eτ x * Pjet a h g x) 2 volume := by
    simp only [hR0]
    refine (memLp_finsetSum _ fun j _ => memLp_weight_mul hKc (hWa j) (hd.memLp_g _ _)
      (fun x hx => (hsK x hx).2.2 _ _)).add (memLp_finsetSum _ fun k _ =>
      memLp_weight_mul hKc (hWβ k) (hd.memLp_h k) (fun x hx => (hsK x hx).2.1 k))
  have hRlim : Tendsto (fun n => eLpNorm ((fun x => Eτ x * Pjet a (fun k => mol (φ n) (h k))
      (fun i k => mol (φ n) (g i k)) x) - fun x => Eτ x * Pjet a h g x) 2 volume) atTop (𝓝 0) := by
    have h1 := tendsto_eLpNorm_weighted (K := K) (fun j : Fin d × Fin d => fun x => Eτ x * a j.1 j.2 x)
      hWa (fun j => exists_bound_on hKc (hWa j))
      (fun n j => mol (φ n) (g j.1 j.2)) (fun j => g j.1 j.2)
      (fun n j => (hmemG n _ _).aestronglyMeasurable) (fun j => (hd.memLp_g _ _).aestronglyMeasurable)
      (fun n j => hvanG n _ _) (fun j x hx => (hsK x hx).2.2 _ _) (fun j => hconvG _ _)
    have h2 := tendsto_eLpNorm_weighted (K := K) (fun k : Fin d => fun x => Eτ x * ∑ i, pd i (a i k) x)
      hWβ (fun k => exists_bound_on hKc (hWβ k))
      (fun n k => mol (φ n) (h k)) (fun k => h k)
      (fun n k => (hmemH n k).aestronglyMeasurable) (fun k => (hd.memLp_h k).aestronglyMeasurable)
      (fun n k => hvanH n k) (fun k x hx => (hsK x hx).2.1 k) (fun k => hconvH k)
    have h3 : Tendsto (fun n => eLpNorm (fun x => ∑ j : Fin d × Fin d, (Eτ x * a j.1 j.2 x) *
          mol (φ n) (g j.1 j.2) x - ∑ j : Fin d × Fin d, (Eτ x * a j.1 j.2 x) * g j.1 j.2 x) 2 volume +
        eLpNorm (fun x => ∑ k : Fin d, (Eτ x * ∑ i, pd i (a i k) x) * mol (φ n) (h k) x -
          ∑ k : Fin d, (Eτ x * ∑ i, pd i (a i k) x) * h k x) 2 volume) atTop (𝓝 (0 + 0)) :=
      h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun n => zero_le)
      (fun n => ?_)
    have hadd := eLpNorm_add_le (μ := volume) (p := 2)
      (f := fun x => ∑ j : Fin d × Fin d, (Eτ x * a j.1 j.2 x) *
        mol (φ n) (g j.1 j.2) x - ∑ j : Fin d × Fin d, (Eτ x * a j.1 j.2 x) * g j.1 j.2 x)
      (g := fun x => ∑ k : Fin d, (Eτ x * ∑ i, pd i (a i k) x) * mol (φ n) (h k) x -
          ∑ k : Fin d, (Eτ x * ∑ i, pd i (a i k) x) * h k x) (by norm_num)
    refine le_trans (le_of_eq ?_) hadd
    congr 1
    funext x
    simp only [hRn, hR0, Pi.sub_apply, Pi.add_apply]
    ring
  have hR : Tendsto (fun n => ∫ x, Real.exp (2 * τ * ψ x) *
      (Pjet a (fun k => mol (φ n) (h k)) (fun i k => mol (φ n) (g i k)) x) ^ 2) atTop
      (𝓝 (∫ x, Real.exp (2 * τ * ψ x) * Pjet a h g x ^ 2)) := by
    simp only [hexp]
    exact tendsto_integral_sq_of_eLpNorm hLpG hLpG0 hRlim
  exact le_of_tendsto_of_tendsto' (((hA.const_mul (τ ^ 3)).add (hB.const_mul τ)))
    (hR.const_mul C) key


end LocalCalderon.Carleman
