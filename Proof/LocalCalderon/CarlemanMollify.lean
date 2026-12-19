module

public import Proof.LocalCalderon.CarlemanGain
public import Proof.LocalCalderon.L2Tools
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import Mathlib

/-! Mollification of `H²` functions of compact support and the Carleman estimate for them.

Functions are real valued; the first and second weak derivatives are recorded through their
coordinate components `h k = ∂ₖ f`, `g i k = ∂ᵢ∂ₖ f`. -/

@[expose] public section

noncomputable section
open MeasureTheory Metric Filter Topology
open scoped ContDiff Convolution ENNReal

namespace LocalCalderon.Carleman

variable {d : ℕ}

/-- Mollification of a function by a normalized bump. -/
def mol (φ : ContDiffBump (0 : E d)) (f : E d → ℝ) : E d → ℝ :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem contDiff_mol (φ : ContDiffBump (0 : E d)) {f : E d → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mol φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf

theorem tsupport_mol_subset (φ : ContDiffBump (0 : E d)) {f : E d → ℝ} {c : E d} {r₀ : ℝ}
    (hf : ∀ y, y ∉ closedBall c r₀ → f y = 0) :
    tsupport (mol φ f) ⊆ closedBall c (r₀ + φ.rOut) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro x hx
  have h1 := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (f := φ.normed volume) (g := f) hx
  obtain ⟨y, hy, z, hz, rfl⟩ := h1
  rw [φ.support_normed_eq] at hy
  have hz' : z ∈ closedBall c r₀ := by
    by_contra hzc
    exact hz (hf z hzc)
  rw [mem_closedBall, dist_eq_norm] at hz' ⊢
  rw [mem_ball, dist_zero_right] at hy
  calc ‖y + z - c‖ = ‖y + (z - c)‖ := by congr 1; abel
    _ ≤ ‖y‖ + ‖z - c‖ := norm_add_le _ _
    _ ≤ φ.rOut + r₀ := add_le_add hy.le hz'
    _ = r₀ + φ.rOut := add_comm _ _


theorem pd_mol (φ : ContDiffBump (0 : E d)) {f f' : E d → ℝ} (k : Fin d)
    (hf : TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens (E d)) f f' (axis k))
    (hloc : LocallyIntegrable f volume) :
    pd k (mol φ f) = mol φ f' := by
  funext x
  have h1 := hf.lineDeriv_convolution_right hloc (φ.normed volume) φ.contDiff_normed
    φ.hasCompactSupport_normed x (fun y _ => trivial)
  rw [convolution_flip, convolution_flip] at h1
  have hd : DifferentiableAt ℝ (mol φ f) x :=
    ((contDiff_mol φ hloc).differentiable (by simp)) x
  have h2 := hd.lineDeriv_eq_fderiv (v := axis k)
  show fderiv ℝ (mol φ f) x (axis k) = _
  rw [← h2]
  exact h1

/-- Expansion of the divergence-form operator on a smooth function. -/
theorem Lop_eq {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    {w : E d → ℝ} (hw : ContDiff ℝ ∞ w) (x : E d) :
    Lop a w x = ∑ i, ∑ k, a i k x * pd i (pd k w) x +
      ∑ k, (∑ i, pd i (a i k) x) * pd k w x := by
  have hpw : ∀ k, ContDiff ℝ ∞ (pd k w) := fun k => contDiff_pd hw
  unfold Lop
  have h1 : ∀ i, pd i (fun z => ∑ k, a i k z * pd k w z) x =
      ∑ k, (pd i (a i k) x * pd k w x + a i k x * pd i (pd k w) x) := by
    intro i
    rw [pd_sum (fun k => (ha i k).mul (hpw k))]
    exact Finset.sum_congr rfl fun k _ => pd_mul (ha i k) (hpw k) x
  simp_rw [h1, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]


theorem exists_bound_on {K : Set (E d)} (hK : IsCompact K) {W : E d → ℝ} (hW : Continuous W) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ K, |W x| ≤ M := by
  obtain ⟨C, hC⟩ := exists_upper_of_compact hK hW.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩

theorem memLp_weight_mul {K : Set (E d)} (hK : IsCompact K) {W F : E d → ℝ}
    (hW : Continuous W) (hF : MemLp F 2 volume) (hFK : ∀ x ∉ K, F x = 0) :
    MemLp (fun x => W x * F x) 2 volume := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_on hK hW
  refine hF.of_le_mul (c := M) (hW.aestronglyMeasurable.mul hF.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using hM x hx) (norm_nonneg _)
  · simp [hFK x hx]

theorem tendsto_eLpNorm_weighted {ι : Type*} [Fintype ι] {K : Set (E d)}
    (W : ι → E d → ℝ) (hW : ∀ j, Continuous (W j))
    (hWb : ∀ j, ∃ M, 0 ≤ M ∧ ∀ x ∈ K, |W j x| ≤ M)
    (F : ℕ → ι → E d → ℝ) (F₀ : ι → E d → ℝ)
    (hFm : ∀ n j, AEStronglyMeasurable (F n j) volume)
    (hF₀m : ∀ j, AEStronglyMeasurable (F₀ j) volume)
    (hFK : ∀ n j x, x ∉ K → F n j x = 0) (hF₀K : ∀ j x, x ∉ K → F₀ j x = 0)
    (hlim : ∀ j, Tendsto (fun n => eLpNorm (F n j - F₀ j) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => ∑ j, W j x * F n j x - ∑ j, W j x * F₀ j x) 2 volume)
      atTop (𝓝 0) := by
  choose M hM0 hMb using hWb
  have hbound : ∀ n, eLpNorm (fun x => ∑ j, W j x * F n j x - ∑ j, W j x * F₀ j x) 2 volume ≤
      ∑ j, ENNReal.ofReal (M j) * eLpNorm (F n j - F₀ j) 2 volume := by
    intro n
    have e : (fun x => ∑ j, W j x * F n j x - ∑ j, W j x * F₀ j x) =
        ∑ j, (fun x => W j x * (F n j x - F₀ j x)) := by
      funext x
      simp [Finset.sum_apply, ← Finset.sum_sub_distrib, mul_sub]
    rw [e]
    refine (eLpNorm_sum_le (s := Finset.univ) (p := 2) (by norm_num)).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    exact eLpNorm_weight_le (hM0 j) (hW j).aestronglyMeasurable ((hFm n j).sub (hF₀m j))
      (hMb j) (fun x hx => by simp [hFK n j x hx, hF₀K j x hx]) |>.trans (by simp [Pi.sub_apply])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => zero_le) hbound
  have : Tendsto (fun n => ∑ j, ENNReal.ofReal (M j) * eLpNorm (F n j - F₀ j) 2 volume) atTop
      (𝓝 (∑ j, ENNReal.ofReal (M j) * 0)) :=
    tendsto_finsetSum _ fun j _ => ENNReal.Tendsto.const_mul (hlim j) (Or.inr ENNReal.ofReal_ne_top)
  simpa using this


theorem tendsto_eLpNorm_weight1 {K : Set (E d)} {W : E d → ℝ} (hW : Continuous W)
    (hWb : ∃ M, 0 ≤ M ∧ ∀ x ∈ K, |W x| ≤ M)
    {F : ℕ → E d → ℝ} {F₀ : E d → ℝ}
    (hFm : ∀ n, AEStronglyMeasurable (F n) volume) (hF₀m : AEStronglyMeasurable F₀ volume)
    (hFK : ∀ n x, x ∉ K → F n x = 0) (hF₀K : ∀ x, x ∉ K → F₀ x = 0)
    (hlim : Tendsto (fun n => eLpNorm (F n - F₀) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => W x * F n x - W x * F₀ x) 2 volume) atTop (𝓝 0) := by
  obtain ⟨M, hM0, hMb⟩ := hWb
  have hup : Tendsto (fun n => ENNReal.ofReal M * eLpNorm (F n - F₀) 2 volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => zero_le)
    (fun n => ?_)
  · have e : (fun x => W x * F n x - W x * F₀ x) = fun x => W x * (F n x - F₀ x) := by
      funext x; ring
    rw [e]
    exact eLpNorm_weight_le hM0 hW.aestronglyMeasurable ((hFm n).sub hF₀m) hMb
      (fun x hx => by simp [hFK n x hx, hF₀K x hx])

theorem exp_two_mul_mul_sq (y F : ℝ) : Real.exp (2 * y) * F ^ 2 = (Real.exp y * F) ^ 2 := by
  rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf

/-- Coordinate data of a real `H²(ℝᵈ)` function: its first and second weak derivatives. -/
structure H2Data (f : E d → ℝ) (h : Fin d → E d → ℝ) (g : Fin d → Fin d → E d → ℝ) : Prop where
  first : ∀ k, TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens (E d)) f (h k) (axis k)
  second : ∀ i k, TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens (E d)) (h k)
    (g i k) (axis i)
  memLp_f : MemLp f 2 volume
  memLp_h : ∀ k, MemLp (h k) 2 volume
  memLp_g : ∀ i k, MemLp (g i k) 2 volume

/-- The operator `div(a ∇·)` applied to second-order coordinate data. -/
def Pjet (a : Fin d → Fin d → E d → ℝ) (h : Fin d → E d → ℝ) (g : Fin d → Fin d → E d → ℝ)
    (x : E d) : ℝ :=
  ∑ i, ∑ k, a i k x * g i k x + ∑ k, (∑ i, pd i (a i k) x) * h k x


/-- **Carleman estimate for compactly supported `H²` functions.** -/
theorem carleman_H2 {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    (hsymm : ∀ i k, a i k = a k i)
    (hquad_pos : ∀ x (ξ : Fin d → ℝ), ξ ≠ 0 → 0 < quad a x ξ)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : E d) {r : ℝ}
    (hr : 0 < r) (hgrad : ∀ x ∈ closedBall c r, fderiv ℝ ψ x ≠ 0) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ τ₀ C : ℝ, 0 < C ∧ ∀ τ ≥ τ₀,
      ∀ (f : E d → ℝ) (h : Fin d → E d → ℝ) (g : Fin d → Fin d → E d → ℝ), H2Data f h g →
      ∀ r₀, r₀ < r →
      (∀ x, x ∉ closedBall c r₀ → f x = 0 ∧ (∀ k, h k x = 0) ∧ ∀ i k, g i k x = 0) →
      τ ^ 3 * (∫ x, Real.exp (2 * τ * phi ψ lam x) * f x ^ 2) +
        τ * (∫ x, Real.exp (2 * τ * phi ψ lam x) * ∑ k, h k x ^ 2) ≤
      C * ∫ x, Real.exp (2 * τ * phi ψ lam x) * Pjet a h g x ^ 2 := by
  obtain ⟨lam, hlam, τ₀, C, hC, hmain⟩ := carleman_gain ha hsymm hquad_pos hψ c hr hgrad
  refine ⟨lam, hlam, τ₀, C, hC, ?_⟩
  intro τ hτ f h g hd r₀ hr₀ hs
  have hε : 0 < r - r₀ := by linarith
  set K := closedBall c r with hK
  have hKc : IsCompact K := isCompact_closedBall c r
  let φ : ℕ → ContDiffBump (0 : E d) := fun n => ⟨(r - r₀) / (2 * (n + 2)), (r - r₀) / (n + 2),
    by positivity, by
      have : (0:ℝ) < n + 2 := by positivity
      exact div_lt_div_of_pos_left hε this (by linarith)⟩
  have hrle : ∀ n, (φ n).rOut ≤ r - r₀ := fun n => by
    show (r - r₀) / ((n:ℝ) + 2) ≤ r - r₀
    exact div_le_self hε.le (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hrlim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    show Tendsto (fun n : ℕ => (r - r₀) / ((n:ℝ) + 2)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  -- local integrability and smoothness
  have hfl : LocallyIntegrable f volume := hd.memLp_f.locallyIntegrable (by norm_num)
  have hhl : ∀ k, LocallyIntegrable (h k) volume := fun k =>
    (hd.memLp_h k).locallyIntegrable (by norm_num)
  have hsm : ∀ n, ContDiff ℝ ∞ (mol (φ n) f) := fun n => contDiff_mol (φ n) hfl
  have hsupp : ∀ n, tsupport (mol (φ n) f) ⊆ K := fun n =>
    (tsupport_mol_subset (φ n) (fun y hy => (hs y hy).1)).trans
      (closedBall_subset_closedBall (by linarith [hrle n]))
  have hsuppH : ∀ n k, tsupport (mol (φ n) (h k)) ⊆ K := fun n k =>
    (tsupport_mol_subset (φ n) (fun y hy => (hs y hy).2.1 k)).trans
      (closedBall_subset_closedBall (by linarith [hrle n]))
  have hsuppG : ∀ n i k, tsupport (mol (φ n) (g i k)) ⊆ K := fun n i k =>
    (tsupport_mol_subset (φ n) (fun y hy => (hs y hy).2.2 i k)).trans
      (closedBall_subset_closedBall (by linarith [hrle n]))
  have hpd1 : ∀ n k, pd k (mol (φ n) f) = mol (φ n) (h k) := fun n k =>
    pd_mol (φ n) k (hd.first k) hfl
  have hpd2 : ∀ n i k, pd i (mol (φ n) (h k)) = mol (φ n) (g i k) := fun n i k =>
    pd_mol (φ n) i (hd.second i k) (hhl k)
  have key : ∀ n, τ ^ 3 * (∫ x, Real.exp (2 * τ * phi ψ lam x) * (mol (φ n) f x) ^ 2) +
      τ * (∫ x, Real.exp (2 * τ * phi ψ lam x) * ∑ k, (mol (φ n) (h k) x) ^ 2) ≤
      C * ∫ x, Real.exp (2 * τ * phi ψ lam x) *
        (Pjet a (fun k => mol (φ n) (h k)) (fun i k => mol (φ n) (g i k)) x) ^ 2 := by
    intro n
    have := hmain τ hτ (mol (φ n) f) (hsm n) (hsupp n)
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
    hs x (fun hx' => hx (closedBall_subset_closedBall hr₀.le hx'))
  -- L² convergence of the mollified jets.
  have hconvF : Tendsto (fun n => eLpNorm (mol (φ n) f - f) 2 volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num) hrlim hd.memLp_f
  have hconvH : ∀ k, Tendsto (fun n => eLpNorm (mol (φ n) (h k) - h k) 2 volume) atTop (𝓝 0) :=
    fun k => TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num) hrlim (hd.memLp_h k)
  have hconvG : ∀ i k, Tendsto (fun n => eLpNorm (mol (φ n) (g i k) - g i k) 2 volume) atTop (𝓝 0) :=
    fun i k => TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num) hrlim (hd.memLp_g i k)
  -- The weight.
  set Eτ : E d → ℝ := fun x => Real.exp (τ * phi ψ lam x) with hEτ
  have hφc : Continuous (phi ψ lam) := (contDiff_phi hψ lam).continuous
  have hEc : Continuous Eτ := by simp only [hEτ]; fun_prop
  have hexp : ∀ F : E d → ℝ, (fun x => Real.exp (2 * τ * phi ψ lam x) * F x ^ 2) =
      fun x => (Eτ x * F x) ^ 2 := fun F => by
    funext x
    simp only [hEτ]
    rw [show 2 * τ * phi ψ lam x = 2 * (τ * phi ψ lam x) by ring, exp_two_mul_mul_sq]
  have hEb : ∃ M, 0 ≤ M ∧ ∀ x ∈ K, |Eτ x| ≤ M := exists_bound_on hKc hEc
  have hmem0 : ∀ F : E d → ℝ, MemLp F 2 volume → (∀ x, x ∉ K → F x = 0) →
      MemLp (fun x => Eτ x * F x) 2 volume := fun F hF hFK => memLp_weight_mul hKc hEc hF hFK
  -- First term.
  have hA : Tendsto (fun n => ∫ x, Real.exp (2 * τ * phi ψ lam x) * (mol (φ n) f x) ^ 2) atTop
      (𝓝 (∫ x, Real.exp (2 * τ * phi ψ lam x) * f x ^ 2)) := by
    simp only [hexp]
    exact tendsto_integral_sq_of_eLpNorm (G := fun n x => Eτ x * mol (φ n) f x)
      (G₀ := fun x => Eτ x * f x) (fun n => hmem0 _ (hmemF n) (hvanF n))
      (hmem0 _ hd.memLp_f (fun x hx => (hsK x hx).1))
      (tendsto_eLpNorm_weight1 hEc hEb (fun n => (hmemF n).aestronglyMeasurable)
        hd.memLp_f.aestronglyMeasurable (hvanF) (fun x hx => (hsK x hx).1) hconvF)
  -- Second term.
  have hsumint : ∀ (F : Fin d → E d → ℝ), (∀ k, MemLp (fun x => Eτ x * F k x) 2 volume) →
      (∫ x, Real.exp (2 * τ * phi ψ lam x) * ∑ k, F k x ^ 2) =
        ∑ k, ∫ x, (Eτ x * F k x) ^ 2 := by
    intro F hF
    rw [← integral_finsetSum _ (fun k _ => (hF k).integrable_sq)]
    congr 1; funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrFun (hexp (F k)) x
  have hB : Tendsto (fun n => ∫ x, Real.exp (2 * τ * phi ψ lam x) *
      ∑ k, (mol (φ n) (h k) x) ^ 2) atTop
      (𝓝 (∫ x, Real.exp (2 * τ * phi ψ lam x) * ∑ k, h k x ^ 2)) := by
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
  have hR : Tendsto (fun n => ∫ x, Real.exp (2 * τ * phi ψ lam x) *
      (Pjet a (fun k => mol (φ n) (h k)) (fun i k => mol (φ n) (g i k)) x) ^ 2) atTop
      (𝓝 (∫ x, Real.exp (2 * τ * phi ψ lam x) * Pjet a h g x ^ 2)) := by
    simp only [hexp]
    exact tendsto_integral_sq_of_eLpNorm hLpG hLpG0 hRlim
  exact le_of_tendsto_of_tendsto' (((hA.const_mul (τ ^ 3)).add (hB.const_mul τ)))
    (hR.const_mul C) key

end LocalCalderon.Carleman
