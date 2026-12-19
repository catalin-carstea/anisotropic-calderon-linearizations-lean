module

public import Proof.LocalCalderon.CollarD1Radius
public import Proof.LocalCalderon.CollarCurvInv
import Mathlib

/-! # D1 construction: calculus tools (slices of jointly smooth maps, perturbation of
quadratic forms, inverse matrices, near-identity maps) -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology Metric
open scoped ContDiff Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false

section general
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function smooth on an open set, multiplied by a cutoff supported there, is smooth. -/
theorem contDiff_smul_of_tsupport {k : ℕ∞ω} {φ : X → ℝ} {f : X → F} {O : Set X}
    (hO : IsOpen O) (hf : ContDiffOn ℝ k f O) (hφ : ContDiff ℝ k φ) (hs : tsupport φ ⊆ O) :
    ContDiff ℝ k (fun x => φ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ O
  · exact hφ.contDiffAt.smul (hf.contDiffAt (hO.mem_nhds hx))
  · have h : x ∉ tsupport φ := fun h => hx (hs h)
    rw [notMem_tsupport_iff_eventuallyEq] at h
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    simp [hy]

/-- Near a point of an open set of smoothness, a function agrees with a globally smooth one. -/
theorem exists_contDiff_eventuallyEq [HasContDiffBump X] {f : X → F} {O : Set X}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) {x : X} (hx : x ∈ O) :
    ∃ f' : X → F, ContDiff ℝ ∞ f' ∧ f' =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO x hx
  let φ : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => φ y • f y, contDiff_smul_of_tsupport hO hf φ.contDiff ?_, ?_⟩
  · rw [φ.tsupport_eq]
    exact (closedBall_subset_ball (by show r / 2 < r; linarith)).trans hball
  · filter_upwards [Metric.ball_mem_nhds x (show 0 < r / 4 by positivity)] with y hy
    rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]

theorem hasFDerivAt_slice {f : X × ℝ → F} {x : X} {lam : ℝ} {L : X × ℝ →L[ℝ] F}
    (hf : HasFDerivAt f L (x, lam)) :
    HasFDerivAt (fun z => f (z, lam)) (L.comp (ContinuousLinearMap.inl ℝ X ℝ)) x :=
  hf.comp x (hasFDerivAt_prodMk_left x lam)

theorem fderiv_slice {f : X × ℝ → F} {x : X} {lam : ℝ} (hf : DifferentiableAt ℝ f (x, lam)) :
    fderiv ℝ (fun z => f (z, lam)) x = (fderiv ℝ f (x, lam)).comp (ContinuousLinearMap.inl ℝ X ℝ) :=
  (hasFDerivAt_slice hf.hasFDerivAt).fderiv

theorem fderiv_slice_apply {f : X × ℝ → F} {x : X} {lam : ℝ} (hf : DifferentiableAt ℝ f (x, lam))
    (u : X) : fderiv ℝ (fun z => f (z, lam)) x u = fderiv ℝ f (x, lam) (u, 0) := by
  rw [fderiv_slice hf]; rfl

theorem fderiv_fderiv_slice {f : X × ℝ → F} {x : X} {lam : ℝ} (hf : ContDiffAt ℝ 2 f (x, lam))
    (u v : X) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => f (w, lam)) z u) x v =
      fderiv ℝ (fderiv ℝ f) (x, lam) (v, 0) (u, 0) := by
  have hev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f (z, lam) := by
    have h1 : ∀ᶠ q in 𝓝 (x, lam), DifferentiableAt ℝ f q :=
      (hf.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
    exact (continuous_id.prodMk continuous_const).continuousAt.eventually h1
  have heq : (fun z => fderiv ℝ (fun w => f (w, lam)) z u) =ᶠ[𝓝 x]
      fun z => fderiv ℝ f (z, lam) (u, 0) := by
    filter_upwards [hev] with z hz
    exact fderiv_slice_apply hz u
  rw [heq.fderiv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (x, lam) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasFDerivAt (fun z => fderiv ℝ f (z, lam))
      ((fderiv ℝ (fderiv ℝ f) (x, lam)).comp (ContinuousLinearMap.inl ℝ X ℝ)) x :=
    hasFDerivAt_slice hd.hasFDerivAt
  have h3 := (h2.clm_apply (hasFDerivAt_const ((u, 0) : X × ℝ) x)).fderiv
  rw [h3]
  simp

theorem norm_iteratedFDeriv_slice_le [HasContDiffBump (X × ℝ)] {f : X × ℝ → F}
    {O : Set (X × ℝ)} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) {x : X} {lam : ℝ}
    (hx : (x, lam) ∈ O) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => f (z, lam)) x‖ ≤ ‖iteratedFDeriv ℝ k f (x, lam)‖ := by
  obtain ⟨f', hf', heq⟩ := exists_contDiff_eventuallyEq hO hf hx
  have h1 : (fun z => f' (z, lam)) =ᶠ[𝓝 x] fun z => f (z, lam) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually heq
  rw [← (h1.iteratedFDeriv ℝ k).eq_of_nhds, ← (heq.iteratedFDeriv ℝ k).eq_of_nhds]
  have h2 : (fun z => f' (z, lam)) =
      (fun q : X × ℝ => f' (q + ((0 : X), lam))) ∘ ContinuousLinearMap.inl ℝ X ℝ := by
    funext z; simp
  have hcd : ContDiff ℝ ∞ (fun q : X × ℝ => f' (q + ((0 : X), lam))) :=
    hf'.comp (contDiff_id.add contDiff_const)
  rw [h2, ContinuousLinearMap.iteratedFDeriv_comp_right (f := fun q : X × ℝ => f' (q + ((0 : X), lam)))
    _ hcd _ (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right (f := f')]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have : ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℝ X ℝ‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ X ℝ)
  simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] at *
  exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (by simp)

/-- Uniform bound of all derivatives on a compact subset of an open set of smoothness. -/
theorem exists_bound_iteratedFDeriv {f : X → F} {O K : Set X} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hK : IsCompact K) (hKO : K ⊆ O) (k : ℕ) :
    ∃ C, ∀ q ∈ K, ‖iteratedFDeriv ℝ k f q‖ ≤ C := by
  have hc : ContinuousOn (iteratedFDeriv ℝ k f) O := by
    have := hf.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      hO.uniqueDiffOn
    exact this.congr fun y hy => (iteratedFDerivWithin_of_isOpen k hO hy).symm
  exact hK.exists_bound_of_continuousOn (hc.mono hKO)

/-- Near-identity maps: mean value form. -/
theorem norm_sub_sub_le {f : X → X} {s : Set X} {c : ℝ}
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ s, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ X‖ ≤ c) (hs : Convex ℝ s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : ‖f y - f x - (y - x)‖ ≤ c * ‖y - x‖ := by
  have hd' : ∀ z ∈ s, DifferentiableAt ℝ (fun w => f w - w) z := fun z hz =>
    (hd z hz).sub differentiableAt_id
  have hb' : ∀ z ∈ s, ‖fderiv ℝ (fun w => f w - w) z‖ ≤ c := by
    intro z hz
    have h := ((hd z hz).hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
    have h' : fderiv ℝ (fun w => f w - w) z = fderiv ℝ f z - ContinuousLinearMap.id ℝ X := h
    rw [h']
    exact hb z hz
  have := hs.norm_image_sub_le_of_norm_fderiv_le hd' hb' hx hy
  have e : f y - f x - (y - x) = (f y - y) - (f x - x) := by abel
  rw [e]; exact this

end general

/-- Perturbation of a negative definite quadratic form. -/
theorem quad_eventually {n : ℕ} {X : Type*} [TopologicalSpace X] {Q : X → Fin n → Fin n → ℝ}
    {x₀ : X} (hQ : ∀ i j, ContinuousAt (fun x => Q x i j) x₀) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ v : Fin n → ℝ, ∑ i, ∑ j, Q x₀ i j * v i * v j ≤ -c * ∑ i, v i ^ 2) :
    ∀ᶠ x in 𝓝 x₀, ∀ v : Fin n → ℝ,
      ∑ i, ∑ j, Q x i j * v i * v j ≤ -(c / 2) * ∑ i, v i ^ 2 := by
  set η : ℝ := c / (2 * (n + 1)) with hη
  have hηpos : 0 < η := by positivity
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ i j, |Q x i j - Q x₀ i j| < η := by
    simp only [Filter.eventually_all]
    intro i j
    have := (hQ i j).eventually (Metric.ball_mem_nhds (Q x₀ i j) hηpos)
    filter_upwards [this] with x hx
    simpa [Real.dist_eq] using hx
  filter_upwards [hev] with x hx v
  have hsplit : ∑ i, ∑ j, Q x i j * v i * v j = ∑ i, ∑ j, Q x₀ i j * v i * v j +
      ∑ i, ∑ j, (Q x i j - Q x₀ i j) * v i * v j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hbound : ∑ i, ∑ j, (Q x i j - Q x₀ i j) * v i * v j ≤ η * (∑ i, |v i|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := hx i j
    calc (Q x i j - Q x₀ i j) * v i * v j ≤ |(Q x i j - Q x₀ i j) * v i * v j| := le_abs_self _
      _ = |Q x i j - Q x₀ i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ η * (|v i| * |v j|) := by
          exact mul_le_mul_of_nonneg_right h1.le (by positivity)
  have hcs : (∑ i, |v i|) ^ 2 ≤ (n : ℝ) * ∑ i, v i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |v i|)
    simpa [sq_abs] using this
  have hS : 0 ≤ ∑ i, v i ^ 2 := by positivity
  have h3 : η * (∑ i, |v i|) ^ 2 ≤ (c / 2) * ∑ i, v i ^ 2 := by
    calc η * (∑ i, |v i|) ^ 2 ≤ η * ((n : ℝ) * ∑ i, v i ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hηpos.le
      _ ≤ (c / 2) * ∑ i, v i ^ 2 := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hS
          rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have := h0 v
  linarith

/-! ## Smoothness of inverse matrices -/

section inv
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ∞ω} {n : ℕ}

theorem contDiffOn_det {M : X → Matrix (Fin n) (Fin n) ℝ} {s : Set X}
    (hM : ∀ i j, ContDiffOn ℝ k (fun z => M z i j) s) :
    ContDiffOn ℝ k (fun z => (M z).det) s := by
  simp_rw [Matrix.det_apply]
  refine ContDiffOn.sum fun σ _ => ?_
  have : ContDiffOn ℝ k (fun z => ∏ i, M z (σ i) i) s := contDiffOn_prod fun i _ => hM _ _
  simpa [Units.smul_def] using this.const_smul ((Equiv.Perm.sign σ : ℤ) : ℝ)

theorem contDiffOn_adjugate {M : X → Matrix (Fin n) (Fin n) ℝ} {s : Set X}
    (hM : ∀ i j, ContDiffOn ℝ k (fun z => M z i j) s) (i j : Fin n) :
    ContDiffOn ℝ k (fun z => (M z).adjugate i j) s := by
  simp_rw [Matrix.adjugate_apply]
  refine contDiffOn_det fun a b => ?_
  simp only [Matrix.updateRow_apply]
  by_cases h : a = j
  · simp only [h, ite_true]; exact contDiffOn_const
  · simpa [h] using hM a b

theorem contDiffOn_inv_entry {M : X → Matrix (Fin n) (Fin n) ℝ} {s : Set X}
    (hM : ∀ i j, ContDiffOn ℝ k (fun z => M z i j) s) (hdet : ∀ z ∈ s, (M z).det ≠ 0)
    (l m : Fin n) : ContDiffOn ℝ k (fun z => (M z)⁻¹ l m) s := by
  have h1 : (fun z => (M z)⁻¹ l m) = fun z => (M z).det⁻¹ * (M z).adjugate l m := by
    funext z
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv']
  rw [h1]
  exact ((contDiffOn_det hM).inv hdet).mul (contDiffOn_adjugate hM l m)

end inv

end LocalCalderon.Thm21.Geom.Construct
