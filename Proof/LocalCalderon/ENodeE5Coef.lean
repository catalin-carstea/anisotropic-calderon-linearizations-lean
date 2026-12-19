module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ENodeE5Lin
import Mathlib

/-! # E5: measurable jet-interpolation coefficients (pseudo-inverse route) -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 Set Filter MeasureTheory Matrix
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem e5_norm_axis (i : Fin n) : ‖(axis i : E n)‖ = 1 := by
  simp [axis]

theorem e5_axis_apply (i j : Fin n) : (axis i : E n) j = if j = i then 1 else 0 := by
  simp [axis, PiLp.single_apply]

/-- Two real-linear maps on `E n` agreeing on the axes are equal. -/
theorem e5_clm_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L₁ L₂ : E n →L[ℝ] F}
    (h : ∀ i, L₁ (axis i) = L₂ (axis i)) : L₁ = L₂ := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro i
  simpa [axis] using h i

/-- The complex-valued linear form `v ↦ Σ dᵢ vᵢ`. -/
def e5form (d : Fin n → ℂ) : E n →L[ℝ] ℂ :=
  ∑ i, d i • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i : E n →L[ℝ] ℝ))

theorem e5form_axis (d : Fin n → ℂ) (i : Fin n) : e5form d (axis i) = d i := by
  simp only [e5form]
  simp [e5_axis_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem e5form_norm (d : Fin n → ℂ) : ‖e5form d‖ ≤ ∑ i, ‖d i‖ := by
  unfold e5form
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_smul_le (d i)
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i : E n →L[ℝ] ℝ))).trans ?_
  have : ‖Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i : E n →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
      one_mul]
    simpa using PiLp.norm_apply_le v i
  calc ‖d i‖ * ‖Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i : E n →L[ℝ] ℝ)‖
      ≤ ‖d i‖ * 1 := by gcongr
    _ = ‖d i‖ := mul_one _

/-- `JetFamily` forces `0 ≤ Cf` (the collar domain contains `0`). -/
theorem e5_Cf_nonneg (C : Collar n) {l : ℕ} {Cf : ℝ} {q : ℕ} {Vf : Fin q → E n → ℂ}
    (hJ : C.JetFamily l Cf Vf) : 0 ≤ Cf := by
  have h0 : (0 : E n) ∈ (C.Ω : Set (E n)) := by
    have := C.Yh_sub C.zero_mem
    exact C.Ωc_sub (by
      have hy : (0 : E n) ∈ C.Y := interior_subset (subset_closure.trans C.Y₀_sub this)
      rw [C.Y_def] at hy; exact hy.1)
  obtain ⟨coef, hb, -⟩ := hJ.2 0 h0 1 0
  have : 0 ≤ ∑ k, ‖coef k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  simp at hb
  linarith

/-- Measurable interpolation coefficients for a `C¹` function. -/
theorem jet_coef (C : Collar n) {l : ℕ} {Cf : ℝ} {q : ℕ} {Vf : Fin q → E n → ℂ}
    (hJ : C.JetFamily l Cf Vf) {φ : E n → ℂ} (hφ : ContDiff ℝ 1 φ) :
    ∃ c : E n → Fin q → ℂ, (∀ k, Measurable fun z => c z k) ∧ ∀ z ∈ (C.Ω : Set (E n)),
      (∑ k, c z k * Vf k z = φ z) ∧
      (l = 1 → fderiv ℝ (fun x => ∑ k, c z k * Vf k x) z = fderiv ℝ φ z) ∧
      ∑ k, ‖c z k‖ ≤ Real.sqrt q * Cf * ((n + 1) * (‖φ z‖ + ‖fderiv ℝ φ z‖)) := by
  classical
  have hCf := e5_Cf_nonneg C hJ
  have hΩ : IsOpen (C.Ω : Set (E n)) := C.Ω.isOpen
  let ι := {o : Option (Fin n) // o = none ∨ l = 1}
  let M : E n → Matrix ι (Fin q) ℂ := fun z o k =>
    o.1.elim ((C.Ω : Set (E n)).piecewise (Vf k) 0 z) (fun i => fderiv ℝ (Vf k) z (axis i))
  let d : E n → ι → ℂ := fun z o => o.1.elim (φ z) (fun i => fderiv ℝ φ z (axis i))
  refine ⟨fun z => pinvR (M z) *ᵥ d z, ?_, ?_⟩
  · intro k
    have hM : ∀ o k, Measurable fun z => M z o k := by
      intro o k
      rcases o with ⟨_ | i, ho⟩
      · exact ContinuousOn.measurable_piecewise
          ((hJ.1 k).1.continuousOn) continuousOn_const hΩ.measurableSet
      · exact measurable_fderiv_apply_const ℝ (Vf k) (axis i)
    have hd : ∀ o, Measurable fun z => d z o := by
      intro o
      rcases o with ⟨_ | i, ho⟩
      · exact hφ.continuous.measurable
      · exact measurable_fderiv_apply_const ℝ φ (axis i)
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun o _ => (measurable_pinvR M hM k o).mul (hd o)
  intro z hz
  have hdiff : ∀ k, DifferentiableAt ℝ (Vf k) z := fun k =>
    ((hJ.1 k).1.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  -- derivative of a combination, on axes
  have hfd : ∀ (c : Fin q → ℂ) (i : Fin n),
      fderiv ℝ (fun x => ∑ k, c k * Vf k x) z (axis i) =
        ∑ k, fderiv ℝ (Vf k) z (axis i) * c k := by
    intro c i
    have : fderiv ℝ (fun x => ∑ k, c k * Vf k x) z = ∑ k, c k • fderiv ℝ (Vf k) z := by
      rw [fderiv_fun_sum (fun k _ => (hdiff k).const_mul (c k))]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact fderiv_const_mul (hdiff k) (c k)
    rw [this, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hMv : ∀ c : Fin q → ℂ, ∀ o : ι, (M z *ᵥ c) o =
      o.1.elim (∑ k, c k * Vf k z) (fun i => fderiv ℝ (fun x => ∑ k, c k * Vf k x) z (axis i)) := by
    intro c o
    rcases o with ⟨_ | i, ho⟩
    · simp only [Matrix.mulVec, dotProduct, M, Option.elim, Set.piecewise_eq_of_mem _ _ _ hz]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · simp only [Matrix.mulVec, dotProduct, M, Option.elim]
      rw [hfd]
  have hC : ∀ d' : ι → ℂ, ∃ c : Fin q → ℂ, M z *ᵥ c = d' ∧
      ∑ k, ‖c k‖ ≤ Cf * ∑ o, ‖d' o‖ := by
    intro d'
    let dd : Fin n → ℂ := fun i => if h : l = 1 then d' ⟨some i, Or.inr h⟩ else 0
    obtain ⟨coef, hb, hv, hdv⟩ := hJ.2 z hz (d' ⟨none, Or.inl rfl⟩) (e5form dd)
    refine ⟨coef, ?_, ?_⟩
    · funext o
      rw [hMv]
      rcases o with ⟨_ | i, ho⟩
      · simpa using hv
      · have hl : l = 1 := ho.resolve_left (by simp)
        simp only [Option.elim]
        rw [hdv hl, e5form_axis]
        simp [dd, hl]
    · refine hb.trans (mul_le_mul_of_nonneg_left ?_ hCf)
      have h1 : ‖e5form dd‖ ≤ ∑ i, ‖dd i‖ := e5form_norm dd
      have h2 : ∑ i, ‖dd i‖ ≤ ∑ o ∈ (Finset.univ.filter fun o : ι => o.1 ≠ none), ‖d' o‖ := by
        by_cases hl : l = 1
        · let e : Fin n → ι := fun i => ⟨some i, Or.inr hl⟩
          have he : Function.Injective e := fun i j h => by
            simpa [e] using congrArg Subtype.val h
          calc ∑ i, ‖dd i‖ = ∑ i, ‖d' (e i)‖ := by simp [dd, hl, e]
            _ = ∑ o ∈ Finset.univ.map ⟨e, he⟩, ‖d' o‖ := by simp
            _ ≤ _ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
              intro o ho
              simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at ho
              obtain ⟨i, rfl⟩ := ho
              simp [e]
        · simp [dd, hl]
          exact Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h3 : ∑ o, ‖d' o‖ = ‖d' ⟨none, Or.inl rfl⟩‖ +
          ∑ o ∈ (Finset.univ.filter fun o : ι => o.1 ≠ none), ‖d' o‖ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun o : ι => o.1 = none)]
        congr 1
        have : (Finset.univ.filter fun o : ι => o.1 = none) = {⟨none, Or.inl rfl⟩} := by
          ext o; constructor
          · intro ho; simp only [Finset.mem_filter] at ho
            simp only [Finset.mem_singleton]; exact Subtype.ext ho.2
          · intro ho; simp at ho; simp [ho]
        rw [this, Finset.sum_singleton]
      linarith
  have hs : ∀ d' : ι → ℂ, ∃ c, M z *ᵥ c = d' := fun d' => (hC d').imp fun _ h => h.1
  have hspec := pinvR_spec (M z) hs (d z)
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun hspec ⟨none, Or.inl rfl⟩
    rw [hMv] at this
    simpa [d] using this
  · intro hl
    apply e5_clm_ext
    intro i
    have := congrFun hspec ⟨some i, Or.inr hl⟩
    rw [hMv] at this
    simpa [d] using this
  · refine (pinvR_norm_le (M z) hs Cf hC (d z)).trans ?_
    have hq : 0 ≤ Real.sqrt q * Cf := mul_nonneg (Real.sqrt_nonneg _) hCf
    refine mul_le_mul_of_nonneg_left ?_ hq
    have hdo : ∀ o, ‖d z o‖ ≤ ‖φ z‖ + ‖fderiv ℝ φ z‖ := by
      intro o
      rcases o with ⟨_ | i, ho⟩
      · simp [d]
      · simp only [d, Option.elim]
        have := (fderiv ℝ φ z).le_opNorm (axis i)
        rw [e5_norm_axis, mul_one] at this
        linarith [norm_nonneg (φ z)]
    calc ∑ o, ‖d z o‖ ≤ ∑ _o : ι, (‖φ z‖ + ‖fderiv ℝ φ z‖) := Finset.sum_le_sum fun o _ => hdo o
      _ = (Fintype.card ι : ℝ) * (‖φ z‖ + ‖fderiv ℝ φ z‖) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (n + 1) * (‖φ z‖ + ‖fderiv ℝ φ z‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := Fintype.card_subtype_le (fun o : Option (Fin n) => o = none ∨ l = 1)
          simp only [Fintype.card_option, Fintype.card_fin] at this
          exact_mod_cast this

end LocalCalderon.Thm21.Geom.E5
