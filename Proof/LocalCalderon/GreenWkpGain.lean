module

public import Proof.LocalCalderon.GreenWkpAbs
public import Proof.LocalCalderon.InteriorH2Energy
public import Proof.LocalCalderon.Thm21Defs
import Mathlib

/-! `L^p` gain for `H²_loc` solutions of admissible operators (step 3 of the B0 route).

`RegW U u q` says that every real component `s ∘ u` of `u` is represented on every relatively
compact open `V ⋐ U` by a `W^{2,q}(V)` function. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory TopologicalSpace TauCeti Module Filter LocalCalderon.Thm21
open scoped ENNReal NNReal InnerProductSpace ContDiff

variable {n : ℕ}

/-- The coefficient matrix as an endomorphism of `E n`. -/
def mCLM (m : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) : E n →L[ℝ] E n :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (m x)

theorem mCLM_apply (m : E n → Matrix (Fin n) (Fin n) ℝ) (x y : E n) :
    mCLM m x y = WithLp.toLp 2 (fun i => ∑ k, m x i k * y k) := by
  unfold mCLM
  have : y = WithLp.toLp 2 (WithLp.ofLp y) := rfl
  conv_lhs => rw [this]
  rw [Matrix.toEuclideanCLM_toLp]
  rfl

theorem mCLM_continuousOn {m : E n → Matrix (Fin n) (Fin n) ℝ} {V : Set (E n)}
    (hm : ∀ i k, ContinuousOn (fun x => m x i k) V) : ContinuousOn (mCLM m) V := by
  refine (continuousOn_clm_apply).2 fun y => ?_
  simp_rw [mCLM_apply]
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.2 fun i => continuousOn_finsetSum _ fun k _ => (hm i k).mul continuousOn_const)

theorem mCLM_coerc {m : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n} (hx : (m x).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ ⟪mCLM m x ξ, ξ⟫_ℝ := by
  obtain ⟨lam, hlam, h⟩ := IH.exists_coerc (m := fun _ => m x) (fun i k => continuous_const)
    (S := {x}) isCompact_singleton (fun y hy => hx)
  refine ⟨lam, hlam, fun ξ => ?_⟩
  have h1 := h x rfl (fun k => ξ k)
  have e1 : ⟪mCLM m x ξ, ξ⟫_ℝ = ∑ i, ∑ k, ξ i * m x i k * ξ k := by
    rw [real_inner_comm]
    unfold mCLM
    rw [Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ‖ξ‖ ^ 2 = ∑ k, ξ k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  rw [e1, e2]
  exact h1

theorem trace_mCLM_hessFn (m : E n → Matrix (Fin n) (Fin n) ℝ) (y : E n) (s : ℂ →L[ℝ] ℝ)
    (M : E n →L[ℝ] E n →L[ℝ] ℂ) :
    LinearMap.trace ℝ (E n) ((mCLM m y).comp (hessFn (X := E n) s M)) =
      s (∑ i, ∑ k, ((m y i k : ℝ) : ℂ) * M (axis i) (axis k)) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, mCLM_apply, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (hessFn (X := E n) s M (EuclideanSpace.single i 1)) k =
      ⟪hessFn (X := E n) s M (EuclideanSpace.single i 1), EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  have h2 : ⟪hessFn (X := E n) s M (EuclideanSpace.single i 1), EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
      s (M (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)) :=
    inner_hessFn_apply (X := E n) s M (axis i) (axis k)
  rw [h1, h2]
  simp only [axis]
  rw [← Complex.real_smul, map_smul, smul_eq_mul]

theorem ae_bound_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : Type*}
    [NormedAddCommGroup F] {c : α → F} (h : MemLp c ⊤ μ) : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖c x‖ ≤ C := by
  refine ⟨(eLpNormEssSup c μ).toReal, ?_⟩
  have hfin : eLpNormEssSup c μ ≠ ⊤ := by
    have := h.eLpNorm_ne_top
    rw [eLpNorm_exponent_top] at this
    · exact this
    · exact h.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := c) (μ := μ)] with x hx
  have := ENNReal.toReal_mono hfin hx
  simpa using this

theorem memLp_mul_ae_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} {v g : α → ℂ}
    (hv : MemLp v p μ) (hg : AEStronglyMeasurable g μ) {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) :
    MemLp (fun x => g x * v x) p μ :=
  hv.of_le_mul (c := C) (hg.mul hv.aestronglyMeasurable) (by
    filter_upwards [hb] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- The right-hand side after dividing by `κ`. -/
def Fv (L : Op n) (κ : E n → ℂ) (u : E n → ℂ) (Du : E n → E n →L[ℝ] ℂ) (f : E n → ℂ)
    (x : E n) : ℂ :=
  (κ x)⁻¹ * (∑ i, L.b x i * Du x (axis i) + L.c x * u x - f x)

theorem pde_form {L : Op n} {κ : E n → ℂ} {m : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n}
    (hax : L.a x = κ x • cplx (m x)) (hκ : κ x ≠ 0) {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ}
    {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ} {f : E n → ℂ} (h : L.jet u Du D2u x = f x) :
    ∑ i, ∑ k, ((m x i k : ℝ) : ℂ) * D2u x (axis i) (axis k) = Fv L κ u Du f x := by
  have e : ∀ i k, L.a x i k = κ x * ((m x i k : ℝ) : ℂ) := fun i k => by
    rw [hax]; simp [cplx]
  simp only [Op.jet, e] at h
  have hS : κ x * ∑ i, ∑ k, ((m x i k : ℝ) : ℂ) * D2u x (axis i) (axis k) =
      (∑ i, L.b x i * Du x (axis i) + L.c x * u x) - f x := by
    simp only [Finset.mul_sum, mul_assoc] at h ⊢
    linear_combination (-1 : ℂ) * h
  rw [Fv, ← hS, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]

theorem exists_open_between {U : Opens (E n)} {K : Set (E n)} (hK : IsCompact K)
    (hKU : K ⊆ (U : Set (E n))) :
    ∃ V : Opens (E n), K ⊆ V ∧ IsCompact (closure (V : Set (E n))) ∧
      closure (V : Set (E n)) ⊆ U := by
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hK U.isOpen hKU
  exact ⟨⟨W, hWo⟩, hKW, hWc, hWU⟩

theorem memLp_Fv {L : Op n} {U : Opens (E n)} {κ : E n → ℂ} (hL : L.Admissible U)
    (hκ : ContDiffOn ℝ ∞ κ U) (hκne : ∀ x ∈ (U : Set (E n)), κ x ≠ 0)
    {W : Opens (E n)} (hWc : IsCompact (closure (W : Set (E n))))
    (hWU : closure (W : Set (E n)) ⊆ U) {q : ℝ≥0∞} {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ}
    {f : E n → ℂ} (hu : MemLp u q (volume.restrict (W : Set (E n))))
    (hDu : ∀ i, MemLp (fun x => Du x (axis i)) q (volume.restrict (W : Set (E n))))
    (hf : MemLp f q (volume.restrict (W : Set (E n)))) :
    MemLp (Fv L κ u Du f) q (volume.restrict (W : Set (E n))) := by
  obtain ⟨-, hb, hc, -⟩ := hL
  have hcont : ∀ {g : E n → ℂ}, ContinuousOn g (closure (W : Set (E n))) →
      ∃ C : ℝ, ∀ x ∈ closure (W : Set (E n)), ‖g x‖ ≤ C := fun hg =>
    hWc.exists_bound_of_continuousOn hg
  have hmeas : ∀ {g : E n → ℂ}, ContinuousOn g (closure (W : Set (E n))) →
      AEStronglyMeasurable g (volume.restrict (W : Set (E n))) := fun hg =>
    (hg.mono subset_closure).aestronglyMeasurable W.isOpen.measurableSet
  have hbdd : ∀ {g : E n → ℂ}, ContinuousOn g (closure (W : Set (E n))) →
      ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict (W : Set (E n))), ‖g x‖ ≤ C := fun hg => by
    obtain ⟨C, hC⟩ := hcont hg
    exact ⟨C, (ae_restrict_iff' W.isOpen.measurableSet).2
      (Eventually.of_forall fun x hx => hC x (subset_closure hx))⟩
  have hbi : ∀ i, ContinuousOn (fun x => L.b x i) (closure (W : Set (E n))) := fun i =>
    ((hb i).continuousOn).mono hWU
  have hκi : ContinuousOn (fun x => (κ x)⁻¹) (closure (W : Set (E n))) :=
    (hκ.continuousOn.mono hWU).inv₀ fun x hx => hκne x (hWU hx)
  have hcW : MemLp L.c ⊤ (volume.restrict (W : Set (E n))) :=
    (hc _ hWU hWc).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  obtain ⟨Cc, hCc⟩ := ae_bound_of_memLp_top hcW
  have h1 : MemLp (fun x => ∑ i, L.b x i * Du x (axis i)) q (volume.restrict (W : Set (E n))) := by
    have := memLp_finsetSum (Finset.univ : Finset (Fin n)) (p := q) (μ := volume.restrict (W : Set (E n)))
      (f := fun i x => L.b x i * Du x (axis i)) (fun i _ => by
        obtain ⟨C, hC⟩ := hbdd (hbi i)
        exact memLp_mul_ae_bdd (hDu i) (hmeas (hbi i)) hC)
    simpa using this
  have h2 : MemLp (fun x => L.c x * u x) q (volume.restrict (W : Set (E n))) :=
    memLp_mul_ae_bdd hu hcW.aestronglyMeasurable hCc
  have h3 := (h1.add h2).sub hf
  obtain ⟨C, hC⟩ := hbdd hκi
  exact memLp_mul_ae_bdd (v := fun x => ∑ i, L.b x i * Du x (axis i) + L.c x * u x - f x) h3
    (hmeas hκi) hC

/-- Regularity predicate: every real component of `u` is `W^{2,q}` on relatively compact opens. -/
def RegW (U : Opens (E n)) (u : E n → ℂ) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))] : Prop :=
  ∀ V : Opens (E n), IsCompact (closure (V : Set (E n))) → closure (V : Set (E n)) ⊆ U →
    ∀ s : ℂ →L[ℝ] ℝ, ∃ w : Wkp (volume : Measure (E n)) V (q : ℝ≥0∞) 2,
      (Wkp.value 2 w : E n → ℝ) =ᵐ[volume.restrict (V : Set (E n))] fun x => s (u x)

theorem memLp_of_re_im {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} {g : α → ℂ}
    (hre : MemLp (fun x => (g x).re) p μ) (him : MemLp (fun x => (g x).im) p μ) :
    MemLp g p μ := by
  have h := (hre.ofReal (K := ℂ)).add ((him.ofReal (K := ℂ)).const_mul Complex.I)
  refine h.ae_eq (Eventually.of_forall fun x => ?_)
  apply Complex.ext <;> simp

theorem regW_step [Nontrivial (E n)] {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hu : H2Loc U u Du D2u) {f : E n → ℂ}
    (hf : ∀ᵐ x ∂(volume.restrict (U : Set (E n))), L.jet u Du D2u x = f x)
    {q q' : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] [Fact (1 ≤ (q' : ℝ≥0∞))] (hq : 1 < q) (hqq : q ≤ q')
    (hgap : (q : ℝ)⁻¹ - (q' : ℝ)⁻¹ ≤ (finrank ℝ (E n) : ℝ)⁻¹)
    (hfq : ∀ K ⊆ (U : Set (E n)), IsCompact K → MemLp f q' (volume.restrict K))
    (h : RegW U u q) : RegW U u q' := by
  intro V hVc hVU s
  obtain ⟨V₁, hV₁sub, hV₁c, hV₁U⟩ := exists_open_between hVc hVU
  have hV₁U' : V₁ ≤ U := subset_closure.trans hV₁U
  have hwu₁ : HasWeakFDerivOn volume V₁ u Du := hu.1.2.2.mono hV₁U'
  have hwD₁ : HasWeakFDerivOn volume V₁ Du D2u := hu.2.2.mono hV₁U'
  obtain ⟨wre, hwre⟩ := h V₁ hV₁c hV₁U Complex.reCLM
  obtain ⟨wim, hwim⟩ := h V₁ hV₁c hV₁U Complex.imCLM
  obtain ⟨ws, hws⟩ := h V₁ hV₁c hV₁U s
  obtain ⟨gre, -⟩ := wkp_derivs_of_value Complex.reCLM hwu₁ hwD₁ wre hwre
  obtain ⟨gim, -⟩ := wkp_derivs_of_value Complex.imCLM hwu₁ hwD₁ wim hwim
  obtain ⟨-, Hs⟩ := wkp_derivs_of_value s hwu₁ hwD₁ ws hws
  have hL' := hL
  obtain ⟨-, -, -, κ, m, hκ, hκne, hm, ham⟩ := hL'
  -- integrability of `u` and `Du` on relatively compact opens of `V₁`
  have hemb : ∀ W : Opens (E n), IsCompact (closure (W : Set (E n))) →
      closure (W : Set (E n)) ⊆ V₁ →
      MemLp u q' (volume.restrict (W : Set (E n))) ∧
      ∀ i, MemLp (fun x => Du x (axis i)) q' (volume.restrict (W : Set (E n))) := by
    intro W hWc hWV
    have hWV' : (W : Set (E n)) ⊆ V₁ := subset_closure.trans hWV
    obtain ⟨a1, b1⟩ := emb_local (μ := volume) hqq hgap wre hWc hWV
    obtain ⟨a2, b2⟩ := emb_local (μ := volume) hqq hgap wim hWc hWV
    have ae1 := ae_restrict_of_ae_restrict_of_subset hWV' hwre
    have ae2 := ae_restrict_of_ae_restrict_of_subset hWV' hwim
    have ag1 := ae_restrict_of_ae_restrict_of_subset hWV' gre
    have ag2 := ae_restrict_of_ae_restrict_of_subset hWV' gim
    refine ⟨memLp_of_re_im (a1.ae_eq ae1) (a2.ae_eq ae2), fun i => memLp_of_re_im ?_ ?_⟩
    · have := (b1.ae_eq ag1).const_inner (𝕜 := ℝ) (axis i)
      refine this.ae_eq (Eventually.of_forall fun x => ?_)
      show ⟪axis i, gradCLM (X := E n) Complex.reCLM (Du x)⟫_ℝ = _
      rw [real_inner_comm, gradCLM_apply]; rfl
    · have := (b2.ae_eq ag2).const_inner (𝕜 := ℝ) (axis i)
      refine this.ae_eq (Eventually.of_forall fun x => ?_)
      show ⟪axis i, gradCLM (X := E n) Complex.imCLM (Du x)⟫_ℝ = _
      rw [real_inner_comm, gradCLM_apply]; rfl
  have hMem : MemLpLoc (q' : ℝ≥0∞) (V₁ : Set (E n)) (fun x => s (Fv L κ u Du f x)) volume := by
    refine memLpLoc_of_forall_opens fun W hWc hWV => ⟨fun x => s (Fv L κ u Du f x), ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hemb W hWc hWV
      have hWU : closure (W : Set (E n)) ⊆ U := hWV.trans (fun x hx => hV₁U' hx)
      have hfW : MemLp f q' (volume.restrict (W : Set (E n))) :=
        (hfq _ hWU hWc).mono_measure (Measure.restrict_mono subset_closure le_rfl)
      exact (memLp_Fv hL hκ hκne hWc hWU h1 h2 hfW).continuousLinearMap_comp s
    · exact Filter.EventuallyEq.rfl
  have hmcont : ContinuousOn (mCLM m) (V₁ : Set (E n)) :=
    mCLM_continuousOn fun i k => ((hm.1 i k).continuousOn).mono hV₁U'
  have hell : ∀ x ∈ (V₁ : Set (E n)), ∃ lam > 0, ∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ ⟪mCLM m x ξ, ξ⟫_ℝ :=
    fun x hx => mCLM_coerc (hm.2 x (hV₁U' hx))
  have htrace : ∀ᵐ y ∂(volume.restrict (V₁ : Set (E n))),
      LinearMap.trace ℝ (E n) ((mCLM m y).comp (Wkp.iteratedGradient 1 ws y)) =
        s (Fv L κ u Du f y) := by
    filter_upwards [Hs, ae_restrict_mem V₁.isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset (show (V₁ : Set (E n)) ⊆ U from hV₁U') hf]
      with y hH hyV hjet
    have hyU : y ∈ (U : Set (E n)) := hV₁U' hyV
    rw [hH, trace_mCLM_hessFn, pde_form (ham y hyU) (hκne y hyU) hjet]
  obtain ⟨v, hv⟩ := bootstrap_interiorW2pUpgrade (E := E n) (Ω := V₁) (a := mCLM m)
    (p := q) (q := q') hq hmcont hell hMem (u := fun x => s (u x))
    (fun x hx => ⟨V₁, hx, le_rfl, ws, hws, htrace⟩) (U := V) hVc hV₁sub
  exact ⟨v, hv⟩

theorem regW_two {U : Opens (E n)} {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ}
    {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ} (hu : H2Loc U u Du D2u)
    [Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞))] : RegW U u (2 : ℝ≥0) := by
  intro V hVc hVU s
  obtain ⟨w, hw, -⟩ := exists_wkp_comp s hu hVc hVU
  exact ⟨w, hw⟩

/-- **`L^p` gain.**  An `H²_loc` solution of `L u = f` with `f ∈ L^r_loc(U)`, `r ≥ 2`, is
`W^{2,r}` (componentwise) on relatively compact open subsets of `U`. -/
theorem regW_exists (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hu : H2Loc U u Du D2u) {f : E n → ℂ}
    (hf : ∀ᵐ x ∂(volume.restrict (U : Set (E n))), L.jet u Du D2u x = f x)
    {r : ℝ≥0} (hr : 2 ≤ r) [Fact (1 ≤ (r : ℝ≥0∞))]
    (hfr : ∀ K ⊆ (U : Set (E n)), IsCompact K → MemLp f r (volume.restrict K)) :
    RegW U u r := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  haveI : Nontrivial (E n) := inferInstance
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr0 : (0 : ℝ) < r := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr2 : (r : ℝ)⁻¹ ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    rw [one_div]
    exact inv_anti₀ (by norm_num) this
  set δ : ℝ := (1 / 2 - (r : ℝ)⁻¹) / n with hδ
  have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hn0.le
  have hnδ : (n : ℝ) * δ = 1 / 2 - (r : ℝ)⁻¹ := by
    rw [hδ]; field_simp
  have hδle : δ ≤ ((n : ℝ))⁻¹ := by
    rw [hδ, div_eq_mul_inv]
    have : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.2 hr0.le
    have h2 : 1 / 2 - (r : ℝ)⁻¹ ≤ 1 := by linarith
    calc (1 / 2 - (r : ℝ)⁻¹) * (n : ℝ)⁻¹ ≤ 1 * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hn0.le)
      _ = (n : ℝ)⁻¹ := one_mul _
  have key : ∀ j : ℕ, j ≤ n → ∀ (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))],
      (q : ℝ)⁻¹ = 1 / 2 - j * δ → RegW U u q := by
    intro j
    induction j with
    | zero =>
      intro _ q _ hq
      have : q = 2 := by
        have h2 : (q : ℝ) = 2 := by
          have : (q : ℝ)⁻¹ = 2⁻¹ := by rw [hq]; norm_num
          exact inv_injective this
        exact_mod_cast h2
      subst this
      exact regW_two hu
    | succ j ih =>
      intro hj q' _ hq'
      have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have hjn' : (j : ℝ) ≤ n := by linarith
      set a : ℝ := 1 / 2 - j * δ with ha_def
      have ha0 : 0 < a := by
        have : (j : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right hjn' hδ0
        have : 0 < (r : ℝ)⁻¹ := inv_pos.2 hr0
        linarith
      have ha1 : a ≤ 1 / 2 := by
        have : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0
        linarith
      have hb : (q' : ℝ)⁻¹ = a - δ := by
        rw [hq', ha_def]; push_cast; ring
      let q : ℝ≥0 := ⟨a⁻¹, (inv_pos.2 ha0).le⟩
      have hqa : (q : ℝ)⁻¹ = a := by
        show (a⁻¹)⁻¹ = a
        exact inv_inv a
      have hq1 : (1 : ℝ) < q := by
        show (1 : ℝ) < a⁻¹
        rw [lt_inv_comm₀ one_pos ha0]
        simp only [inv_one]; linarith
      haveI hF : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by
        have : (1 : ℝ≥0) ≤ q := by exact_mod_cast hq1.le
        exact_mod_cast this⟩
      have hb0 : 0 < a - δ := by
        have h1 : ((j : ℝ) + 1) * δ ≤ n * δ := mul_le_mul_of_nonneg_right hjn hδ0
        have : 0 < (r : ℝ)⁻¹ := inv_pos.2 hr0
        nlinarith
      have hq'pos : (0 : ℝ) < q' := by
        by_contra hcon
        have : (q' : ℝ) = 0 := le_antisymm (not_lt.1 hcon) q'.2
        rw [this, inv_zero] at hb
        linarith
      have hqq : q ≤ q' := by
        have : (q : ℝ) ≤ q' := by
          have h1 : (q' : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ := by rw [hb, hqa]; linarith
          have := inv_anti₀ (inv_pos.2 hq'pos) h1
          simpa using this
        exact_mod_cast this
      have hgap : (q : ℝ)⁻¹ - (q' : ℝ)⁻¹ ≤ (finrank ℝ (E n) : ℝ)⁻¹ := by
        rw [hb, hqa, finrank_euclideanSpace_fin]; linarith
      have hq'r : (q' : ℝ≥0∞) ≤ r := by
        have : (q' : ℝ) ≤ r := by
          have h1 : (r : ℝ)⁻¹ ≤ (q' : ℝ)⁻¹ := by
            have h1 : ((j : ℝ) + 1) * δ ≤ n * δ := mul_le_mul_of_nonneg_right hjn hδ0
            rw [hb]; rw [ha_def]; linarith
          have := inv_anti₀ (inv_pos.2 hr0) h1
          simpa using this
        exact_mod_cast this
      have hfq : ∀ K ⊆ (U : Set (E n)), IsCompact K → MemLp f q' (volume.restrict K) := by
        intro K hK hc
        haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hc.measure_lt_top⟩
        exact (hfr K hK hc).mono_exponent hq'r
      exact regW_step hL hu hf hq1 hqq hgap hfq (ih (by omega) q hqa)
  refine key n le_rfl r ?_
  rw [hnδ]; ring

end LocalCalderon.Thm21.GK0
