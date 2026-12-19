module

public import Proof.LocalCalderon.GlobalN1Algebra
public import Proof.LocalCalderon.GlobalN1CollarGlue
public import Proof.LocalCalderon.GlobalN1LayerResidual
import Proof.LocalCalderon.GlobalN1BNormal
import Proof.LocalCalderon.H10Form
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Matrix Set MeasureTheory Filter
open scoped ContDiff Topology Manifold

variable {d : ℕ}

@[expose] def principalDensity (h : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) : ℝ :=
  Real.sqrt h.det * Real.sqrt (ξ ⬝ᵥ (h⁻¹ *ᵥ ξ))

theorem metric_eq_of_principalDensity (hd : 2 ≤ d)
    {h₁ h₂ : Matrix (Fin d) (Fin d) ℝ} (p₁ : h₁.PosDef) (p₂ : h₂.PosDef)
    (h : ∀ ξ : Fin d → ℝ, ξ ≠ 0 → principalDensity h₁ ξ = principalDensity h₂ ξ) :
    h₁ = h₂ := by
  apply metric_eq_of_principal hd p₁ p₂
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    simp
  have sq := congrArg (fun t : ℝ => t ^ 2) (h ξ hξ)
  simp only [principalDensity, mul_pow, Real.sq_sqrt p₁.det_pos.le,
    Real.sq_sqrt p₂.det_pos.le] at sq
  have nn {A : Matrix (Fin d) (Fin d) ℝ} (p : A.PosDef) :
      0 ≤ ξ ⬝ᵥ (A⁻¹ *ᵥ ξ) := by
    simpa using p.inv.posSemidef.dotProduct_mulVec_nonneg ξ
  rwa [Real.sq_sqrt (nn p₁), Real.sq_sqrt (nn p₂)] at sq


/-- Inversion preserves the normal block and inverts the tangential block. -/
theorem inv_normalBlock {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hp : G.PosDef)
    (h00 : G 0 0 = 1) (h0i : ∀ i : Fin d, G 0 i.succ = 0) :
    G⁻¹ 0 0 = 1 ∧
      (∀ i : Fin d, G⁻¹ 0 i.succ = 0 ∧ G⁻¹ i.succ 0 = 0) ∧
      (G⁻¹).submatrix Fin.succ Fin.succ = (G.submatrix Fin.succ Fin.succ)⁻¹ := by
  let g := G.submatrix Fin.succ Fin.succ
  have hgp : g.PosDef := hp.submatrix (Fin.succ_injective d)
  have hi0 (i : Fin d) : G i.succ 0 = 0 := by
    have hv := hp.isHermitian.apply 0 i.succ
    simpa only [star_trivial, h0i i] using hv
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j)
      (fun i => Fin.cases 0 (fun j => g⁻¹ i j) j) i
  have hBB : G * B = 1 := by
    ext i j
    refine Fin.cases (motive := fun i => (G * B) i j = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i j) ?_ (fun k => ?_) i
    · refine Fin.cases (motive := fun j => (G * B) 0 j = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) 0 j) ?_ (fun l => ?_) j
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, B, h00, h0i]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, B, h00, h0i, Ne.symm (Fin.succ_ne_zero l)]
    · refine Fin.cases (motive := fun j => (G * B) k.succ j = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) k.succ j) ?_ (fun l => ?_) j
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, B, hi0]
      · have hh := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M k l)
          (Matrix.mul_nonsing_inv g hgp.det_pos.ne'.isUnit)
        simpa [Matrix.mul_apply, Fin.sum_univ_succ, B, Matrix.one_apply, g, hi0] using hh
  rw [Matrix.inv_eq_right_inv hBB]
  exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩

/-- Integrating the leading product of two oppositely oscillating profiles divides
their common exponential by the sum of the normal decay rates. -/
theorem crossProfile_principal (J₁ J₂ ρ₁ ρ₂ : ℝ) (hρ : 0 < ρ₁ + ρ₂) :
    (J₁ * (ρ₁ ^ 2 + ρ₁ * ρ₂) - J₂ * (ρ₂ ^ 2 + ρ₁ * ρ₂)) / (ρ₁ + ρ₂) =
      J₁ * ρ₁ - J₂ * ρ₂ := by
  rw [div_eq_iff hρ.ne']
  ring

/-- Normal integration of the product of the two leading profiles gives the
difference of the principal densities. -/
theorem integral_crossProfile_principal (J₁ J₂ ρ₁ ρ₂ : ℝ) (hρ : 0 < ρ₁ + ρ₂) :
    (∫ s : ℝ in Ioi 0,
      (J₁ * (ρ₁ ^ 2 + ρ₁ * ρ₂) - J₂ * (ρ₂ ^ 2 + ρ₁ * ρ₂)) *
        (Real.exp (-ρ₁ * s) * Real.exp (-ρ₂ * s))) =
      J₁ * ρ₁ - J₂ * ρ₂ := by
  have hexp (s : ℝ) : Real.exp (-ρ₁ * s) * Real.exp (-ρ₂ * s) =
      Real.exp (-(ρ₁ + ρ₂) * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [hexp, integral_const_mul]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hρ)]
  simp only [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, mul_one_div]
  exact crossProfile_principal J₁ J₂ ρ₁ ρ₂ hρ

/-- Once the collar variable has been stretched, continuous bounded coefficients
converge to their boundary values in the exponentially weighted integral. -/
theorem tendsto_integral_stretched_principal {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (F : Y × ℝ → ℝ) (ρ : Y → ℝ)
    (hF : Measurable F) (hρ : Measurable ρ)
    (hface : ∀ y, ContinuousAt (fun t => F (y, t)) 0)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hρc : ∀ y, c ≤ ρ y)
    (hbound : ∀ p, ‖F p‖ ≤ C) :
    Tendsto (fun h : ℝ => ∫ p, F (p.1, h * p.2) * Real.exp (-ρ p.1 * p.2)
      ∂μ.prod ((volume : Measure ℝ).restrict (Ioi 0))) (𝓝 0)
      (𝓝 (∫ p, F (p.1, 0) * Real.exp (-ρ p.1 * p.2)
        ∂μ.prod ((volume : Measure ℝ).restrict (Ioi 0)))) := by
  refine
    tendsto_integral_filter_of_dominated_convergence (fun p : Y × ℝ => C * Real.exp (-c * p.2))
      (Eventually.of_forall fun h => ?_) (Eventually.of_forall fun h => ?_) ?_ ?_
  · have hmeas : Measurable (fun p : Y × ℝ =>
        F (p.1, h * p.2) * Real.exp (-ρ p.1 * p.2)) := by fun_prop
    exact hmeas.aestronglyMeasurable
  · have ht : ∀ᵐ p : Y × ℝ ∂μ.prod ((volume : Measure ℝ).restrict (Ioi 0)), 0 < p.2 :=
      Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi) |>.2
        (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ht] with p hp
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hbound _) (Real.exp_le_exp.mpr (by nlinarith [hρc p.1]))
      (Real.exp_nonneg _) hC
  · exact (integrable_const C).mul_prod (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0)
  · refine Eventually.of_forall fun p => Tendsto.mul ?_ tendsto_const_nhds
    exact (hface p.1).tendsto.comp (by
      have ht : Tendsto (fun h : ℝ => h * p.2) (𝓝 0) (𝓝 (0 * p.2)) :=
        tendsto_id.mul tendsto_const_nhds
      simpa only [zero_mul] using ht)

-- The squared-test localization below is adapted from
-- calderon-theorem-1-1/work/Proof/CalderonPatch/BoundarySquareTests.lean.
section SquaredTests

local notation "Y" => EuclideanSpace ℝ (Fin d)

private theorem continuous_square_mul_of_tsupport {V : Set Y} (hV : IsOpen V)
    {q a : Y → ℝ} (hq : ContinuousOn q V) (ha : Continuous a) (hA : tsupport a ⊆ V) :
    Continuous (fun x => a x ^ 2 * q x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ V
  · exact (ha.continuousAt.pow 2).mul (hq.continuousAt (hV.mem_nhds hx))
  · apply (show ContinuousAt (fun _ : Y => (0 : ℝ)) x from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds (show x ∉ tsupport a from
      fun hxA => hx (hA hxA))] with y hy
    simp only [image_eq_zero_of_notMem_tsupport hy,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul]

/-- Real squared test amplitudes determine a continuous coefficient
pointwise on the open portion of the measured face. -/
theorem eqOn_of_squared_test_pairings {V S : Set Y} (hV : IsOpen V) (hVS : V ⊆ S)
    {A B : Y → ℝ} (hA : ContinuousOn A V) (hB : ContinuousOn B V)
    (hEq : ∀ a : Y → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ V →
      (∫ x in S, a x ^ 2 * A x) = ∫ x in S, a x ^ 2 * B x) :
    EqOn A B V := by
  have hLe {P Q : Y → ℝ} (hp : ContinuousOn P V) (hq : ContinuousOn Q V)
      (hTest : ∀ a : Y → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ V →
        (∫ x in S, a x ^ 2 * P x) = ∫ x in S, a x ^ 2 * Q x)
      {x : Y} (hx : x ∈ V) : P x ≤ Q x := by
    by_contra! hlt
    let O := V ∩ {z | Q z < P z}
    have hO : IsOpen O := by
      have he : O = V ∩ (P - Q) ⁻¹' Ioi (0 : ℝ) := by
        ext z
        simp [O,sub_pos]
      rw [he]
      exact (hp.sub hq).isOpen_inter_preimage hV isOpen_Ioi
    have hKV : ({x} : Set Y) ⊆ O := singleton_subset_iff.mpr ⟨hx,hlt⟩
    obtain ⟨a,ha,_,ha₁,hac,has⟩ := isCompact_singleton.exists_contDiff_cutoff hO hKV
    have hAV := has.trans inter_subset_left
    have haX : a x = 1 := mem_singleton_iff.mp (show x ∈ a ⁻¹' {1} from interior_subset (ha₁ (mem_singleton x)))
    let F (z : Y) := a z ^ 2 * (P z - Q z)
    have hF := continuous_square_mul_of_tsupport hV (hp.sub hq) ha.continuous hAV
    have hCpt (g : Y → ℝ) : HasCompactSupport (fun z => a z ^ 2 * g z) :=
      hac.mono' (fun _ hz => subset_tsupport _ (fun h => hz (by simp [h])))
    have hpI : Integrable (fun z => a z ^ 2 * P z) volume := (continuous_square_mul_of_tsupport hV hp ha.continuous hAV).integrable_of_hasCompactSupport (hCpt P)
    have hqI : Integrable (fun z => a z ^ 2 * Q z) volume := (continuous_square_mul_of_tsupport hV hq ha.continuous hAV).integrable_of_hasCompactSupport (hCpt Q)
    have hI : Integrable F volume := hF.integrable_of_hasCompactSupport (hCpt (P-Q))
    have hF₀ : 0 ≤ F := by
      intro z
      by_cases hz : z ∈ tsupport a
      · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (has hz).2.le)
      · simp [F,image_eq_zero_of_notMem_tsupport hz]
    have hFx : F x ≠ 0 := by simp [F,haX,ne_of_gt (sub_pos.mpr hlt)]
    have hPos := integral_pos_of_integrable_nonneg_ne_zero hF hI hF₀ hFx
    have hZero (g : Y → ℝ) (z : Y) (hz : z ∉ S) : a z ^ 2 * g z = 0 := by
      have h := image_eq_zero_of_notMem_tsupport (fun hs => hz (hVS (hAV hs)))
      simp [h]
    have hE := hTest a ha hac hAV
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hZero P),
      setIntegral_eq_integral_of_forall_compl_eq_zero (hZero Q)] at hE
    have hZ : (∫ z, F z) = 0 := by
      simp only [F,mul_sub,integral_sub hpI hqI,hE,sub_self]
    exact (ne_of_gt hPos) hZ
  exact fun x hx => le_antisymm (hLe hA hB hEq hx)
    (hLe hB hA (fun a ha hC hS => (hEq a ha hC hS).symm) hx)

/-- Equality of all localized principal pairings determines the metric on the face. -/
theorem metric_eqOn_of_principalPairings (hd : 2 ≤ d) {V : Set Y} (hV : IsOpen V)
    {h₁ h₂ : Y → Matrix (Fin d) (Fin d) ℝ}
    (p₁ : ∀ y ∈ V, (h₁ y).PosDef) (p₂ : ∀ y ∈ V, (h₂ y).PosDef)
    (c₁ : ∀ ξ ≠ 0, ContinuousOn (fun y => principalDensity (h₁ y) ξ) V)
    (c₂ : ∀ ξ ≠ 0, ContinuousOn (fun y => principalDensity (h₂ y) ξ) V)
    (h : ∀ ξ ≠ 0, ∀ a : Y → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ V →
      (∫ y in V, a y ^ 2 * principalDensity (h₁ y) ξ) =
        ∫ y in V, a y ^ 2 * principalDensity (h₂ y) ξ) :
    EqOn h₁ h₂ V := by
  intro y hy
  apply metric_eq_of_principalDensity hd (p₁ y hy) (p₂ y hy)
  intro ξ hξ
  exact eqOn_of_squared_test_pairings hV Subset.rfl (c₁ ξ hξ) (c₂ ξ hξ) (h ξ hξ) hy

end SquaredTests

section SplitOperator

open CalderonPatch.BoundaryLayer

private theorem modelPartial_euclideanCollar {F : E (d + 1) → ℂ}
    {p : E d × ℝ} (hF : DifferentiableAt ℝ F (euclideanCollar d p))
    {i : Fin (d + 1)} {v : E d × ℝ} (hv : euclideanCollar d v = axis i) :
    partialD i F (euclideanCollar d p) = fderiv ℝ (F ∘ euclideanCollar d) p v := by
  have he := (euclideanCollar d).toContinuousLinearMap.hasFDerivAt (x := p)
  have h := congrArg (fun L => L v) (hF.hasFDerivAt.comp p he).fderiv
  change fderiv ℝ (F ∘ euclideanCollar d) p v =
    fderiv ℝ F (euclideanCollar d p) (euclideanCollar d v) at h
  rw [hv] at h
  exact h.symm

theorem modelPartial_euclideanCollar_tangent {F : E (d + 1) → ℂ}
    {p : E d × ℝ} (hF : DifferentiableAt ℝ F (euclideanCollar d p)) (i : Fin d) :
    partialD i.succ F (euclideanCollar d p) = splitFirst (F ∘ euclideanCollar d) p.1 p.2 i := by
  have he := modelPartial_euclideanCollar hF (euclideanCollar_axis_tangent i)
  let S (y : E d) : E d × ℝ := (y, p.2)
  have hS : HasFDerivAt S ((ContinuousLinearMap.id ℝ (E d)).prod (0 : E d →L[ℝ] ℝ)) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have huv := (hF.comp p (euclideanCollar d).differentiableAt).hasFDerivAt.comp p.1 hS
  have hh := congrArg (fun L => L (axis i : E d)) huv.fderiv
  have hh' : splitFirst (F ∘ euclideanCollar d) p.1 p.2 i =
      fderiv ℝ (F ∘ euclideanCollar d) p ((axis i : E d), 0) := by
    simpa [S, splitFirst, axis, Function.comp_def, EuclideanSpace.basisFun_apply] using hh
  exact he.trans hh'.symm

theorem modelPartial_euclideanCollar_normal {F : E (d + 1) → ℂ}
    {p : E d × ℝ} (hF : DifferentiableAt ℝ F (euclideanCollar d p)) :
    partialD 0 F (euclideanCollar d p) = splitNormal (F ∘ euclideanCollar d) p.1 p.2 := by
  have he := modelPartial_euclideanCollar hF (euclideanCollar_axis_normal d)
  have hS := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have huv := ((hF.comp p (euclideanCollar d).differentiableAt).hasFDerivAt.comp_hasDerivAt p.2 hS).deriv
  change splitNormal (F ∘ euclideanCollar d) p.1 p.2 =
    fderiv ℝ (F ∘ euclideanCollar d) p ((0 : E d), 1) at huv
  exact he.trans huv.symm

theorem modelSecond_euclideanCollar_tangent {F : E (d + 1) → ℂ}
    (hF : ContDiff ℝ ∞ F) (p : E d × ℝ) (i j : Fin d) :
    partialD i.succ (partialD j.succ F) (euclideanCollar d p) =
      splitSecond (F ∘ euclideanCollar d) p.1 p.2 i j := by
  have hd : ContDiff ℝ ∞ (partialD j.succ F) :=
    (hF.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const
  have he := modelPartial_euclideanCollar_tangent (p := p) (hd.differentiable (by simp) _) i
  have h₁ (z : E d × ℝ) : partialD j.succ F (euclideanCollar d z) =
      splitFirst (F ∘ euclideanCollar d) z.1 z.2 j :=
    modelPartial_euclideanCollar_tangent (hF.differentiable (by simp) _) j
  have hfun : (partialD j.succ F ∘ euclideanCollar d) = fun z =>
      splitFirst (F ∘ euclideanCollar d) z.1 z.2 j := funext h₁
  rw [he, hfun]
  rfl

theorem modelSecond_euclideanCollar_normal {F : E (d + 1) → ℂ}
    (hF : ContDiff ℝ ∞ F) (p : E d × ℝ) :
    partialD 0 (partialD 0 F) (euclideanCollar d p) =
      splitNormalSecond (F ∘ euclideanCollar d) p.1 p.2 := by
  have hd : ContDiff ℝ ∞ (partialD (0 : Fin (d + 1)) F) :=
    (hF.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const
  have he := modelPartial_euclideanCollar_normal (p := p) (hd.differentiable (by simp) _)
  have h₁ (z : E d × ℝ) : partialD 0 F (euclideanCollar d z) =
      splitNormal (F ∘ euclideanCollar d) z.1 z.2 :=
    modelPartial_euclideanCollar_normal (hF.differentiable (by simp) _)
  have hfun : (partialD 0 F ∘ euclideanCollar d) = fun z =>
      splitNormal (F ∘ euclideanCollar d) z.1 z.2 := funext h₁
  rw [he, hfun]
  rfl

/-- Read the magnetic density residual in normal coordinates as the scalar
split operator with complex drifts and its electric zeroth-order term. -/
theorem magneticDensityResidual_eq_split
    {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hp : G.PosDef)
    (h00 : G 0 0 = 1) (h0i : ∀ i : Fin d, G 0 i.succ = 0)
    (K : E (d + 1) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (ρ : E (d + 1) → ℂ)
    (A : E (d + 1) → Fin (d + 1) → ℂ) (q U : E (d + 1) → ℂ)
    (p : E d × ℝ)
    (hK : ∀ i j, DifferentiableAt ℝ (fun z => K z i j) (euclideanCollar d p))
    (hA : ∀ i, DifferentiableAt ℝ (fun z => A z i) (euclideanCollar d p))
    (hU : ContDiff ℝ ∞ U)
    (hρ : ρ (euclideanCollar d p) ≠ 0)
    (hentry : ∀ i j, K (euclideanCollar d p) i j = ρ (euclideanCollar d p) * (G⁻¹ i j : ℂ)) :
    let x := euclideanCollar d p
    let V := U ∘ euclideanCollar d
    let T := ((G.submatrix Fin.succ Fin.succ)⁻¹).map (Complex.ofReal : ℝ → ℂ)
    let τ := -2 * (ρ x)⁻¹ * magneticDensityDrift K A x 0
    let c := fun i : Fin d => (ρ x)⁻¹ * magneticDensityDrift K A x i.succ
    let Q := (ρ x)⁻¹ * magneticDensityPotential K ρ A q x
    magneticDensityResidual K ρ A q U x =
      ρ x * (complexSplitOperator T τ c V p.1 p.2 + Q * V p) := by
  dsimp only
  let x := euclideanCollar d p
  let V := U ∘ euclideanCollar d
  let T := ((G.submatrix Fin.succ Fin.succ)⁻¹).map (Complex.ofReal : ℝ → ℂ)
  let S := magneticDensityDrift K A x
  let Q := magneticDensityPotential K ρ A q x
  change magneticDensityResidual K ρ A q U x =
    ρ x * (complexSplitOperator T (-2 * (ρ x)⁻¹ * S 0) (fun i => (ρ x)⁻¹ * S i.succ) V p.1 p.2 +
      (ρ x)⁻¹ * Q * V p)
  obtain ⟨hN, hOff, hTang⟩ := inv_normalBlock hp h00 h0i
  have hNN : K x 0 0 = ρ x := by simp [x, hentry, hN]
  have hNk (i : Fin d) : K x 0 i.succ = 0 := by simp [x, hentry, (hOff i).1]
  have hkN (i : Fin d) : K x i.succ 0 = 0 := by simp [x, hentry, (hOff i).2]
  have hTk (i j : Fin d) : K x i.succ j.succ = ρ x * T i j := by
    have h := congrArg (fun B : Matrix (Fin d) (Fin d) ℝ => B i j) hTang
    change G⁻¹ i.succ j.succ = (G.submatrix Fin.succ Fin.succ)⁻¹ i j at h
    rw [hentry, h]
    rfl
  have hSym (i j : Fin (d + 1)) : K x i j = K x j i := by
    have h := hp.inv.isHermitian.apply i j
    simp only [star_trivial] at h
    simp only [x, hentry, h]
  have hn : partialD 0 U x = splitNormal V p.1 p.2 :=
    modelPartial_euclideanCollar_normal (hU.differentiable (by simp) x)
  have ht (i : Fin d) : partialD i.succ U x = splitFirst V p.1 p.2 i :=
    modelPartial_euclideanCollar_tangent (hU.differentiable (by simp) x) i
  have hnn : partialD 0 (partialD 0 U) x = splitNormalSecond V p.1 p.2 :=
    modelSecond_euclideanCollar_normal hU p
  have htt (i j : Fin d) : partialD j.succ (partialD i.succ U) x = splitSecond V p.1 p.2 j i :=
    modelSecond_euclideanCollar_tangent hU p j i
  have hTs (i j : Fin d) : T i j = T j i := by
    apply mul_left_cancel₀ hρ
    rw [← hTk, ← hTk, hSym]
  have hs₂ : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), K x i j * partialD j (partialD i U) x) =
      ρ x * splitNormalSecond V p.1 p.2 +
        ρ x * ∑ i : Fin d, ∑ j : Fin d, T i j * splitSecond V p.1 p.2 i j := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, hNN, hNk, hkN, hTk, zero_mul, Finset.sum_const_zero, add_zero, zero_add, hnn, htt]
    congr 1
    simp only [mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hTs j i]
  rw [magneticDensityResidual_expansion K ρ A q U x hK hA hU hSym, hs₂, Fin.sum_univ_succ]
  simp only [hn, ht]
  unfold complexSplitOperator
  change _ = ρ x * (-splitNormalSecond V p.1 p.2 - (∑ i, ∑ j, T i j * splitSecond V p.1 p.2 i j) +
    (-2 * (ρ x)⁻¹ * S 0) / 2 * splitNormal V p.1 p.2 -
    (∑ i, ((ρ x)⁻¹ * S i.succ) * splitFirst V p.1 p.2 i) + (ρ x)⁻¹ * Q * V p)
  have hd : (∑ i : Fin d, (ρ x)⁻¹ * S i.succ * splitFirst V p.1 p.2 i) =
      (ρ x)⁻¹ * ∑ i : Fin d, S i.succ * splitFirst V p.1 p.2 i := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hd]
  change _ = _
  dsimp only [S, Q]
  have hρx : ρ x ≠ 0 := hρ
  have hVp : V p = U x := rfl
  rw [hVp]
  field_simp [hρx]
  ring

/-- Integrating the inward normal derivative produces minus the boundary
value, with the same Euclidean tangential measure as the phase. -/
theorem integral_normalDerivative_halfSpace {f : E (d + 1) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x in G9.up, partialD 0 f x) = -(∫ y : E d, f (euclideanCollar d (y, 0))) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let H (p : E d × ℝ) := partialD 0 f (euclideanCollar d p)
  have hi : Integrable (partialD 0 f) (volume : Measure (E (d + 1))) :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hfc.fderiv_apply ℝ (axis 0))
  have hi' : Integrable H ((volume : Measure (E d)).prod ν) :=
    ((measurePreserving_euclideanCollar d).integrable_comp_of_integrable hi).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have he : (euclideanCollar d) ⁻¹' G9.up = (univ : Set (E d)) ×ˢ Ioi 0 := by
    ext p
    simp [G9.mem_up]
  rw [← (measurePreserving_euclideanCollar d).setIntegral_preimage_emb
      (euclideanCollar d).toHomeomorph.toMeasurableEquiv.measurableEmbedding, he]
  change (∫ p in (univ : Set (E d)) ×ˢ Ioi (0 : ℝ), H p ∂
    (volume : Measure (E d)).prod volume) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod H hi']
  rw [← integral_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have hslice : HasCompactSupport (fun t : ℝ => f (euclideanCollar d (y, t))) := by
    have hK : IsCompact (Prod.snd '' (euclideanCollar d).symm '' tsupport f) :=
      (hfc.image (euclideanCollar d).symm.continuous).image continuous_snd
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro t ht
    exact ⟨(y, t), ⟨euclideanCollar d (y, t), subset_tsupport f ht,
      (euclideanCollar d).symm_apply_apply _⟩, rfl⟩
  have hd := hslice.integral_Ioi_deriv_eq
    ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp ((euclideanCollar d).contDiff.comp
      ((contDiff_const (c := y)).prodMk contDiff_id))) 0
  have hread (t : ℝ) : H (y, t) = deriv (fun r : ℝ => f (euclideanCollar d (y, r))) t :=
    modelPartial_euclideanCollar_normal (hf.differentiable (by simp) _)
  change (∫ t in Ioi 0, H (y, t)) = _
  simpa only [hread, Function.comp_def, id_eq] using hd

/-- The exact half-space Green formula, including the outward magnetic
conormal term at zero inward height. -/
theorem integral_magneticFlux_boundary
    (flux : Fin (d + 1) → E (d + 1) → ℂ)
    (A : E (d + 1) → Fin (d + 1) → ℂ) (W v : E (d + 1) → ℂ)
    (hflux : ∀ i, ContDiff ℝ ∞ (flux i)) (hfc : ∀ i, HasCompactSupport (flux i))
    (hA : ∀ i, Continuous (fun y => A y i))
    (hW : Integrable (fun y => W y * v y) (volume.restrict G9.up))
    (hv : ContDiff ℝ ∞ v) :
    (∫ y in G9.up, (∑ i, flux i y * (partialD i v y - Complex.I * A y i * v y)) + W y * v y) =
      (∫ y in G9.up, (W y - ∑ i, (partialD i (flux i) y + Complex.I * flux i y * A y i)) * v y) -
      ∫ z : E d, flux 0 (euclideanCollar d (z, 0)) * v (euclideanCollar d (z, 0)) := by
  let μ := (volume : Measure (E (d + 1))).restrict G9.up
  let S (y : E (d + 1)) := (W y - ∑ i, (partialD i (flux i) y + Complex.I * flux i y * A y i)) * v y
  have hP (i : Fin (d + 1)) : ContDiff ℝ ∞ (flux i * v) := (hflux i).mul hv
  have hPc (i : Fin (d + 1)) : HasCompactSupport (flux i * v) := (hfc i).mul_right
  have hPi (i : Fin (d + 1)) : Integrable (partialD i (flux i * v)) μ :=
    (((hP i).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hPc i).fderiv_apply ℝ (axis i))
  have hSi : Integrable S μ := by
    have hJ (i : Fin (d + 1)) : Integrable (fun y => partialD i (flux i) y * v y) μ :=
      ((((hflux i).continuous_fderiv (by simp)).clm_apply continuous_const).mul hv.continuous)
        |>.integrable_of_hasCompactSupport ((hfc i).fderiv_apply ℝ (axis i)).mul_right
    have hK (i : Fin (d + 1)) : Integrable (fun y => (Complex.I * flux i y * A y i) * v y) μ :=
      (((continuous_const.mul (hflux i).continuous).mul (hA i)).mul hv.continuous)
        |>.integrable_of_hasCompactSupport (hfc i).mul_left.mul_right.mul_right
    have hh : Integrable (fun y => ∑ i, (partialD i (flux i) y * v y +
      (Complex.I * flux i y * A y i) * v y)) μ :=
      integrable_finsetSum _ (fun i _ => (hJ i).add (hK i))
    have he : S = (fun y => W y * v y) - (fun y => ∑ i, (partialD i (flux i) y * v y +
      (Complex.I * flux i y * A y i) * v y)) := by
      funext y
      simp only [S, Pi.sub_apply, sub_mul, Finset.sum_mul, add_mul]
    rw [he]
    exact hW.sub hh
  have hread (y : E (d + 1)) :
      (∑ i, flux i y * (partialD i v y - Complex.I * A y i * v y)) + W y * v y =
        S y + ∑ i, partialD i (flux i * v) y := by
    have hd (i : Fin (d + 1)) :=
      partialD_mul_complex ((hflux i).differentiable (by simp) y) (hv.differentiable (by simp) y) i
    simp only [S, hd, sub_mul, mul_sub, Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, add_mul]
    have he : (∑ i, flux i y * (Complex.I * A y i * v y)) =
        ∑ i, Complex.I * flux i y * A y i * v y :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [he]
    ring
  rw [show (fun y => (∑ i, flux i y * (partialD i v y - Complex.I * A y i * v y)) + W y * v y) =
      fun y => S y + ∑ i, partialD i (flux i * v) y from funext hread]
  rw [integral_add hSi (integrable_finsetSum _ (fun i _ => hPi i)),
    integral_finsetSum _ (fun i _ => hPi i), Fin.sum_univ_succ]
  have hzero (i : Fin d) : ∫ x in G9.up, partialD i.succ (flux i.succ * v) x = 0 := by
    exact integral_fderiv_halfSpace_eq_zero (hP i.succ) (hPc i.succ) (axis i.succ)
      (Or.inl (by simp [axis, Ne.symm (Fin.succ_ne_zero i)]))
  dsimp only [μ]
  simp only [hzero, Finset.sum_const_zero, add_zero]
  rw [integral_normalDerivative_halfSpace (hP 0) (hPc 0), sub_eq_add_neg]
  rfl

theorem partialD_eq_zero_of_notMem_tsupport {n : ℕ} [NeZero n] {f : E n → ℂ}
    {y : E n} (hy : y ∉ tsupport f) (i : Fin n) : partialD i f y = 0 := by
  unfold partialD
  rw [(notMem_tsupport_iff_eventuallyEq.mp hy).fderiv_eq]
  change (fderiv ℝ (Function.const (E n) (0 : ℂ)) y) (axis i) = 0
  rw [fderiv_const]
  rfl

/-- Transfer the actual Green form of chart-supported smooth functions to
the globally smooth signed coefficient reads used in the layer calculation. -/
theorem greenPair_eq_signed_magneticFlux
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (D : LocalCalderon.Global.Cap.ProductBoundaryChart (d + 1) M)
    {g : Metric (d + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (A : Form (d + 1) M) (q : M → ℂ) {u v : M → ℂ}
    (hu : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ, ℂ) ∞ u)
    (hv : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ, ℂ) ∞ v)
    (hs : tsupport u ⊆ D.coord.source)
    {U V : E (d + 1) → ℂ} {O : Set (E (d + 1))} (hO : IsOpen O)
    (hOD : O ⊆ LocalCalderon.Global.Cap.splitL (d + 1) ⁻¹' D.ambient)
    (hU : tsupport U ⊆ O)
    (hUread : EqOn U (u ∘ modelChartInverse D) (modelChartTarget D))
    (hVread : EqOn V (v ∘ modelChartInverse D) (O ∩ halfSpace (d + 1)))
    {ρ : E (d + 1) → ℂ} {K : E (d + 1) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    {As : E (d + 1) → Fin (d + 1) → ℂ} {Qs : E (d + 1) → ℂ}
    (hρ : ∀ y ∈ O ∩ modelChartInterior D, ρ y = (Real.sqrt (modelChartGram g D y).det : ℂ))
    (hK : ∀ y ∈ O ∩ modelChartInterior D, ∀ i j,
      K y i j = ρ y * ((modelChartGram g D y)⁻¹ i j : ℂ))
    (hAs : ∀ y ∈ O ∩ modelChartInterior D, ∀ i, As y i = modelChartMagnetic D A y i)
    (hQs : ∀ y ∈ O ∩ modelChartInterior D, Qs y = q (modelChartInverse D y)) :
    greenPair g μ A q u (dform u) v =
      ∫ y in G9.up, (∑ j, magneticDensityFlux K As U j y *
        (partialD j V y - Complex.I * As y j * V y)) + ρ y * Qs y * U y * V y := by
  let f (y : E (d + 1)) :=
    (∑ j, magneticDensityFlux K As U j y * (partialD j V y - Complex.I * As y j * V y)) +
      ρ y * Qs y * U y * V y
  have hz (y : E (d + 1)) (hy : y ∉ tsupport U) : f y = 0 := by
    have h0 := image_eq_zero_of_notMem_tsupport hy
    simp [f, magneticDensityFlux, h0, partialD_eq_zero_of_notMem_tsupport hy]
  have hI (y : E (d + 1)) (hy : y ∈ modelChartInterior D) :
      Real.sqrt (modelChartGram g D y).det • modelChartGreenIntegrand D g A q
        (u ∘ modelChartInverse D) (v ∘ modelChartInverse D) y = f y := by
    have hT := modelChartInterior_mem_target D hy
    have hUT : U =ᶠ[𝓝 y] (u ∘ modelChartInverse D) :=
      mem_of_superset ((isOpen_modelChartInterior D).mem_nhds hy)
        (fun z hz => hUread (modelChartInterior_mem_target D hz))
    have hUP (i : Fin (d + 1)) : partialD i (u ∘ modelChartInverse D) y = partialD i U y :=
      congrArg (fun L : E (d + 1) →L[ℝ] ℂ => L (axis i)) hUT.fderiv_eq.symm
    by_cases hyO : y ∈ O
    · have hp : y ∈ O ∩ modelChartInterior D := ⟨hyO, hy⟩
      have hY := (hVread (show y ∈ O ∩ halfSpace (d + 1) from ⟨hyO, le_of_lt (show 0 < y 0 from hy.2)⟩))
      have hVT : V =ᶠ[𝓝 y] (v ∘ modelChartInverse D) :=
        mem_of_superset ((hO.inter (isOpen_modelChartInterior D)).mem_nhds hp)
          (fun z hz => hVread ⟨hz.1, le_of_lt (show 0 < z 0 from hz.2.2)⟩)
      have hVP (i : Fin (d + 1)) : partialD i (v ∘ modelChartInverse D) y = partialD i V y :=
        congrArg (fun L : E (d + 1) →L[ℝ] ℂ => L (axis i)) hVT.fderiv_eq.symm
      simp only [modelChartGreenIntegrand, Complex.real_smul, ← hρ y hp,
        Bm_inv_eq_sum, hUP, hVP, ← hUread hT, ← hY, f, magneticDensityFlux, hK y hp,
        hAs y hp, hQs y hp, mul_add, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      · ring
    · have hn : y ∉ tsupport U := fun hh => hyO (hU hh)
      have h0 := image_eq_zero_of_notMem_tsupport hn
      have hu0 : u (modelChartInverse D y) = 0 := (hUread hT).symm.trans h0
      rw [hz y hn]
      simp [modelChartGreenIntegrand, Bm, hUP, hu0, partialD_eq_zero_of_notMem_tsupport hn]
  rw [greenPair_eq_integral_modelChart D hμ A q hu hv hs,
    setIntegral_congr_fun (isOpen_modelChartInterior D).measurableSet hI]
  change (∫ y in modelChartInterior D, f y) = ∫ y in G9.up, f y
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero G9.isOpen_up.measurableSet
    (show modelChartInterior D ⊆ G9.up from fun _ hz => hz.2)
    (fun y hy => hz y (fun h => hy.2 ⟨hOD (hU h), hy.1⟩))).symm

open LocalCalderon.Global.Cap

/-- Signed smooth reads of the volume, inverse metric, magnetic form and
electric potential. Only the positive side of the selected ball is fixed. -/
structure SignedMagneticReads {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
    (D : ProductBoundaryChart (d + 1) M) (g : Metric (d + 1) M)
    (A : Form (d + 1) M) (q : M → ℂ) (y₀ : E (d + 1)) where
  r : ℝ
  hr : 0 < r
  ambient_sub : Metric.ball y₀ r ⊆ splitL (d + 1) ⁻¹' D.ambient
  density : E (d + 1) → ℝ
  inverse : E (d + 1) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
  magnetic : E (d + 1) → Fin (d + 1) → ℂ
  potential : E (d + 1) → ℂ
  density_smooth : ContDiff ℝ ∞ density
  density_pos : ∀ y, 0 < density y
  inverse_smooth : ∀ i j, ContDiff ℝ ∞ (fun y => inverse y i j)
  inverse_symm : ∀ y i j, inverse y i j = inverse y j i
  magnetic_smooth : ∀ i, ContDiff ℝ ∞ (fun y => magnetic y i)
  potential_smooth : ContDiff ℝ ∞ potential
  density_eq : EqOn density (fun y => Real.sqrt (modelChartGramWithin g D y).det)
    (Metric.ball y₀ r ∩ halfSpace (d + 1))
  inverse_eq : EqOn inverse (fun y => (modelChartGramWithin g D y)⁻¹)
    (Metric.ball y₀ r ∩ halfSpace (d + 1))
  magnetic_eq : EqOn magnetic (modelChartMagneticWithin D A) (Metric.ball y₀ r ∩ halfSpace (d + 1))
  potential_eq : EqOn potential (q ∘ modelChartInverse D) (Metric.ball y₀ r ∩ halfSpace (d + 1))

theorem exists_signedMagneticReads {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
    (D : ProductBoundaryChart (d + 1) M) (g : Metric (d + 1) M)
    {A : Form (d + 1) M} (hA : SmoothForm A) {q : M → ℂ}
    (hq : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ, ℂ) ∞ q)
    {y₀ : E (d + 1)} (hy₀ : y₀ ∈ modelChartTarget D) :
    Nonempty (SignedMagneticReads D g A q y₀) := by
  obtain ⟨r, G, B, Q, hr, hambient, htarget, hGs, hBs, hQs, hGe, hBe, hQe⟩ :=
    exists_signed_modelChart_data D g hA hq hy₀
  let O := Metric.ball y₀ r
  let W (y : E (d + 1)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j => (G y i j + G y j i) / 2
  let J₀ (y : E (d + 1)) := (W y).det
  have hWs (i j : Fin (d + 1)) : ContDiff ℝ ∞ (fun y => W y i j) :=
    ((hGs i j).add (hGs j i)).div_const 2
  have hWsym (y : E (d + 1)) : (W y).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, W, Matrix.of_apply]
    ring
  have hWe : EqOn W (modelChartGramWithin g D) (O ∩ halfSpace (d + 1)) := by
    intro y hy
    ext i j
    have hp : (modelChartGramWithin g D y).PosDef :=
      metricGramOfDerivative_posDef g _ (modelChartInverse_mfderivWithin_injective D (htarget hy))
    have he := hp.isHermitian.apply i j
    simp only [star_trivial] at he
    change (G y i j + G y j i) / 2 = _
    rw [hGe hy, he]
    ring
  have hJ : ContDiff ℝ ∞ J₀ := Normal.contDiff_det_of_entries hWs
  have hyO : y₀ ∈ O ∩ halfSpace (d + 1) :=
    ⟨Metric.mem_ball_self hr, (modelChartTarget_eq D ▸ hy₀).2⟩
  have hj0 : 0 < J₀ y₀ := by
    change 0 < (W y₀).det
    rw [hWe hyO]
    exact (metricGramOfDerivative_posDef g _ (modelChartInverse_mfderivWithin_injective D hy₀)).det_pos
  have hopen : IsOpen (O ∩ {y | 0 < J₀ y}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const hJ.continuous)
  obtain ⟨r₁, hr₁, hr₁O⟩ := Metric.isOpen_iff.mp hopen y₀ ⟨hyO.1, hj0⟩
  let χ : ContDiffBump y₀ := ⟨r₁ / 2, r₁, by positivity, by linarith⟩
  let δ (y : E (d + 1)) := χ y * J₀ y + (1 - χ y)
  have hδ : ContDiff ℝ ∞ δ := (χ.contDiff.mul hJ).add (contDiff_const.sub χ.contDiff)
  have hdpos (y : E (d + 1)) : 0 < δ y := by
    by_cases h0 : χ y = 0
    · simp [δ, h0]
    · have hy : y ∈ Metric.ball y₀ r₁ := by
        rw [← χ.support_eq]
        exact h0
      have hj : 0 < J₀ y := (hr₁O hy).2
      exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne χ.nonneg (Ne.symm h0)) hj)
        (sub_nonneg.mpr χ.le_one)
  let ρ := fun y => Real.sqrt (δ y)
  let T := fun y => (δ y)⁻¹ • (W y).adjugate
  have hTs (i j : Fin (d + 1)) : ContDiff ℝ ∞ (fun y => T y i j) := by
    exact (hδ.inv (fun y => (hdpos y).ne')).mul (Normal.contDiff_adjugate_entry hWs i j)
  have hTsy (y : E (d + 1)) (i j : Fin (d + 1)) : T y i j = T y j i := by
    have he : ((W y).adjugate)ᵀ = (W y).adjugate := by
      rw [Matrix.adjugate_transpose, hWsym y]
    exact congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => (δ y)⁻¹ * M j i) he
  have hsub : Metric.ball y₀ (r₁ / 2) ⊆ O :=
    (Metric.ball_subset_ball (by linarith : r₁ / 2 ≤ r₁)).trans (fun y hy => (hr₁O hy).1)
  have hδe (y : E (d + 1)) (hy : y ∈ Metric.ball y₀ (r₁ / 2)) : δ y = J₀ y := by
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [δ, h1]
  refine ⟨⟨r₁ / 2, by positivity, hsub.trans hambient,
    ρ, T, B, Q, hδ.sqrt (fun y => (hdpos y).ne'), fun y => Real.sqrt_pos.2 (hdpos y),
    hTs, hTsy, hBs, hQs, ?_, ?_, ?_, ?_⟩⟩
  · intro y hy
    change Real.sqrt (δ y) = _
    rw [hδe y hy.1]
    change Real.sqrt (W y).det = _
    rw [hWe ⟨hsub hy.1, hy.2⟩]
  · intro y hy
    change (δ y)⁻¹ • (W y).adjugate = _
    rw [hδe y hy.1]
    change ((W y).det)⁻¹ • (W y).adjugate = (modelChartGramWithin g D y)⁻¹
    rw [hWe ⟨hsub hy.1, hy.2⟩, Matrix.inv_def, Ring.inverse_eq_inv']
  · exact fun y hy => hBe ⟨hsub hy.1, hy.2⟩
  · exact fun y hy => hQe ⟨hsub hy.1, hy.2⟩

section ChartResidual

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
variable {D : ProductBoundaryChart (d + 1) M} {g : Metric (d + 1) M}
  {A : Form (d + 1) M} {q : M → ℂ} {y₀ : E (d + 1)}

theorem exists_testTrace_of_modelChart {G : Set M}
    (hG : ∀ z : Zt (d + 1), (z, (0 : ℝ)) ∈ D.coord.target → D.coord.symm (z, 0) ∈ G)
    {f : E (d + 1) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ splitL (d + 1) ⁻¹' D.ambient) :
    ∃ u : M → ℂ, TestTrace (d + 1) G u ∧ tsupport u ⊆ D.coord.source ∧
      EqOn f (u ∘ modelChartInverse D) (modelChartTarget D) := by
  let e := splitL (d + 1)
  let F := f ∘ e.symm
  have hF : ContDiff ℝ ∞ F := hf.comp e.symm.contDiff
  have hFc : HasCompactSupport F := hfc.comp_homeomorph e.symm.toHomeomorph
  have hs : tsupport F ⊆ D.ambient := by
    intro z hz
    have hh := hfs (tsupport_comp_subset_preimage f e.symm.continuous hz)
    change e (e.symm z) ∈ D.ambient at hh
    rwa [e.apply_symm_apply] at hh
  obtain ⟨u, hu, he, huc⟩ := exists_testTrace_of_productChart D hG hF hFc hs
  refine ⟨u, hu, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := huc hx
    exact D.coord.map_target hz.2
  · intro y hy
    have hf' := he (show e y ∈ D.coord.target from hy)
    change u (modelChartInverse D y) = f (e.symm (e y)) at hf'
    rw [e.symm_apply_apply] at hf'
    exact hf'.symm

namespace SignedMagneticReads

variable (S : SignedMagneticReads D g A q y₀)

@[expose] def weightedInverse (y : E (d + 1)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i j => (S.density y : ℂ) * (S.inverse y i j : ℂ)

@[expose] def flux (U : E (d + 1) → ℂ) : Fin (d + 1) → E (d + 1) → ℂ :=
  magneticDensityFlux S.weightedInverse S.magnetic U

def residual (U : E (d + 1) → ℂ) (y : E (d + 1)) : ℂ :=
  (S.density y : ℂ)⁻¹ *
    magneticDensityResidual S.weightedInverse (fun z => (S.density z : ℂ)) S.magnetic S.potential U y

theorem flux_smooth {U : E (d + 1) → ℂ} (hU : ContDiff ℝ ∞ U) (j : Fin (d + 1)) :
    ContDiff ℝ ∞ (S.flux U j) := by
  unfold flux magneticDensityFlux
  apply ContDiff.sum
  intro i _
  have hK : ContDiff ℝ ∞ (fun y => S.weightedInverse y i j) :=
    (Complex.ofRealCLM.contDiff.comp S.density_smooth).mul
      (Complex.ofRealCLM.contDiff.comp (S.inverse_smooth i j))
  have hd : ContDiff ℝ ∞ (partialD i U) :=
    (hU.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const
  exact hK.mul (hd.add ((contDiff_const.mul (S.magnetic_smooth i)).mul hU))

theorem flux_tsupport_subset (U : E (d + 1) → ℂ) (j : Fin (d + 1)) :
    tsupport (S.flux U j) ⊆ tsupport U := by
  apply closure_minimal _ (isClosed_tsupport U)
  intro y hy
  by_contra hn
  have hval := image_eq_zero_of_notMem_tsupport hn
  have hzero : S.flux U j y = 0 := by
    simp [flux, magneticDensityFlux, hval, partialD_eq_zero_of_notMem_tsupport hn]
  exact hy hzero

theorem residual_smooth {U : E (d + 1) → ℂ} (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (S.residual U) := by
  change ContDiff ℝ ∞ (fun y => (S.density y : ℂ)⁻¹ *
    ((S.density y : ℂ) * S.potential y * U y -
      ∑ j, (partialD j (S.flux U j) y + Complex.I * S.flux U j y * S.magnetic y j)))
  apply ((Complex.ofRealCLM.contDiff.comp S.density_smooth).inv
    (fun y => Complex.ofReal_ne_zero.mpr (S.density_pos y).ne')).mul
  apply (((Complex.ofRealCLM.contDiff.comp S.density_smooth).mul S.potential_smooth).mul hU).sub
  apply ContDiff.sum
  intro j _
  have hd : ContDiff ℝ ∞ (partialD j (S.flux U j)) :=
    ((S.flux_smooth hU j).fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const
  exact hd.add ((contDiff_const.mul (S.flux_smooth hU j)).mul (S.magnetic_smooth j))

theorem residual_tsupport_subset (U : E (d + 1) → ℂ) : tsupport (S.residual U) ⊆ tsupport U := by
  apply closure_minimal _ (isClosed_tsupport U)
  intro y hy
  by_contra hn
  have hval := image_eq_zero_of_notMem_tsupport hn
  have hFlux (j : Fin (d + 1)) : y ∉ tsupport (S.flux U j) :=
    fun hh => hn (S.flux_tsupport_subset U j hh)
  apply hy
  change (S.density y : ℂ)⁻¹ * ((S.density y : ℂ) * S.potential y * U y -
      ∑ j, (partialD j (S.flux U j) y + Complex.I * S.flux U j y * S.magnetic y j)) = 0
  simp [hval, partialD_eq_zero_of_notMem_tsupport (hFlux _),
    image_eq_zero_of_notMem_tsupport (hFlux _)]

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem greenPair_formula {μ : Measure M} (hμ : MetricVolume g μ)
    {u v : M → ℂ} (hu : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ, ℂ) ∞ u)
    (hv : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ, ℂ) ∞ v) (hsu : tsupport u ⊆ D.coord.source)
    {U V : E (d + 1) → ℂ} (hU : ContDiff ℝ ∞ U) (hUc : HasCompactSupport U)
    (hV : ContDiff ℝ ∞ V)
    {O : Set (E (d + 1))} (hO : IsOpen O) (hOB : O ⊆ Metric.ball y₀ S.r)
    (hUs : tsupport U ⊆ O)
    (hUr : EqOn U (u ∘ modelChartInverse D) (modelChartTarget D))
    (hVr : EqOn V (v ∘ modelChartInverse D) (O ∩ halfSpace (d + 1))) :
    greenPair g μ A q u (dform u) v =
      (∫ y in G9.up, (S.density y : ℂ) * S.residual U y * V y) -
      ∫ z : E d, S.flux U 0 (euclideanCollar d (z, 0)) * V (euclideanCollar d (z, 0)) := by
  let W (y : E (d + 1)) := (S.density y : ℂ) * S.potential y * U y
  have hDens (y : E (d + 1)) (hy : y ∈ O ∩ modelChartInterior D) :
      y ∈ Metric.ball y₀ S.r ∩ halfSpace (d + 1) := ⟨hOB hy.1, le_of_lt (show 0 < y 0 from hy.2.2)⟩
  have hρ' (y : E (d + 1)) (hy : y ∈ O ∩ modelChartInterior D) :
      S.density y = Real.sqrt (modelChartGram g D y).det := by
    rw [modelChartGram_eq_modelChartGramWithin g D hy.2]
    exact S.density_eq (hDens y hy)
  have hK' (y : E (d + 1)) (hy : y ∈ O ∩ modelChartInterior D) (i j : Fin (d + 1)) :
      S.weightedInverse y i j = (S.density y : ℂ) * ((modelChartGram g D y)⁻¹ i j : ℂ) := by
    rw [modelChartGram_eq_modelChartGramWithin g D hy.2]
    simp only [weightedInverse, Matrix.of_apply, S.inverse_eq (hDens y hy)]
  have hAs (y : E (d + 1)) (hy : y ∈ O ∩ modelChartInterior D) (i : Fin (d + 1)) :
      S.magnetic y i = modelChartMagnetic D A y i := by
    rw [modelChartMagnetic_eq_modelChartMagneticWithin D A hy.2]
    exact congrFun (S.magnetic_eq (hDens y hy)) i
  have hweak := greenPair_eq_signed_magneticFlux D hμ A q hu hv hsu hO (hOB.trans S.ambient_sub)
    hUs hUr hVr (fun y hy => congrArg Complex.ofReal (hρ' y hy)) hK' hAs
    (fun y hy => S.potential_eq (hDens y hy))
  have hWi : Integrable (fun y => W y * V y) (volume.restrict G9.up) :=
    ((((Complex.ofRealCLM.continuous.comp S.density_smooth.continuous).mul S.potential_smooth.continuous
      ).mul hU.continuous).mul hV.continuous)
      |>.integrable_of_hasCompactSupport hUc.mul_left.mul_right
  have hfl (i : Fin (d + 1)) : HasCompactSupport (S.flux U i) :=
    hUc.mono' (fun y hy => S.flux_tsupport_subset U i (subset_tsupport _ hy))
  have hformula := integral_magneticFlux_boundary (S.flux U) S.magnetic W V
    (S.flux_smooth hU) hfl (fun i => (S.magnetic_smooth i).continuous) hWi hV
  rw [hweak]
  change (∫ y in G9.up, (∑ j, S.flux U j y * (partialD j V y - Complex.I * S.magnetic y j * V y)) +
    W y * V y) = _
  rw [hformula]
  congr 1
  apply setIntegral_congr_fun G9.isOpen_up.measurableSet
  intro y _
  change magneticDensityResidual S.weightedInverse (fun z => (S.density z : ℂ)) S.magnetic S.potential U y *
    V y = (S.density y : ℂ) * S.residual U y * V y
  rw [residual, ← mul_assoc (S.density y : ℂ), mul_inv_cancel₀, one_mul]
  exact Complex.ofReal_ne_zero.mpr (S.density_pos y).ne'

/-- The boundary terms and the strong source of a chart-supported trial wave
in the actual magnetic Green form. The source is smooth globally. -/
theorem exists_greenPair_source {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} (hu : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ, ℂ) ∞ u)
    (hsu : tsupport u ⊆ D.coord.source)
    {U : E (d + 1) → ℂ} (hU : ContDiff ℝ ∞ U) (hUc : HasCompactSupport U)
    (hUs : tsupport U ⊆ Metric.ball y₀ S.r)
    (hUr : EqOn U (u ∘ modelChartInverse D) (modelChartTarget D)) :
    ∃ F : M → ℂ, ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ, ℂ) ∞ F ∧ tsupport F ⊆ D.coord.source ∧
      EqOn (S.residual U) (F ∘ modelChartInverse D) (modelChartTarget D) ∧
      ∀ v : M → ℂ, ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ, ℂ) ∞ v →
        greenPair g μ A q u (dform u) v =
          (∫ x, F x * v x ∂μ) -
          ∫ z : E d, S.flux U 0 (euclideanCollar d (z, 0)) *
            v (modelChartInverse D (euclideanCollar d (z, 0))) := by
  have hFc : HasCompactSupport (S.residual U) :=
    hUc.mono' (fun y hy => S.residual_tsupport_subset U (subset_tsupport _ hy))
  obtain ⟨F, hF, hFs, hFr⟩ := exists_testTrace_of_modelChart (D := D) (G := univ)
    (fun _ _ => mem_univ _) (S.residual_smooth hU) hFc
    ((S.residual_tsupport_subset U).trans (hUs.trans S.ambient_sub))
  refine ⟨F, hF.1, hFs, hFr, fun v hv => ?_⟩
  obtain ⟨V, O₀, hV, hO₀, hKO₀, _, hVread⟩ :=
    exists_signed_modelChart_test D hv hUc (hUs.trans S.ambient_sub)
  let O := O₀ ∩ Metric.ball y₀ S.r
  have hO : IsOpen O := hO₀.inter Metric.isOpen_ball
  have hUO : tsupport U ⊆ O := fun y hy => ⟨hKO₀ hy, hUs hy⟩
  have hV'O : EqOn V (v ∘ modelChartInverse D) (O ∩ halfSpace (d + 1)) :=
    hVread.mono (show O ∩ halfSpace (d + 1) ⊆ O₀ ∩ halfSpace (d + 1) from
      inter_subset_inter_left _ inter_subset_left)
  rw [S.greenPair_formula hμ hu hv hsu hU hUc hV hO inter_subset_right hUO hUr hV'O]
  congr 1
  · have hFi (x : M) (hx : x ∉ D.coord.source) : F x * v x = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hFs h)), zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFi, integral_metricVolume_productChart hμ D]
    let f (y : E (d + 1)) := (S.density y : ℂ) * S.residual U y * V y
    have fh : (∫ y in modelChartInterior D, f y) = ∫ y in G9.up, f y := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero G9.isOpen_up.measurableSet
        (show modelChartInterior D ⊆ G9.up from fun _ hy => hy.2) ?_).symm
      intro y hy
      have hn : y ∉ tsupport U := fun h => hy.2 ⟨S.ambient_sub (hUs h), hy.1⟩
      have hzero := image_eq_zero_of_notMem_tsupport (fun h => hn (S.residual_tsupport_subset U h))
      simp [f, hzero]
    change (∫ y in G9.up, f y) = _
    rw [← fh]
    apply setIntegral_congr_fun (isOpen_modelChartInterior D).measurableSet
    intro y hy
    have hT := modelChartInterior_mem_target D hy
    have hf' : S.residual U y = F (modelChartInverse D y) := hFr hT
    by_cases hyU : y ∈ tsupport U
    · have hab : y ∈ Metric.ball y₀ S.r ∩ halfSpace (d + 1) :=
        ⟨hUs hyU, le_of_lt (show 0 < y 0 from hy.2)⟩
      have hρ := S.density_eq hab
      have hV' := hV'O (show y ∈ O ∩ halfSpace (d + 1) from ⟨hUO hyU, hab.2⟩)
      change f y = Real.sqrt (modelChartGram g D y).det • (F (modelChartInverse D y) * v (modelChartInverse D y))
      simp only [f, hρ, ← modelChartGram_eq_modelChartGramWithin g D hy, hf', hV', Complex.real_smul,
        Function.comp_apply, mul_assoc]
    · have hzero := image_eq_zero_of_notMem_tsupport (fun hh => hyU (S.residual_tsupport_subset U hh))
      have hf0 : F (modelChartInverse D y) = 0 := hf'.symm.trans hzero
      simp [f, hzero, hf0]
  · apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    let y := euclideanCollar d (z, 0)
    by_cases hy : y ∈ tsupport U
    · have hV' := hV'O (show y ∈ O ∩ halfSpace (d + 1) from ⟨hUO hy, show 0 ≤ y 0 by simp [y]⟩)
      exact congrArg (fun b => S.flux U 0 y * b) hV'
    · have hzero := image_eq_zero_of_notMem_tsupport (fun h => hy (S.flux_tsupport_subset U 0 h))
      change S.flux U 0 y * V y = S.flux U 0 y * v (modelChartInverse D y)
      simp [hzero]

/-- The actual strong source has the expected weighted coordinate (L^2) norm. -/
theorem source_norm_sq {μ : Measure M} (hμ : MetricVolume g μ)
    {U : E (d + 1) → ℂ} (hUs : tsupport U ⊆ Metric.ball y₀ S.r)
    {F : M → ℂ} (hF : MemLp F 2 μ) (hFs : tsupport F ⊆ D.coord.source)
    (hFr : EqOn (S.residual U) (F ∘ modelChartInverse D) (modelChartTarget D)) :
    ‖hF.toLp F‖ ^ 2 = ∫ y in G9.up, S.density y * ‖S.residual U y‖ ^ 2 := by
  rw [L2_norm_sq]
  have he : (∫ x, ‖hF.toLp F x‖ ^ 2 ∂μ) = ∫ x, ‖F x‖ ^ 2 ∂μ :=
    integral_congr_ae (hF.coeFn_toLp.mono fun x h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
  rw [he]
  have hFi (x : M) (hx : x ∉ D.coord.source) : ‖F x‖ ^ 2 = 0 := by
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hFs h))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFi, integral_metricVolume_productChart hμ D]
  let f (y : E (d + 1)) := S.density y * ‖S.residual U y‖ ^ 2
  have fh : (∫ y in modelChartInterior D, f y) = ∫ y in G9.up, f y := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero G9.isOpen_up.measurableSet
      (show modelChartInterior D ⊆ G9.up from fun _ hy => hy.2) ?_).symm
    intro y hy
    have hn : y ∉ tsupport U := fun h => hy.2 ⟨S.ambient_sub (hUs h), hy.1⟩
    have hzero := image_eq_zero_of_notMem_tsupport (fun h => hn (S.residual_tsupport_subset U h))
    simp [f, hzero]
  change _ = ∫ y in G9.up, f y
  rw [← fh]
  apply setIntegral_congr_fun (isOpen_modelChartInterior D).measurableSet
  intro y hy
  have hT := modelChartInterior_mem_target D hy
  have hf' : S.residual U y = F (modelChartInverse D y) := hFr hT
  by_cases hyU : y ∈ tsupport U
  · have hab : y ∈ Metric.ball y₀ S.r ∩ halfSpace (d + 1) :=
      ⟨hUs hyU, le_of_lt (show 0 < y 0 from hy.2)⟩
    have hρ := S.density_eq hab
    change Real.sqrt (modelChartGram g D y).det * ‖F (modelChartInverse D y)‖ ^ 2 = f y
    simp only [f, hρ, ← modelChartGram_eq_modelChartGramWithin g D hy, hf']
  · have hzero := image_eq_zero_of_notMem_tsupport (fun hh => hyU (S.residual_tsupport_subset U hh))
    have hf0 : F (modelChartInverse D y) = 0 := hf'.symm.trans hzero
    simp [f, hzero, hf0]

@[expose] def splitInverse (p : E d × ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (S.inverse (euclideanCollar d p)).submatrix Fin.succ Fin.succ

def splitNormalDrift (p : E d × ℝ) : ℂ :=
  -2 * (S.density (euclideanCollar d p) : ℂ)⁻¹ *
    magneticDensityDrift S.weightedInverse S.magnetic (euclideanCollar d p) 0

def splitTangentDrift (p : E d × ℝ) (i : Fin d) : ℂ :=
  (S.density (euclideanCollar d p) : ℂ)⁻¹ *
    magneticDensityDrift S.weightedInverse S.magnetic (euclideanCollar d p) i.succ

def splitPotential (p : E d × ℝ) : ℂ :=
  (S.density (euclideanCollar d p) : ℂ)⁻¹ *
    magneticDensityPotential S.weightedInverse (fun y => (S.density y : ℂ)) S.magnetic
      S.potential (euclideanCollar d p)

theorem weightedInverse_smooth (i j : Fin (d + 1)) :
    ContDiff ℝ ∞ (fun y => S.weightedInverse y i j) :=
  (Complex.ofRealCLM.contDiff.comp S.density_smooth).mul
    (Complex.ofRealCLM.contDiff.comp (S.inverse_smooth i j))

private theorem densityInv_smooth :
    ContDiff ℝ ∞ (fun y => (S.density y : ℂ)⁻¹) :=
  (Complex.ofRealCLM.contDiff.comp S.density_smooth).inv
    (fun y => Complex.ofReal_ne_zero.mpr (S.density_pos y).ne')

private theorem partialD_smooth {F : E (d + 1) → ℂ} (hF : ContDiff ℝ ∞ F) (i : Fin (d + 1)) :
    ContDiff ℝ ∞ (partialD i F) :=
  (hF.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

theorem splitInverse_smooth (i j : Fin d) : ContDiff ℝ ∞ (fun p => S.splitInverse p i j) :=
  (S.inverse_smooth i.succ j.succ).comp (euclideanCollar d).contDiff

private theorem drift_smooth (i : Fin (d + 1)) :
    ContDiff ℝ ∞ (fun y => magneticDensityDrift S.weightedInverse S.magnetic y i) := by
  unfold magneticDensityDrift
  exact ContDiff.sum fun j _ => (partialD_smooth (S.weightedInverse_smooth i j) j).add
    ((contDiff_const.mul (S.weightedInverse_smooth i j)).mul (S.magnetic_smooth j))

theorem splitNormalDrift_smooth : ContDiff ℝ ∞ S.splitNormalDrift :=
  ((contDiff_const.mul S.densityInv_smooth).mul (S.drift_smooth 0)).comp (euclideanCollar d).contDiff

theorem splitTangentDrift_smooth (i : Fin d) :
    ContDiff ℝ ∞ (fun p => S.splitTangentDrift p i) :=
  (S.densityInv_smooth.mul (S.drift_smooth i.succ)).comp (euclideanCollar d).contDiff

theorem splitPotential_smooth : ContDiff ℝ ∞ S.splitPotential := by
  unfold splitPotential
  apply (S.densityInv_smooth.comp (euclideanCollar d).contDiff).mul
  change ContDiff ℝ ∞ (magneticDensityPotential S.weightedInverse
    (fun y => (S.density y : ℂ)) S.magnetic S.potential ∘ euclideanCollar d)
  apply ContDiff.comp _ (euclideanCollar d).contDiff
  unfold magneticDensityPotential
  apply ((Complex.ofRealCLM.contDiff.comp S.density_smooth).mul S.potential_smooth).add
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (((S.weightedInverse_smooth i j).mul (S.magnetic_smooth i)).mul (S.magnetic_smooth j)).sub
    (contDiff_const.mul (partialD_smooth ((S.weightedInverse_smooth i j).mul (S.magnetic_smooth i)) j))

theorem residual_eq_split
    (hN : ∀ y ∈ modelChartTarget D, modelChartGramWithin g D y 0 0 = 1)
    (hOrth : ∀ y ∈ modelChartTarget D, ∀ i : Fin (d + 1), i ≠ 0 →
      modelChartGramWithin g D y 0 i = 0)
    {U : E (d + 1) → ℂ} (hU : ContDiff ℝ ∞ U) (p : E d × ℝ)
    (hp : euclideanCollar d p ∈ Metric.ball y₀ S.r ∩ halfSpace (d + 1)) :
    S.residual U (euclideanCollar d p) =
      complexSplitOperator ((S.splitInverse p).map (Complex.ofReal : ℝ → ℂ))
        (S.splitNormalDrift p) (S.splitTangentDrift p) (U ∘ euclideanCollar d) p.1 p.2 +
      S.splitPotential p * U (euclideanCollar d p) := by
  let y := euclideanCollar d p
  let G := modelChartGramWithin g D y
  have hy : y ∈ modelChartTarget D :=
    (modelChartTarget_eq D).symm ▸ ⟨S.ambient_sub hp.1, hp.2⟩
  have hGp : G.PosDef :=
    metricGramOfDerivative_posDef g _ (modelChartInverse_mfderivWithin_injective D hy)
  have hInv : S.inverse y = G⁻¹ := S.inverse_eq hp
  have hρ : (S.density y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (S.density_pos y).ne'
  have hres := magneticDensityResidual_eq_split hGp (hN y hy)
    (fun i => hOrth y hy i.succ (Fin.succ_ne_zero i)) S.weightedInverse
    (fun z => (S.density z : ℂ)) S.magnetic S.potential U p
    (fun i j => (S.weightedInverse_smooth i j).differentiable (by simp) y)
    (fun i => (S.magnetic_smooth i).differentiable (by simp) y)
    hU hρ (fun i j => by
      change (S.density y : ℂ) * (S.inverse y i j : ℂ) = (S.density y : ℂ) * (G⁻¹ i j : ℂ)
      rw [hInv])
  have hT : ((G.submatrix Fin.succ Fin.succ)⁻¹).map (Complex.ofReal : ℝ → ℂ) =
      (S.splitInverse p).map (Complex.ofReal : ℝ → ℂ) := by
    unfold splitInverse
    rw [show euclideanCollar d p = y from rfl, hInv, (inv_normalBlock hGp (hN y hy)
      (fun i => hOrth y hy i.succ (Fin.succ_ne_zero i))).2.2]
  have hn := congrArg (fun a : ℂ => (S.density y : ℂ)⁻¹ * a) hres
  rw [hT, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul] at hn
  exact hn

end SignedMagneticReads
end ChartResidual

/-- Reciprocal frequency used for the principal limit. -/
def reciprocalFrequency (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

theorem reciprocalFrequency_pos (k : ℕ) : 0 < reciprocalFrequency k :=
  inv_pos.mpr (by positivity)

theorem reciprocalFrequency_le_one (k : ℕ) : reciprocalFrequency k ≤ 1 := by
  unfold reciprocalFrequency
  have h : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  simpa only [inv_one] using inv_anti₀ (by norm_num : (0 : ℝ) < 1) h

theorem tendsto_reciprocalFrequency : Tendsto reciprocalFrequency atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem tendsto_exp_reciprocalFrequency {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    Tendsto (fun k => Real.exp (-δ * (t / reciprocalFrequency k))) atTop (𝓝 0) := by
  have hp : 0 < δ * t := mul_pos hδ ht
  apply Real.tendsto_exp_atBot.comp
  refine tendsto_atBot.2 fun b => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (-b / (δ * t))
  filter_upwards [eventually_ge_atTop N] with k hk
  have hl : -b / (δ * t) ≤ (k : ℝ) + 1 :=
    hN.trans (by exact_mod_cast (hk.trans (Nat.le_succ k)))
  have hb := (div_le_iff₀ hp).1 hl
  have he : -δ * (t / reciprocalFrequency k) = -(((k : ℝ) + 1) * (δ * t)) := by
    simp only [reciprocalFrequency, div_eq_mul_inv, inv_inv]
    ring
  rw [he]
  linarith

/-- A compactly supported strong residual bounded by (C h + C e^{-\delta t/h})
converges to zero in the weighted (L^2) norm on the positive half-space. -/
theorem tendsto_weighted_residual_square_integral
    {n : ℕ} [NeZero n] {K : Set (E n)} (hK : IsCompact K)
    (ρ : E n → ℝ) (hρ : Continuous ρ) (R : ℕ → E n → ℂ)
    (hR : ∀ k, Continuous (R k)) (hKz : ∀ k, ∀ y ∉ K, R k y = 0)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hres : ∀ k, ∀ y ∈ K, 0 < y 0 →
      ‖R k y‖ ≤ C * reciprocalFrequency k + C * Real.exp (-δ * (y 0 / reciprocalFrequency k))) :
    Tendsto (fun k => ∫ y in G9.up, ρ y * ‖R k y‖ ^ 2) atTop (𝓝 0) := by
  let μ := (volume : Measure (E n)).restrict G9.up
  obtain ⟨J, hJ⟩ := hK.exists_bound_of_continuousOn hρ.continuousOn
  let bound := K.indicator (fun _ : E n => max J 0 * (2 * C) ^ 2)
  have hbound : Integrable bound μ :=
    integrable_indicator_iff hK.measurableSet |>.2
      (integrableOn_const ((Measure.restrict_le_self K).trans_lt hK.measure_lt_top).ne)
  have hpos : ∀ᵐ y : E n ∂μ, 0 < y 0 := ae_restrict_mem G9.isOpen_up.measurableSet
  have hh := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k y => ρ y * ‖R k y‖ ^ 2) (f := fun _ => (0 : ℝ)) bound
    (fun k => (hρ.mul ((hR k).norm.pow 2)).aestronglyMeasurable) hbound ?_ ?_
  · simpa only [integral_zero] using hh
  · intro k
    filter_upwards [hpos] with y hy
    by_cases hyK : y ∈ K
    · have hρb : ‖ρ y‖ ≤ max J 0 := (hJ y hyK).trans (le_max_left J 0)
      have hs : Real.exp (-δ * (y 0 / reciprocalFrequency k)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le)
          (div_nonneg hy.le (reciprocalFrequency_pos k).le))
      have hRb : ‖R k y‖ ≤ 2 * C := (hres k y hyK hy).trans (by
        have h₁ := mul_le_mul_of_nonneg_left (reciprocalFrequency_le_one k) hC
        have h₂ := mul_le_mul_of_nonneg_left hs hC
        linarith)
      dsimp only [bound]
      rw [indicator_of_mem hyK, norm_mul, norm_pow, norm_norm]
      exact mul_le_mul hρb (pow_le_pow_left₀ (norm_nonneg _) hRb _)
        (pow_nonneg (norm_nonneg _) _) (le_max_right ..)
    · simp [bound, hyK, hKz k y hyK]
  · filter_upwards [hpos] with y hy
    by_cases hyK : y ∈ K
    · have ht : Tendsto (fun k => ‖R k y‖) atTop (𝓝 0) := by
        apply squeeze_zero (fun _ => norm_nonneg _) (fun k => hres k y hyK hy)
        simpa only [mul_zero, zero_add] using
          ((tendsto_const_nhds.mul tendsto_reciprocalFrequency).add
            (tendsto_const_nhds.mul (tendsto_exp_reciprocalFrequency hδ hy)))
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
        tendsto_const_nhds.mul (ht.pow 2)
    · simpa only [hKz _ y hyK, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

section PrincipalTrials

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
variable {D : ProductBoundaryChart (d + 1) M} {g : Metric (d + 1) M}
  {A : Form (d + 1) M} {q : M → ℂ} {y₀ : E (d + 1)}

namespace SignedMagneticReads

variable (S : SignedMagneticReads D g A q y₀)

@[expose] def signedLayerDomain : Set (E d × ℝ) := euclideanCollar d ⁻¹' Metric.ball y₀ S.r

@[expose] def signedFaceDomain : Set (E d) := (fun y => (y, (0 : ℝ))) ⁻¹' S.signedLayerDomain

theorem isOpen_signedLayerDomain : IsOpen S.signedLayerDomain :=
  Metric.isOpen_ball.preimage (euclideanCollar d).continuous

theorem isOpen_signedFaceDomain : IsOpen S.signedFaceDomain :=
  S.isOpen_signedLayerDomain.preimage (continuous_id'.prodMk continuous_const)

theorem signedFace_posDef (y : E d) (hy : y ∈ S.signedFaceDomain) :
    (S.splitInverse (y, 0)).PosDef := by
  let z := euclideanCollar d (y, 0)
  have hz : z ∈ Metric.ball y₀ S.r ∩ halfSpace (d + 1) :=
    ⟨hy, show 0 ≤ z 0 by simp [z]⟩
  have ht : z ∈ modelChartTarget D :=
    (modelChartTarget_eq D).symm ▸ ⟨S.ambient_sub hz.1, hz.2⟩
  have hp := metricGramOfDerivative_posDef g _ (modelChartInverse_mfderivWithin_injective D ht)
  change ((S.inverse z).submatrix Fin.succ Fin.succ).PosDef
  rw [S.inverse_eq hz]
  exact hp.inv.submatrix (Fin.succ_injective d)

@[expose] def principalLayerCoeffs {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    BoundaryLayerCoefficients ξ S.signedFaceDomain :=
  boundaryLayerCoeffsOfSplit S.splitInverse S.splitNormalDrift S.splitTangentDrift hξ
    S.isOpen_signedLayerDomain (fun _ h => h)
    (fun i j => (S.splitInverse_smooth i j).contDiffOn) S.splitNormalDrift_smooth.contDiffOn
    (fun i => (S.splitTangentDrift_smooth i).contDiffOn)
    (fun p _ i j => S.inverse_symm (euclideanCollar d p) i.succ j.succ)
    S.signedFace_posDef

@[expose] def principalTrial {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) (a : E d → ℂ)
    (η : ContDiffBump (0 : ℝ)) (k : ℕ) : E (d + 1) → ℂ :=
  (S.principalLayerCoeffs hξ).finiteWave a η 2 (reciprocalFrequency k) ∘ (euclideanCollar d).symm

theorem principalTrial_face {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) (a : E d → ℂ)
    (η : ContDiffBump (0 : ℝ)) (k : ℕ) (y : E d) :
    S.principalTrial hξ a η k (euclideanCollar d (y, 0)) =
      tangentialWave ξ (reciprocalFrequency k) y * a y := by
  simp only [principalTrial, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact (S.principalLayerCoeffs hξ).finiteWave_face a η (η.one_of_mem_closedBall
    (Metric.mem_closedBall_self η.rIn_pos.le)) 2 (reciprocalFrequency k) y

theorem principalTrial_support {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    {K : Set (E d)} (hK : IsCompact K) (hKU : K ⊆ S.signedFaceDomain)
    (a : E d → ℂ) (ha : ContDiffOn ℝ ∞ a S.signedFaceDomain) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (k : ℕ) :
    ContDiff ℝ ∞ (S.principalTrial hξ a η k) ∧ HasCompactSupport (S.principalTrial hξ a η k) ∧
      tsupport (S.principalTrial hξ a η k) ⊆ euclideanCollar d '' (K ×ˢ tsupport η) := by
  let B := S.principalLayerCoeffs hξ
  let h := reciprocalFrequency k
  have hW := B.finiteWave_contDiff S.isOpen_signedFaceDomain hK.isClosed hKU a ha ha0 η η.contDiff 2 h
  have hc := B.finiteWave_hasCompactSupport S.isOpen_signedFaceDomain hK a ha ha0 η η.hasCompactSupport 2 h
  have hs := B.finiteWave_tsupport_subset S.isOpen_signedFaceDomain hK.isClosed a ha ha0 η 2 h
  refine ⟨hW.comp (euclideanCollar d).symm.contDiff,
    hc.comp_homeomorph (euclideanCollar d).symm.toHomeomorph, ?_⟩
  intro y hy
  refine ⟨(euclideanCollar d).symm y, ?_, (euclideanCollar d).apply_symm_apply _⟩
  exact hs (tsupport_comp_subset_preimage _ (euclideanCollar d).symm.continuous hy)

theorem principalTrial_residual_integral_tendsto {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    {K : Set (E d)} (hK : IsCompact K) (hKU : K ⊆ S.signedFaceDomain)
    (a : E d → ℂ) (ha : ContDiffOn ℝ ∞ a S.signedFaceDomain) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (hrect : K ×ˢ tsupport η ⊆ S.signedLayerDomain)
    (hN : ∀ y ∈ modelChartTarget D, modelChartGramWithin g D y 0 0 = 1)
    (hOrth : ∀ y ∈ modelChartTarget D, ∀ i : Fin (d + 1), i ≠ 0 →
      modelChartGramWithin g D y 0 i = 0) :
    Tendsto (fun k => ∫ y in G9.up, S.density y * ‖S.residual (S.principalTrial hξ a η k) y‖ ^ 2)
      atTop (𝓝 0) := by
  have ht (p : E d × ℝ) (hp : p.2 ∈ Icc (0 : ℝ) η.rOut) : p.2 ∈ tsupport η := by
    rw [η.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hp.1]
    exact hp.2
  have hrect' : K ×ˢ Icc (0 : ℝ) η.rOut ⊆ S.signedLayerDomain :=
    fun p hp => hrect ⟨hp.1, ht p hp.2⟩
  obtain ⟨C, δ, hC, hδ, hb⟩ := exists_principal_finiteWave_residual_bound S.splitInverse
    S.splitNormalDrift S.splitTangentDrift S.splitPotential hξ S.isOpen_signedLayerDomain
    S.isOpen_signedFaceDomain (fun _ h => h)
    (fun i j => (S.splitInverse_smooth i j).contDiffOn) S.splitNormalDrift_smooth.contDiffOn
    (fun i => (S.splitTangentDrift_smooth i).contDiffOn) S.splitPotential_smooth.continuous.continuousOn
    (fun p _ i j => S.inverse_symm (euclideanCollar d p) i.succ j.succ)
    S.signedFace_posDef hK hKU a ha ha0 η hrect'
  let K' := euclideanCollar d '' (K ×ˢ tsupport η)
  have hK' : IsCompact K' := (hK.prod η.hasCompactSupport).image (euclideanCollar d).continuous
  have hsup (k : ℕ) := S.principalTrial_support hξ hK hKU a ha ha0 η k
  apply tendsto_weighted_residual_square_integral hK' S.density S.density_smooth.continuous
    (fun k => S.residual (S.principalTrial hξ a η k))
    (fun k => (S.residual_smooth (hsup k).1).continuous)
    (fun k y hy => image_eq_zero_of_notMem_tsupport
      (fun h => hy ((hsup k).2.2 (S.residual_tsupport_subset _ h)))) hC hδ
  rintro k _ ⟨p, hp, rfl⟩ hy
  have hpt : p.2 ∈ Icc (0 : ℝ) η.rOut := by
    have ht' := hp.2
    rw [η.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero,
      abs_of_nonneg (le_of_lt (show 0 < p.2 from hy))] at ht'
    exact ⟨(show 0 < p.2 from hy).le, ht'⟩
  rw [S.residual_eq_split hN hOrth (hsup k).1 p ⟨hrect hp, hpt.1⟩]
  have he : S.principalTrial hξ a η k ∘ euclideanCollar d =
      (S.principalLayerCoeffs hξ).finiteWave a η 2 (reciprocalFrequency k) := by
    ext z
    simp only [principalTrial, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [he]
  exact hb p hp.1 hpt (reciprocalFrequency k) (reciprocalFrequency_pos k) (reciprocalFrequency_le_one k)

end SignedMagneticReads
end PrincipalTrials

end SplitOperator

end LocalCalderon.GlobalN1
