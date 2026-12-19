module

public import Mathlib
public import Proof.LocalCalderon.GlobalElectricCapApprox

public section
noncomputable section
namespace LocalCalderon.GlobalN1

variable {V H F : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- A finite-dimensional compatibility obstruction can be canceled by a
linear combination of fixed test lifts, with a bound in the jet space.
The vector space of test lifts itself need not be complete. -/
theorem exists_bounded_compatibility_correction
    (jet : V →ₗ[ℂ] H) (obstruction : V →ₗ[ℂ] F) :
    ∃ (C : ℝ) (correction : LinearMap.range obstruction →ₗ[ℂ] V), 0 ≤ C ∧
      (∀ a, obstruction (correction a) = (a : F)) ∧
      ∀ a, ‖jet (correction a)‖ ≤ C * ‖(a : F)‖ := by
  have hsurj : LinearMap.range obstruction.rangeRestrict = ⊤ := by
    apply LinearMap.range_eq_top.2
    intro a
    obtain ⟨v, hv⟩ := a.property
    exact ⟨v, Subtype.ext hv⟩
  obtain ⟨correction, hc⟩ :=
    LinearMap.exists_rightInverse_of_surjective obstruction.rangeRestrict hsurj
  let T : LinearMap.range obstruction →L[ℂ] H :=
    LinearMap.toContinuousLinearMap (jet ∘ₗ correction)
  refine ⟨‖T‖, correction, T.opNorm_nonneg, ?_, fun a => T.le_opNorm a⟩
  intro a
  exact congrArg Subtype.val (LinearMap.congr_fun hc a)

/-- A closed-range Dirichlet operator admits corrections with norm controlled
by the size of each compatible residual. -/
theorem exists_norm_control_of_closed_range {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : E →L[ℂ] G) (hL : IsClosed (Set.range L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Set.range L, ∃ u : E, L u = y ∧ ‖u‖ ≤ C * ‖y‖ := by
  have : IsClosed ((LinearMap.range (L : E →ₗ[ℂ] G)) : Set G) := hL
  have : CompleteSpace (LinearMap.range (L : E →ₗ[ℂ] G)) := IsClosed.completeSpace_coe
  have hsurj : Function.Surjective L.rangeRestrict := by
    intro y
    obtain ⟨u, hu⟩ := y.property
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨C, hC, hsolve⟩ := L.rangeRestrict.exists_preimage_norm_le hsurj
  refine ⟨C, hC, fun y hy => ?_⟩
  obtain ⟨u, hu, hnorm⟩ := hsolve ⟨y, hy⟩
  exact ⟨u, congrArg Subtype.val hu, hnorm⟩

section SmoothLift

open Set MeasureTheory Filter FinAtlas
open LocalCalderon.Global.ElectricCap
open scoped ContDiff Manifold ENNReal Topology

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- Fredholm correction of supported smooth lifts for the actual magnetic
Dirichlet problem. The required finite compatibilities are linear in the
lift jet and the zero-trace correction is bounded by the weak residual. -/
theorem exists_solutionWithTrace_of_compatible_lift
    (𝒜 : FinAtlas (m + 1) M) {g : Metric (m + 1) M} {μ : Measure M} [IsFiniteMeasure μ]
    (hμ : MetricVolume g μ) {A : Form (m + 1) M} (hA : SmoothForm A)
    {q : M → ℂ} (hq : MemLp q ⊤ μ) {Λ : ℝ}
    (hc : 𝒜.Coeffs g μ A q Λ (eLpNorm q ⊤ μ).toReal) (Γ : Set M) :
    let X := Lp (Jet (m + 1)) 2 μ
    let H := 𝒜.H μ
    let B : X →L[ℂ] H →L[ℂ] ℂ :=
      hc.Bt.bilinearComp (ContinuousLinearMap.id ℂ X) H.subtypeL
    ∃ (r : ℕ) (P : (H →L[ℂ] ℂ) →L[ℂ] (Fin r → ℂ)) (C : ℝ), 0 < C ∧
      ∀ v : traceLifts (m := m) Γ, P (B (traceLiftJets 𝒜 μ Γ v)) = 0 →
        ∃ c : H, ‖c‖ ≤ C * ‖B (traceLiftJets 𝒜 μ Γ v)‖ ∧
          (𝒜.jet (uOf (c : X) + (v : M → ℂ))
            (fun y => 𝒜.DuOf (c : X) y + dform (v : M → ℂ) y) =ᵐ[μ]
              ⇑(traceLiftJets 𝒜 μ Γ v + (c : X))) ∧
          SolutionWithTrace g μ Γ A q
            (uOf (c : X) + (v : M → ℂ))
            (fun y => 𝒜.DuOf (c : X) y + dform (v : M → ℂ) y) v := by
  dsimp only
  let X := Lp (Jet (m + 1)) 2 μ
  let H := 𝒜.H μ
  let Y := H →L[ℂ] ℂ
  let : NormedAddCommGroup Y := inferInstanceAs (NormedAddCommGroup (↥(𝒜.H μ) →L[ℂ] ℂ))
  let : NormedSpace ℂ Y := inferInstanceAs (NormedSpace ℂ (↥(𝒜.H μ) →L[ℂ] ℂ))
  let B : X →L[ℂ] Y := hc.Bt.bilinearComp (ContinuousLinearMap.id ℂ X) H.subtypeL
  have hG : ∀ z : H, cG (m := m) Λ * ‖z‖ ^ 2 ≤
      (hc.BH z (𝒜.σ μ z)).re + CG (m := m) Λ (eLpNorm q ⊤ μ).toReal * ‖KH 𝒜 μ z‖ ^ 2 :=
    fun z => hc.garding (z : X)
  have hΛinv (x i j) := (hc.hΛ x i j).2.1
  have hK := 𝒜.isCompactOperator_KH hμ (manifoldRellich g hμ) hΛinv
  obtain ⟨r, -, z, -, -, -, -, -, -, hsolv⟩ :=
    bilinear_fredholm_alternative (𝒜.σ μ) (𝒜.σ_σ μ) hc.BH (KH 𝒜 μ)
      hK hc.cG_pos hc.CG_nonneg hG
  let E : Y →L[ℂ] (Fin r → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℂ ℂ (z i)
  let L : H →L[ℂ] Y := hc.BH
  have hR : Set.range L = ⋂ i, {ℓ : Y | ℓ (z i) = 0} := by
    ext ℓ
    change (∃ a : H, hc.BH a = ℓ) ↔ _
    simpa only [mem_iInter, mem_ofPred_eq, DFunLike.ext_iff] using hsolv ℓ
  have hRclosed : IsClosed (Set.range L) := by
    rw [hR]
    exact isClosed_iInter fun i => isClosed_eq (ContinuousLinearMap.apply ℂ ℂ (z i)).continuous
      continuous_const
  obtain ⟨C, hC, hpre⟩ := exists_norm_control_of_closed_range L hRclosed
  refine ⟨r, E, C, hC, fun v hv => ?_⟩
  let b := traceLiftJets 𝒜 μ Γ v
  have hcompat : -B b ∈ Set.range L := by
    rw [hR, mem_iInter]
    intro i
    have hi := congrFun (show E (B b) = 0 from hv) i
    change B b (z i) = 0 at hi
    simpa only [Set.mem_ofPred_eq, _root_.neg_apply, neg_eq_zero] using hi
  obtain ⟨c, hbc, hcn⟩ := hpre (-B b) hcompat
  let uC := uOf (c : X)
  let DuC := 𝒜.DuOf (c : X)
  let w := uC + (v : M → ℂ)
  let Dw : Form (m + 1) M := fun y => DuC y + dform (v : M → ℂ) y
  have hw : H1Zero uC DuC := 𝒜.h1Zero_of_mem_H hμ hΛinv c.2
  have hvb : (b : M → Jet (m + 1)) =ᵐ[μ] 𝒜.jet v (dform v) :=
    MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) v.2.1)
  have hjet : 𝒜.jet w Dw =ᵐ[μ] ⇑(b + (c : X)) := by
    filter_upwards [Lp.coeFn_add b (c : X), hvb] with y hsum hb
    rw [hsum, Pi.add_apply, hb, ← 𝒜.jet_of]
    ext o
    cases o <;> simp [jet, jetAt, w, Dw, uC, DuC, add_comm]
  have he (φ : testSub m M) : greenPair g μ A q w Dw φ = 0 := by
    let t : H := ⟨𝒜.ι μ φ, 𝒜.ι_mem_H μ φ⟩
    have hp : greenPair g μ A q w Dw φ = B (b + (c : X)) t := by
      rw [𝒜.greenPair_eq g μ]
      exact integral_congr_ae ((hjet.and (𝒜.coeFn_ι μ φ)).mono fun y hy => by
        change 𝒜.Epw g A q y (𝒜.jet w Dw y) (𝒜.jet φ (dform φ) y) = _
        rw [hy.1, ← hy.2]
        rfl)
    rw [hp, map_add, _root_.add_apply]
    change B b t + L c t = 0
    rw [hbc, _root_.neg_apply, add_neg_cancel]
  refine ⟨c, by simpa only [norm_neg] using hcn, hjet, v.2, ?_, ?_⟩
  · exact h2Trace_of_weak_lift hμ hA hq hw v.2.1 (fun φ hφ hφ₀ => he ⟨φ, hφ, hφ₀⟩)
  · exact fun φ hφ hφ₀ => he ⟨φ, hφ, hφ₀⟩

/-- A strong residual represented by an (L^2) source controls the weak
residual that appears in the Fredholm lift correction. -/
theorem traceLift_residual_norm_le
    (𝒜 : FinAtlas (m + 1) M) {g : Metric (m + 1) M} {μ : Measure M} [IsFiniteMeasure μ]
    {A : Form (m + 1) M} {q : M → ℂ} {Λ Q : ℝ}
    (hc : 𝒜.Coeffs g μ A q Λ Q) {Γ : Set M} (v : traceLifts (m := m) Γ)
    {F : M → ℂ} (hF : MemLp F 2 μ)
    (hres : ∀ φ : testSub m M,
      greenPair g μ A q v (dform v) φ = ∫ x, F x * (φ : M → ℂ) x ∂μ) :
    ‖(hc.Bt (traceLiftJets 𝒜 μ Γ v)).comp (𝒜.H μ).subtypeL‖ ≤
      ‖KH 𝒜 μ‖ * ‖hF.toLp F‖ := by
  let b := traceLiftJets 𝒜 μ Γ v
  let ℓ := (hc.Bt b).comp (𝒜.H μ).subtypeL
  have hvb : (b : M → Jet (m + 1)) =ᵐ[μ] 𝒜.jet v (dform v) :=
    MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) v.2.1)
  have he : ℓ = ellF 𝒜 μ hF := DFunLike.coe_injective
    (H_ext 𝒜 μ ℓ.continuous (ellF 𝒜 μ hF).continuous (fun φ => by
      rw [ellF_ι]
      refine Eq.trans ?_ (hres φ)
      rw [𝒜.greenPair_eq g μ]
      exact integral_congr_ae ((hvb.and (𝒜.coeFn_ι μ φ)).mono fun y hy => by
        change 𝒜.Epw g A q y (b y) ((𝒜.ι μ φ) y) =
          𝒜.Epw g A q y (𝒜.jet v (dform v) y) (𝒜.jet φ (dform φ) y)
        rw [hy.1, hy.2])))
  change ‖ℓ‖ ≤ _
  rw [he]
  let Fstar := (hF.star : MemLp (fun x => star (F x)) 2 μ).toLp _
  have hnorm : ‖Fstar‖ = ‖hF.toLp F‖ := by
    dsimp only [Fstar]
    rw [Lp.norm_toLp, Lp.norm_toLp,
      eLpNorm_congr_norm_ae hF.star.aestronglyMeasurable hF.aestronglyMeasurable
        (Eventually.of_forall fun x => norm_star (F x))]
  calc
    ‖ellF 𝒜 μ hF‖ ≤ ‖innerSL ℂ Fstar‖ * ‖KH 𝒜 μ‖ :=
      (innerSL ℂ Fstar).opNorm_comp_le (KH 𝒜 μ)
    _ = _ := by rw [innerSL_apply_norm, hnorm, mul_comm]

/-- Smooth lifts with the same trace under the measured boundary identification. -/
@[expose] def matchedLifts
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (m + 1)) N]
    [IsManifold (𝓡∂ (m + 1)) ∞ N] (Γ : Set M) (Δ : Set N) (ι : M → N) :
    Submodule ℂ (traceLifts (m := m) Γ × traceLifts (m := m) Δ) where
  carrier := {w | EqOn (w.1 : M → ℂ) ((w.2 : N → ℂ) ∘ ι) Γ}
  add_mem' := by
    intro u v hu hv x hx
    change (u.1 : M → ℂ) x + (v.1 : M → ℂ) x =
      (u.2 : N → ℂ) (ι x) + (v.2 : N → ℂ) (ι x)
    exact congrArg₂ (· + ·) (hu hx) (hv hx)
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro a u hu x hx
    change a * (u.1 : M → ℂ) x = a * (u.2 : N → ℂ) (ι x)
    exact congrArg (a * ·) (hu hx)

/-- Correct both prescribed smooth lifts in their shared trace space. The
space can record the boundary identification, so both corrected traces remain matched. -/
theorem exists_paired_compatible_lifts
    {V₁ V₂ X₁ X₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    {r₁ r₂ : ℕ} (matched : Submodule ℂ (V₁ × V₂))
    (J₁ : V₁ →ₗ[ℂ] X₁) (J₂ : V₂ →ₗ[ℂ] X₂)
    (P₁ : X₁ →L[ℂ] (Fin r₁ → ℂ)) (P₂ : X₂ →L[ℂ] (Fin r₂ → ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : matched, ∃ w : matched,
      P₁ (J₁ w.1.1) = 0 ∧ P₂ (J₂ w.1.2) = 0 ∧
      ‖(J₁ (w.1.1 - v.1.1), J₂ (w.1.2 - v.1.2))‖ ≤
        C * ‖(P₁ (J₁ v.1.1), P₂ (J₂ v.1.2))‖ := by
  let J := (J₁.prodMap J₂).comp matched.subtype
  let P := (P₁.toLinearMap.prodMap P₂.toLinearMap).comp J
  obtain ⟨C, R, hC, hR, hbound⟩ := exists_bounded_compatibility_correction J P
  refine ⟨C, hC, fun v => ?_⟩
  let d : LinearMap.range P := ⟨P v, LinearMap.mem_range_self P v⟩
  let w := v - R d
  have hw : P w = 0 := by
    rw [map_sub, hR d]
    exact sub_self _
  refine ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw, ?_⟩
  change ‖J (w - v)‖ ≤ C * ‖P v‖
  have hdiff : w - v = -(R d) := by dsimp only [w]; abel
  rw [hdiff, map_neg, norm_neg]
  exact hbound d

/-- A sequence of asymptotically compatible matched lifts can be made
compatible by a perturbation tending to zero in both jet norms. -/
theorem exists_paired_compatible_sequence
    {V₁ V₂ X₁ X₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    {r₁ r₂ : ℕ} (matched : Submodule ℂ (V₁ × V₂))
    (J₁ : V₁ →ₗ[ℂ] X₁) (J₂ : V₂ →ₗ[ℂ] X₂)
    (P₁ : X₁ →L[ℂ] (Fin r₁ → ℂ)) (P₂ : X₂ →L[ℂ] (Fin r₂ → ℂ))
    (v : ℕ → matched)
    (h₁ : Tendsto (fun k => P₁ (J₁ (v k).1.1)) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => P₂ (J₂ (v k).1.2)) atTop (𝓝 0)) :
    ∃ w : ℕ → matched, (∀ k, P₁ (J₁ (w k).1.1) = 0 ∧ P₂ (J₂ (w k).1.2) = 0) ∧
      Tendsto (fun k => J₁ (w k).1.1 - J₁ (v k).1.1) atTop (𝓝 0) ∧
      Tendsto (fun k => J₂ (w k).1.2 - J₂ (v k).1.2) atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := exists_paired_compatible_lifts matched J₁ J₂ P₁ P₂
  choose w hw₁ hw₂ hwC using fun k => hc (v k)
  have hpair : Tendsto (fun k => (P₁ (J₁ (v k).1.1), P₂ (J₂ (v k).1.2))) atTop (𝓝 0) :=
    h₁.prodMk_nhds h₂
  have hbound : Tendsto (fun k => C * ‖(P₁ (J₁ (v k).1.1), P₂ (J₂ (v k).1.2))‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul hpair.norm
  refine ⟨w, fun k => ⟨hw₁ k, hw₂ k⟩, ?_, ?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hbound
    intro k
    rw [← map_sub]
    exact le_trans (norm_fst_le (J₁ ((w k).1.1 - (v k).1.1), J₂ ((w k).1.2 - (v k).1.2))) (hwC k)
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hbound
    intro k
    rw [← map_sub]
    exact le_trans (norm_snd_le (J₁ ((w k).1.1 - (v k).1.1), J₂ ((w k).1.2 - (v k).1.2))) (hwC k)

end SmoothLift

/-- Bilinear pairings of waves are stable under errors tending to zero in
jet norm when the scaled jet norms stay bounded. -/
theorem scaled_bilinear_error_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : X →L[ℂ] X →L[ℂ] ℂ) (x y e f : X) {h C : ℝ} (hh : 0 ≤ h)
    (hh₁ : h ≤ 1) (hx : h * ‖x‖ ≤ C) (hy : h * ‖y‖ ≤ C) :
    ‖(h : ℂ) * (B (x + e) (y + f) - B x y)‖ ≤
      ‖B‖ * (C * ‖f‖ + C * ‖e‖ + ‖e‖ * ‖f‖) := by
  have hb (u v : X) : ‖B u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ :=
    ((B u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg _))
  have heq : B (x + e) (y + f) - B x y = B x f + B e y + B e f := by
    simp only [map_add, _root_.add_apply]
    abel
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
  calc
    h * ‖B x f + B e y + B e f‖ ≤ h * (‖B x f‖ + ‖B e y‖ + ‖B e f‖) :=
      mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hh
    _ ≤ h * (‖B‖ * ‖x‖ * ‖f‖ + ‖B‖ * ‖e‖ * ‖y‖ + ‖B‖ * ‖e‖ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hb x f) (hb e y)) (hb e f)) hh
    _ = ‖B‖ * ((h * ‖x‖) * ‖f‖ + (h * ‖y‖) * ‖e‖ + h * (‖e‖ * ‖f‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hy (norm_nonneg _)))
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hh₁ (mul_nonneg (norm_nonneg e) (norm_nonneg f))))
      B.opNorm_nonneg

open Filter
open scoped Topology

theorem tendsto_scaled_bilinear_error {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (B : X →L[ℂ] X →L[ℂ] ℂ) (x y x' y' : ℕ → X)
    (h : ℕ → ℝ) (C : ℝ) (hh : ∀ k, 0 ≤ h k) (hh₁ : ∀ k, h k ≤ 1)
    (hx : ∀ k, h k * ‖x k‖ ≤ C) (hy : ∀ k, h k * ‖y k‖ ≤ C)
    (he : Filter.Tendsto (fun k => x' k - x k) Filter.atTop (𝓝 0))
    (hf : Filter.Tendsto (fun k => y' k - y k) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => (h k : ℂ) * (B (x' k) (y' k) - B (x k) (y k)))
      Filter.atTop (𝓝 0) := by
  have hbound : Filter.Tendsto
      (fun k => ‖B‖ * (C * ‖y' k - y k‖ + C * ‖x' k - x k‖ +
        ‖x' k - x k‖ * ‖y' k - y k‖)) Filter.atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero, add_zero] using
      tendsto_const_nhds.mul
        (((tendsto_const_nhds.mul hf.norm).add (tendsto_const_nhds.mul he.norm)).add
          (he.norm.mul hf.norm))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hbound
  intro k
  simpa only [add_sub_cancel] using
    scaled_bilinear_error_le B (x k) (y k) (x' k - x k) (y' k - y k)
      (hh k) (hh₁ k) (hx k) (hy k)

end LocalCalderon.GlobalN1
