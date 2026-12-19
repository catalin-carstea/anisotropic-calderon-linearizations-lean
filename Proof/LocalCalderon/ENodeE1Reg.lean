module

public import Proof.LocalCalderon.ENodeE1Product
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

/-! # Joint `H²` regularity of the mixed solution in product coordinates, and integration by
parts for weak derivatives on the product (node E1 infrastructure).

* `mixed_h2`: a mixed solution `H` of `A_{1,x}H = 0`, `A_{2,y}ᵀH = B_yᵀG` on an open set of
  `Ω × Ω` away from the diagonal has weak derivatives `DH`, `D2H` in `L²_loc`, in the coordinates
  of `P n` (the form of `TraceRest` (a)).  Route: divide by the principal factors, add the two
  equations to an equation for the block operator on `E (n+n)`, apply `interiorH2`, and transport
  along the measure preserving equivalence `pe`.
* `ibp_weakP`, `ibp_fderivP`: integration by parts against complex `C_c^∞` test functions.
-/

@[expose] public section
open Set MeasureTheory TopologicalSpace Filter LocalCalderon LocalCalderon.Thm21 LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal
noncomputable section
namespace LocalCalderon.Thm21.ENodeE1Reg
variable {n : ℕ}

instance instAddHaarP : (volume : Measure (P n)).IsAddHaarMeasure := by
  show (volume.prod volume : Measure (E n × E n)).IsAddHaarMeasure
  infer_instance

/-- Precomposition with `pe`. -/
def precG (n : ℕ) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    (E (n + n) →L[ℝ] G) →L[ℝ] (P n →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ (P n) (E (n + n)) G).flip (pe n : P n →L[ℝ] E (n + n))

theorem precG_apply (n : ℕ) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E (n + n) →L[ℝ] G) : precG n G T = T.comp (pe n : P n →L[ℝ] E (n + n)) := rfl

def precP (n : ℕ) : (E (n + n) →L[ℝ] ℂ) →L[ℝ] (P n →L[ℝ] ℂ) := precG n ℂ

def precP2 (n : ℕ) : (E (n + n) →L[ℝ] E (n + n) →L[ℝ] ℂ) →L[ℝ] (P n →L[ℝ] P n →L[ℝ] ℂ) :=
  precG n (P n →L[ℝ] ℂ) ∘L
    ContinuousLinearMap.compL ℝ (E (n + n)) (E (n + n) →L[ℝ] ℂ) (P n →L[ℝ] ℂ) (precP n)

theorem precP2_apply (n : ℕ) (T : E (n + n) →L[ℝ] E (n + n) →L[ℝ] ℂ) :
    precP2 n T = ((precP n).comp T).comp (pe n : P n →L[ℝ] E (n + n)) := rfl

theorem memLp_transport {F : Type*} [NormedAddCommGroup F] {Ω : Set (P n)} {f : E (n + n) → F}
    (hf : L2Loc ((pe n).symm ⁻¹' Ω) f) {Q : Set (P n)} (hQ : Q ⊆ Ω) (hQc : IsCompact Q) :
    MemLp (fun p => f (pe n p)) 2 (volume.restrict Q) := by
  have hKc : IsCompact ((pe n) '' Q) := hQc.image (pe n).continuous
  have hKΩ : (pe n) '' Q ⊆ (pe n).symm ⁻¹' Ω := by
    rintro _ ⟨p, hp, rfl⟩
    simpa using hQ hp
  have h1 := hf _ hKΩ hKc
  have hemb : MeasurableEmbedding (pe n) := (pe n).toHomeomorph.measurableEmbedding
  have hmp := (pe_measurePreserving (n := n)).restrict_preimage_emb hemb ((pe n) '' Q)
  rw [(pe n).injective.preimage_image] at hmp
  exact h1.comp_measurePreserving hmp


open LocalCalderon.Thm21.ENodeE1Product

/-- Add the two normalized factor equations using specified principal
multipliers. The resulting product operator and source retain these multipliers. -/
theorem sum_veryWeak_with_coefficients {L₁ L₂ : Op n} {U : Opens (E n)}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U)
    {κ₁ κ₂ : E n → ℂ} (hκ₁ : ContDiffOn ℝ ∞ κ₁ U) (hκ₁0 : ∀ x ∈ U, κ₁ x ≠ 0)
    (hκ₂ : ContDiffOn ℝ ∞ κ₂ U) (hκ₂0 : ∀ x ∈ U, κ₂ x ≠ 0)
    {m₁ m₂ : E n → Matrix (Fin n) (Fin n) ℝ}
    (hm₁ : SmoothElliptic U m₁) (hm₂ : SmoothElliptic U m₂)
    (hN₁ : ∀ x ∈ U, (Nrm κ₁ L₁).a x = cplx (m₁ x))
    (hN₂ : ∀ x ∈ U, (Nrm κ₂ (Lt L₂)).a x = cplx (m₂ x)) {O : Set (P n)} (hO : IsOpen O)
    (hsub : O ⊆ (U : Set (E n)) ×ˢ (U : Set (E n))) {H src : P n → ℂ}
    (hH : L2LocOn O H) (hsrc : L2LocOn O src)
    (heq : ∀ φ, TestOn O φ → (∫ p, H p * inX L₁.appT φ p = 0) ∧
      (∫ p, H p * inY L₂.app φ p = ∫ p, src p * φ p)) :
    let S := SumOp (Nrm κ₁ L₁) (Nrm κ₂ (Lt L₂))
    let Ω := (pe n).symm ⁻¹' O
    let f := fun w => src ((pe n).symm w) * (κ₂ (proj2 w))⁻¹
    S.Admissible Ω ∧ L2Loc Ω f ∧ VeryWeakSol S Ω (fun w => H ((pe n).symm w)) f := by
  have hU : IsOpen (U : Set (E n)) := U.isOpen
  have hLt := Lt_admissible hU h₂
  have ha₁ (i k : Fin n) : ContDiffOn ℝ ∞ (fun x => (Nrm κ₁ L₁).a x i k) U := by
    simpa [Nrm, Matrix.smul_apply] using (hκ₁.inv hκ₁0).mul (h₁.1 i k)
  have ha₂ (i k : Fin n) : ContDiffOn ℝ ∞ (fun x => (Nrm κ₂ (Lt L₂)).a x i k) U := by
    simpa [Nrm, Matrix.smul_apply] using (hκ₂.inv hκ₂0).mul (hLt.1 i k)
  have hb₁ (i : Fin n) : ContDiffOn ℝ ∞ (fun x => (Nrm κ₁ L₁).b x i) U :=
    (hκ₁.inv hκ₁0).mul (h₁.2.1 i)
  have hb₂ (i : Fin n) : ContDiffOn ℝ ∞ (fun x => (Nrm κ₂ (Lt L₂)).b x i) U :=
    (hκ₂.inv hκ₂0).mul (hLt.2.1 i)
  have hc₁ : LInfLoc U (Nrm κ₁ L₁).c := LInfLoc.cmul h₁.2.2.1 (hκ₁.inv hκ₁0).continuousOn
  have hc₂ : LInfLoc U (Nrm κ₂ (Lt L₂)).c := LInfLoc.cmul hLt.2.2.1 (hκ₂.inv hκ₂0).continuousOn
  set N₁ : Op n := Nrm κ₁ L₁ with hN₁def
  set N₂ : Op n := Nrm κ₂ (Lt L₂) with hN₂def
  set Ω' : Set (E (n + n)) := (pe n).symm ⁻¹' O with hΩ'def
  have hΩ'o : IsOpen Ω' := hO.preimage (pe n).symm.continuous
  have hΩ₁ : ∀ w ∈ Ω', proj1 w ∈ (U : Set (E n)) := fun w hw => (hsub hw).1
  have hΩ₂ : ∀ w ∈ Ω', proj2 w ∈ (U : Set (E n)) := fun w hw => (hsub hw).2
  obtain ⟨hSa, hSb, hSc⟩ := SumOp_smooth N₁ N₂ hΩ₁ hΩ₂ ha₁ hb₁ hc₁ ha₂ hb₂ hc₂
  obtain ⟨m, hm, ham⟩ := SumOp_elliptic N₁ N₂ m₁ m₂ hΩ₁ hΩ₂ hm₁ hm₂ hN₁ hN₂
  set S : Op (n + n) := SumOp N₁ N₂ with hSdef
  have hSadm : S.Admissible Ω' :=
    ⟨hSa, hSb, hSc, fun _ => 1, m, contDiff_const.contDiffOn, fun _ _ => one_ne_zero, hm,
      fun w hw => by rw [ham w hw, one_smul]⟩
  have hemb : MeasurableEmbedding (pe n) := (pe n).toHomeomorph.measurableEmbedding
  have hL2 : L2Loc Ω' (fun w => H ((pe n).symm w)) := transport_l2 hH
  -- L² of the source
  have hf2 : L2Loc Ω' (fun w => src ((pe n).symm w) * (κ₂ (proj2 w))⁻¹) := by
    have hsrc' : L2Loc Ω' (fun w => src ((pe n).symm w)) := transport_l2 hsrc
    intro K hKΩ hKc
    have hcont : ContinuousOn (fun w : E (n + n) => (κ₂ (proj2 w))⁻¹) K := by
      refine ContinuousOn.inv₀ ?_ (fun w hw => hκ₂0 _ (hΩ₂ w (hKΩ hw)))
      exact hκ₂.continuousOn.comp (contDiff_proj2.continuous.continuousOn)
        (fun w hw => hΩ₂ w (hKΩ hw))
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont
    refine MemLp.of_le_mul (c := |C|) (hsrc' K hKΩ hKc) ?_ ?_
    · exact ((hsrc' K hKΩ hKc).aestronglyMeasurable).mul
        ((hcont.aestronglyMeasurable hKc.isClosed.measurableSet))
    · refine (ae_restrict_iff' hKc.isClosed.measurableSet).2 (Eventually.of_forall fun w hw => ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC w hw).trans (le_abs_self C)) (norm_nonneg _)
  refine ⟨hSadm, hf2, hL2, ?_⟩
  intro φ' hφ' hφ'c hφ's
  set φ : P n → ℂ := φ' ∘ (pe n) with hφdef
  have hφeq : φ' = φ ∘ (pe n).symm := by
    funext w; simp [hφdef]
  have hT : TestOn O φ := testTransport (Ω := O) hφ' hφ'c hφ's
  obtain ⟨hφ, hφc, hφs⟩ := hT
  have hs1 : ∀ p ∈ tsupport φ, p.1 ∈ (U : Set (E n)) := fun p hp => (hsub (hφs hp)).1
  have hs2 : ∀ p ∈ tsupport φ, p.2 ∈ (U : Set (E n)) := fun p hp => (hsub (hφs hp)).2
  have hpt : ∀ p, S.appT φ' (pe n p) = inX N₁.appT φ p + inY N₂.appT φ p := by
    intro p
    by_cases hp : p ∈ tsupport φ
    · rw [hφeq]
      exact sum_appT_main N₁ N₂ hU hU ha₁ hb₁ ha₂ hb₂ hφ (hs1 p hp) (hs2 p hp)
    · obtain ⟨z1, z2, z3⟩ := sum_appT_zero N₁ N₂ (notMem_tsupport_iff_eventuallyEq.mp hp)
      rw [hφeq, z1, z2, z3]; simp
  set ψ₁ : P n → ℂ := fun p => (κ₁ p.1)⁻¹ * φ p with hψ₁
  set ψ₂ : P n → ℂ := fun p => (κ₂ p.2)⁻¹ * φ p with hψ₂
  have hψ₁t : TestOn O ψ₁ := by
    have hO' : IsOpen (Prod.fst ⁻¹' (U : Set (E n)) : Set (P n)) := hU.preimage continuous_fst
    refine ⟨contDiff_inv_mul (κ := fun p : P n => κ₁ p.1) hO'
      (hκ₁.comp contDiff_fst.contDiffOn (fun q hq => hq)) (fun q hq => hκ₁0 _ hq) hφ
      (fun p hp => hs1 p hp), hφc.mul_left, ?_⟩
    exact (tsupport_mul_subset_right).trans hφs
  have hψ₂t : TestOn O ψ₂ := by
    have hO' : IsOpen (Prod.snd ⁻¹' (U : Set (E n)) : Set (P n)) := hU.preimage continuous_snd
    refine ⟨contDiff_inv_mul (κ := fun p : P n => κ₂ p.2) hO'
      (hκ₂.comp contDiff_snd.contDiffOn (fun q hq => hq)) (fun q hq => hκ₂0 _ hq) hφ
      (fun p hp => hs2 p hp), hφc.mul_left, ?_⟩
    exact (tsupport_mul_subset_right).trans hφs
  have eX : ∀ p, inX N₁.appT φ p = inX L₁.appT ψ₁ p := by
    intro p
    simp only [inX]
    rw [hN₁def, Nrm_appT]
  have eY : ∀ p, inY N₂.appT φ p = inY L₂.app ψ₂ p := by
    intro p
    obtain ⟨x, y⟩ := p
    simp only [inY]
    rw [hN₂def, Nrm_appT]
    have hv : ContDiff ℝ ∞ (fun y' : E n => φ (x, y')) :=
      hφ.comp (contDiff_const.prodMk contDiff_id)
    have hvs : tsupport (fun y' : E n => (φ (x, y'))) ⊆ (U : Set (E n)) := fun y' hy' =>
      hs2 _ (tsupport_slice_snd_subset x hy')
    have := Op.appT_Lt L₂ hU h₂.1 h₂.2.1
      (contDiff_inv_mul (κ := κ₂) hU hκ₂ hκ₂0 hv hvs)
      (fun y' hy' => hvs ((tsupport_mul_subset_right) hy')) y
    exact this
  have iX := integrable_inX N₁ hU ha₁ hb₁ hc₁ hH hφ hφc hφs hs1
  have iY := integrable_inY N₂ hU ha₂ hb₂ hc₂ hH hφ hφc hφs hs2
  have e0 := (heq ψ₁ hψ₁t).1
  have e1 := (heq ψ₂ hψ₂t).2
  calc ∫ w, H ((pe n).symm w) * S.appT φ' w
      = ∫ p, H ((pe n).symm (pe n p)) * S.appT φ' (pe n p) :=
        (pe_measurePreserving.integral_comp hemb (fun w => H ((pe n).symm w) * S.appT φ' w)).symm
    _ = ∫ p, (H p * inX N₁.appT φ p + H p * inY N₂.appT φ p) := by
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [ContinuousLinearEquiv.symm_apply_apply, hpt p, mul_add]
    _ = (∫ p, H p * inX N₁.appT φ p) + ∫ p, H p * inY N₂.appT φ p := integral_add iX iY
    _ = ∫ p, src p * ψ₂ p := by
        have a1 : ∫ p, H p * inX N₁.appT φ p = ∫ p, H p * inX L₁.appT ψ₁ p := by
          simp only [eX]
        have a2 : ∫ p, H p * inY N₂.appT φ p = ∫ p, H p * inY L₂.app ψ₂ p := by
          simp only [eY]
        rw [a1, a2, e0, e1, zero_add]
    _ = ∫ w, src ((pe n).symm w) * (κ₂ (proj2 w))⁻¹ * φ' w := by
        rw [← pe_measurePreserving.integral_comp hemb
          (fun w => src ((pe n).symm w) * (κ₂ (proj2 w))⁻¹ * φ' w)]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [ContinuousLinearEquiv.symm_apply_apply, proj2_pe, hψ₂, hφdef, Function.comp]
        ring

theorem memLp_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {α : Type*} [MeasurableSpace α] {μ : Measure α} (L : F →L[ℝ] G) {f : α → F}
    (hf : MemLp f 2 μ) : MemLp (fun x => L (f x)) 2 μ :=
  MemLp.of_le_mul (c := ‖L‖) hf (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => L.le_opNorm _)

/-- The sum of the two normalized equations is an inhomogeneous equation for the sum operator,
with source `src / κ₂`. -/
theorem sum_veryWeak {L₁ L₂ : Op n} {U : Opens (E n)} (h₁ : L₁.Admissible U)
    (h₂ : L₂.Admissible U) {O : Set (P n)} (hO : IsOpen O)
    (hsub : O ⊆ (U : Set (E n)) ×ˢ (U : Set (E n))) {H src : P n → ℂ}
    (hH : L2LocOn O H) (hsrc : L2LocOn O src)
    (heq : ∀ φ, TestOn O φ → (∫ p, H p * inX L₁.appT φ p = 0) ∧
      (∫ p, H p * inY L₂.app φ p = ∫ p, src p * φ p)) :
    ∃ (Sop : Op (n + n)) (κ₂ : E n → ℂ), Sop.Admissible ((pe n).symm ⁻¹' O) ∧
      ContDiffOn ℝ ∞ κ₂ U ∧ (∀ x ∈ U, κ₂ x ≠ 0) ∧
      L2Loc ((pe n).symm ⁻¹' O) (fun w => src ((pe n).symm w) * (κ₂ (proj2 w))⁻¹) ∧
      VeryWeakSol Sop ((pe n).symm ⁻¹' O) (fun w => H ((pe n).symm w))
        (fun w => src ((pe n).symm w) * (κ₂ (proj2 w))⁻¹) := by
  have hU : IsOpen (U : Set (E n)) := U.isOpen
  obtain ⟨κ₁, hκ₁, hκ₁0, _, _, _, m₁, hm₁, hN₁⟩ := Nrm_data h₁
  obtain ⟨κ₂, hκ₂, hκ₂0, _, _, _, m₂, hm₂, hN₂⟩ := Nrm_data (Lt_admissible hU h₂)
  obtain ⟨hS,hf,hEq⟩ := sum_veryWeak_with_coefficients h₁ h₂ hκ₁ hκ₁0 hκ₂ hκ₂0
    hm₁ hm₂ hN₁ hN₂ hO hsub hH hsrc heq
  exact ⟨_, κ₂, hS, hκ₂, hκ₂0, hf, hEq⟩

#print axioms sum_veryWeak_with_coefficients
#print axioms sum_veryWeak

/-- **Joint `H²_loc` regularity of the mixed solution** on an open set of the product away from
the diagonal, in the product coordinates `P n` (the form of `TraceRest` (a)). -/
theorem mixed_h2 (S : Geom.Setting n) {O : Set (P n)} (hO : IsOpen O)
    (hsub : O ⊆ ((S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n))) ∩ offDiag) {H : P n → ℂ}
    (hH : WeakMixed S.L₁ S.L₂ S.B O S.G H) :
    ∃ (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ),
      (∀ Q ⊆ O, IsCompact Q → MemLp H 2 (volume.restrict Q) ∧
        MemLp DH 2 (volume.restrict Q) ∧ MemLp D2H 2 (volume.restrict Q)) ∧
      TauCeti.HasWeakFDerivOn volume ⟨O, hO⟩ H DH ∧
      TauCeti.HasWeakFDerivOn volume ⟨O, hO⟩ DH D2H := by
  obtain ⟨hL2, hsrc, heq⟩ := mixed_has_source S (Ω := O) (hsub.trans fun p hp => hp) hH
  obtain ⟨Sop, κ₂, hadm, -, -, hf2, hvws⟩ :=
    sum_veryWeak S.adm₁ S.adm₂ hO (fun p hp => (hsub hp).1) hL2 hsrc heq
  obtain ⟨Du, D2u, hH2, -⟩ := interiorH2 (n + n) Sop ⟨(pe n).symm ⁻¹' O,
    hO.preimage (pe n).symm.continuous⟩ hadm _ _ hf2 hvws
  obtain ⟨⟨hu2, hDu2, hDu⟩, hD2u2, hD2u⟩ := hH2
  have hmaps : MapsTo (pe n) O ((pe n).symm ⁻¹' O) := fun p hp => by simpa using hp
  have hcomp : (fun w => H ((pe n).symm w)) ∘ (pe n) = H := by
    funext p; simp
  refine ⟨fun p => precP n (Du (pe n p)), fun p => precP2 n (D2u (pe n p)), ?_, ?_, ?_⟩
  · intro Q hQ hQc
    refine ⟨?_, ?_, ?_⟩
    · have := memLp_transport hu2 hQ hQc
      simpa using this
    · exact memLp_clm (precP n) (memLp_transport hDu2 hQ hQc)
    · have h2 := memLp_transport hD2u2 hQ hQc
      have h3 := memLp_clm (F := E (n + n) →L[ℝ] E (n + n) →L[ℝ] ℂ)
        (G := P n →L[ℝ] P n →L[ℝ] ℂ) (precP2 n) h2
      exact h3
  · have := TauCeti.HasWeakFDerivOn.comp_continuousLinearEquiv (μ := (volume : Measure (P n)))
      (U := ⟨O, hO⟩) hDu (pe n)
      pe_measurePreserving hmaps
    rw [hcomp] at this
    exact this
  · have h1 := hD2u.clm_comp (precP n)
    have := TauCeti.HasWeakFDerivOn.comp_continuousLinearEquiv (μ := (volume : Measure (P n)))
      (U := ⟨O, hO⟩) h1 (pe n)
      pe_measurePreserving hmaps
    exact this


theorem integrable_mul_csP {u : P n → ℂ} {V : Set (P n)} (hu : LocallyIntegrableOn u V volume)
    {X : P n → ℂ} (hX : Continuous X) (hXc : HasCompactSupport X) (hXV : tsupport X ⊆ V) :
    Integrable (fun x => u x * X x) volume := by
  have hK : IsCompact (tsupport X) := hXc
  have h1 : IntegrableOn u (tsupport X) volume := (hu.mono_set hXV).integrableOn_isCompact hK
  have h2 := h1.mul_continuousOn hX.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport X) ?_).1 h2
  intro x hx
  exact subset_tsupport X (right_ne_zero_of_mul hx)

theorem ibp_weakP {V : TopologicalSpace.Opens (P n)} {u u' : P n → ℂ} {v : P n}
    (h : TauCeti.HasWeakLineDerivOn volume V u u' v) {θ : P n → ℂ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθV : tsupport θ ⊆ V) :
    ∫ x, u x * fderiv ℝ θ x v = -∫ x, u' x * θ x := by
  have hu := h.locallyIntegrableOn
  have hu' := h.locallyIntegrableOn_deriv
  have hiff := (TauCeti.hasWeakLineDerivOn_iff (μ := volume) (Ω := V) (v := v) (u := u) (u' := u')
    hu hu').1 h
  -- real and imaginary parts of the test function
  have hRe : ContDiff ℝ ∞ (fun x => (θ x).re) := Complex.reCLM.contDiff.comp hθ
  have hIm : ContDiff ℝ ∞ (fun x => (θ x).im) := Complex.imCLM.contDiff.comp hθ
  have sRe : HasCompactSupport (fun x => (θ x).re) := hθc.comp_left (g := Complex.re) (by simp)
  have sIm : HasCompactSupport (fun x => (θ x).im) := hθc.comp_left (g := Complex.im) (by simp)
  have tRe : tsupport (fun x => (θ x).re) ⊆ V := (closure_mono (fun x hx => by
    intro h0; apply hx; simp [h0])).trans hθV
  have tIm : tsupport (fun x => (θ x).im) ⊆ V := (closure_mono (fun x hx => by
    intro h0; apply hx; simp [h0])).trans hθV
  have e1 := hiff _ hRe sRe tRe
  have e2 := hiff _ hIm sIm tIm
  have dθ : ∀ x, DifferentiableAt ℝ θ x := fun x => (hθ.differentiable (by simp)) x
  have lRe : ∀ x, lineDeriv ℝ (fun x => (θ x).re) x v = (fderiv ℝ θ x v).re := by
    intro x
    have hd : HasFDerivAt (fun x => (θ x).re) (Complex.reCLM.comp (fderiv ℝ θ x)) x :=
      Complex.reCLM.hasFDerivAt.comp x (dθ x).hasFDerivAt
    rw [(hd.differentiableAt).lineDeriv_eq_fderiv, hd.fderiv]
    simp
  have lIm : ∀ x, lineDeriv ℝ (fun x => (θ x).im) x v = (fderiv ℝ θ x v).im := by
    intro x
    have hd : HasFDerivAt (fun x => (θ x).im) (Complex.imCLM.comp (fderiv ℝ θ x)) x :=
      Complex.imCLM.hasFDerivAt.comp x (dθ x).hasFDerivAt
    rw [(hd.differentiableAt).lineDeriv_eq_fderiv, hd.fderiv]
    simp
  simp only [lRe, lIm, Complex.real_smul] at e1 e2
  -- integrability
  have cdθ : Continuous (fun x => fderiv ℝ θ x v) :=
    (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
  have sdθ : HasCompactSupport (fun x => fderiv ℝ θ x v) := by
    have := (hθc.fderiv (𝕜 := ℝ))
    exact this.comp_left (g := fun L : P n →L[ℝ] ℂ => L v) (by simp)
  have tdθ : tsupport (fun x => fderiv ℝ θ x v) ⊆ V :=
    (closure_minimal (fun x hx => tsupport_fderiv_subset ℝ
      (subset_tsupport _ (fun h0 => (show fderiv ℝ θ x v ≠ 0 from hx) (by simp [h0])))) (isClosed_tsupport θ)).trans hθV
  have tcomp : ∀ (X : P n → ℂ) (g : ℂ → ℂ), g 0 = 0 → tsupport (fun x => g (X x)) ⊆ tsupport X :=
    fun X g hg => closure_mono (fun x hx h0 => hx (by simp [h0, hg]))
  have ccomp : ∀ (X : P n → ℂ) (g : ℂ → ℂ), g 0 = 0 → HasCompactSupport X →
      HasCompactSupport (fun x => g (X x)) := fun X g hg hX => hX.comp_left hg
  -- pieces
  set X1 : P n → ℂ := fun x => (((fderiv ℝ θ x v).re : ℝ) : ℂ) with hX1
  set X2 : P n → ℂ := fun x => (((fderiv ℝ θ x v).im : ℝ) : ℂ) with hX2
  set Y1 : P n → ℂ := fun x => (((θ x).re : ℝ) : ℂ) with hY1
  set Y2 : P n → ℂ := fun x => (((θ x).im : ℝ) : ℂ) with hY2
  have g1 : ∀ z : ℂ, (fun w : ℂ => ((w.re : ℝ) : ℂ)) 0 = 0 := by simp
  have g2 : ∀ z : ℂ, (fun w : ℂ => ((w.im : ℝ) : ℂ)) 0 = 0 := by simp
  have cX1 : Continuous X1 := Complex.continuous_ofReal.comp (Complex.continuous_re.comp cdθ)
  have cX2 : Continuous X2 := Complex.continuous_ofReal.comp (Complex.continuous_im.comp cdθ)
  have cY1 : Continuous Y1 := Complex.continuous_ofReal.comp (Complex.continuous_re.comp hθ.continuous)
  have cY2 : Continuous Y2 := Complex.continuous_ofReal.comp (Complex.continuous_im.comp hθ.continuous)
  have iX1 := integrable_mul_csP hu cX1 (ccomp _ (fun w => ((w.re : ℝ) : ℂ)) (by simp) sdθ)
    ((tcomp _ (fun w => ((w.re : ℝ) : ℂ)) (by simp)).trans tdθ)
  have iX2 := integrable_mul_csP hu cX2 (ccomp _ (fun w => ((w.im : ℝ) : ℂ)) (by simp) sdθ)
    ((tcomp _ (fun w => ((w.im : ℝ) : ℂ)) (by simp)).trans tdθ)
  have iY1 := integrable_mul_csP hu' cY1 (ccomp _ (fun w => ((w.re : ℝ) : ℂ)) (by simp) hθc)
    ((tcomp _ (fun w => ((w.re : ℝ) : ℂ)) (by simp)).trans hθV)
  have iY2 := integrable_mul_csP hu' cY2 (ccomp _ (fun w => ((w.im : ℝ) : ℂ)) (by simp) hθc)
    ((tcomp _ (fun w => ((w.im : ℝ) : ℂ)) (by simp)).trans hθV)
  have l1 : ∫ x, u x * fderiv ℝ θ x v =
      (∫ x, u x * X1 x) + Complex.I * ∫ x, u x * X2 x := by
    rw [← integral_const_mul, ← integral_add iX1 (iX2.const_mul Complex.I)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hX1, hX2]
    conv_lhs => rw [← Complex.re_add_im (fderiv ℝ θ x v)]
    ring
  have l2 : ∫ x, u' x * θ x = (∫ x, u' x * Y1 x) + Complex.I * ∫ x, u' x * Y2 x := by
    rw [← integral_const_mul, ← integral_add iY1 (iY2.const_mul Complex.I)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hY1, hY2]
    conv_lhs => rw [← Complex.re_add_im (θ x)]
    ring
  have m1 : ∫ x, u x * X1 x = -∫ x, u' x * Y1 x := by
    have := e1
    simp only [hX1, hY1]
    rw [show (fun x => u x * (((fderiv ℝ θ x v).re : ℝ) : ℂ)) =
      fun x => (((fderiv ℝ θ x v).re : ℝ) : ℂ) * u x from funext fun x => mul_comm _ _,
      show (fun x => u' x * (((θ x).re : ℝ) : ℂ)) =
      fun x => (((θ x).re : ℝ) : ℂ) * u' x from funext fun x => mul_comm _ _]
    exact this
  have m2 : ∫ x, u x * X2 x = -∫ x, u' x * Y2 x := by
    have := e2
    simp only [hX2, hY2]
    rw [show (fun x => u x * (((fderiv ℝ θ x v).im : ℝ) : ℂ)) =
      fun x => (((fderiv ℝ θ x v).im : ℝ) : ℂ) * u x from funext fun x => mul_comm _ _,
      show (fun x => u' x * (((θ x).im : ℝ) : ℂ)) =
      fun x => (((θ x).im : ℝ) : ℂ) * u' x from funext fun x => mul_comm _ _]
    exact this
  rw [l1, l2, m1, m2]; ring



/-- Integration by parts for the total weak derivative against a complex test function. -/
theorem ibp_fderivP {V : TopologicalSpace.Opens (P n)} {u : P n → ℂ} {Du : P n → P n →L[ℝ] ℂ}
    (h : TauCeti.HasWeakFDerivOn volume V u Du) (v : P n) {θ : P n → ℂ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθV : tsupport θ ⊆ V) :
    ∫ x, u x * fderiv ℝ θ x v = -∫ x, Du x v * θ x :=
  ibp_weakP (h.hasWeakLineDerivOn v) hθ hθc hθV

end LocalCalderon.Thm21.ENodeE1Reg
