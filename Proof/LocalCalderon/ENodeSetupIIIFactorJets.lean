module

public import Proof.LocalCalderon.CollarF2WeakCoordinates
public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.ENodeE1Reg
import Proof.LocalCalderon.ProductUCPInt
import Proof.LocalCalderon.InteriorH2
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom

open Set TopologicalSpace MeasureTheory Filter Matrix TauCeti PU Trace
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

private theorem sumFactorOp_eq (L₁ L₂ : Op n) : sumFactorOp L₁ L₂ = SumOp L₁ L₂ := by
  have ha : (sumFactorOp L₁ L₂).a = (SumOp L₁ L₂).a := by
    funext w i j
    simp only [sumFactorOp, SumOp, Matrix.reindex_apply, Matrix.submatrix_apply, blkM, proj1, proj2]
    generalize finSumFinEquiv.symm i = s
    generalize finSumFinEquiv.symm j = t
    cases s <;> cases t <;> rfl
  have hb : (sumFactorOp L₁ L₂).b = (SumOp L₁ L₂).b := rfl
  have hc : (sumFactorOp L₁ L₂).c = (SumOp L₁ L₂).c := rfl
  cases hs : sumFactorOp L₁ L₂
  cases ht : SumOp L₁ L₂
  rw [hs, ht] at ha hb hc
  congr

private theorem sum_factor_jets {U : Opens (E n)} {L₁ L₂ : Op n}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U)
    {a₁ a₂ : MetricField n} (ha₁ : SmoothElliptic U a₁) (ha₂ : SmoothElliptic U a₂)
    (hpr₁ : ∀ x ∈ U, L₁.a x = cplx (a₁ x)) (hpr₂ : ∀ x ∈ U, L₂.a x = cplx (a₂ x))
    {O : Opens (P n)} (hsub : (O : Set (P n)) ⊆ (U : Set (E n)) ×ˢ (U : Set (E n)))
    {H F : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ} {D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ}
    (hLp : ∀ Q ⊆ (O : Set (P n)), IsCompact Q →
      MemLp H 2 (volume.restrict Q) ∧ MemLp DH 2 (volume.restrict Q) ∧ MemLp D2H 2 (volume.restrict Q))
    (hDH : HasWeakFDerivOn volume O H DH) (hD2H : HasWeakFDerivOn volume O DH D2H)
    (hF : L2LocOn O F)
    (hweak : ∀ φ, TestOn O φ → (∫ p, H p * inX L₁.appT φ p) = 0 ∧
      (∫ p, H p * inY L₂.appT φ p) = ∫ p, F p * φ p) :
    ∀ᵐ p ∂volume.restrict O,
      factorJet L₁ Prod.fst axisLeft H DH D2H p + factorJet L₂ Prod.snd axisRight H DH D2H p = F p := by
  let e := pe n
  let V : Opens (E (n + n)) := ⟨e.symm ⁻¹' (O : Set (P n)), O.isOpen.preimage e.symm.continuous⟩
  let L := SumOp L₁ L₂
  have hV₁ : ∀ w ∈ V, proj1 w ∈ U := fun w hw => (hsub hw).1
  have hV₂ : ∀ w ∈ V, proj2 w ∈ U := fun w hw => (hsub hw).2
  obtain ⟨ha, hb, hc⟩ := SumOp_smooth L₁ L₂ hV₁ hV₂ h₁.1 h₁.2.1 h₁.2.2.1 h₂.1 h₂.2.1 h₂.2.2.1
  obtain ⟨m, hm, ham⟩ := SumOp_elliptic L₁ L₂ a₁ a₂ hV₁ hV₂ ha₁ ha₂ hpr₁ hpr₂
  have hL : L.Admissible V :=
    ⟨ha, hb, hc, fun _ => 1, m, contDiffOn_const, fun _ _ => one_ne_zero, hm,
      fun w hw => by rw [ham w hw, one_smul]⟩
  have hH : L2LocOn O H := fun Q hQ hQc => (hLp Q hQ hQc).1
  have hweakV : VeryWeakSol L V (H ∘ peInv) (F ∘ peInv) := by
    refine ⟨ENodeE1Product.transport_l2 hH, ?_⟩
    intro φ' hφ' hφ'c hφ's
    let φ := φ' ∘ e
    have hφeq : φ' = φ ∘ e.symm := funext fun w => by simp [φ]
    obtain ⟨hφ, hφc, hφs⟩ := testTransport (Ω := O) hφ' hφ'c hφ's
    have hs₁ : ∀ p ∈ tsupport φ, p.1 ∈ U := fun p hp => (hsub (hφs hp)).1
    have hs₂ : ∀ p ∈ tsupport φ, p.2 ∈ U := fun p hp => (hsub (hφs hp)).2
    have hpt (p : P n) : L.appT φ' (e p) = inX L₁.appT φ p + inY L₂.appT φ p := by
      by_cases hp : p ∈ tsupport φ
      · rw [hφeq]
        exact sum_appT_main L₁ L₂ U.isOpen U.isOpen h₁.1 h₁.2.1 h₂.1 h₂.2.1 hφ
          (hs₁ p hp) (hs₂ p hp)
      · obtain ⟨h₁z, h₂z, h₃z⟩ := sum_appT_zero L₁ L₂
          (notMem_tsupport_iff_eventuallyEq.mp hp)
        change (SumOp L₁ L₂).appT φ' (pe n p) = _
        rw [hφeq, h₁z, h₂z, h₃z, add_zero]
    obtain ⟨hx, hy⟩ := hweak φ ⟨hφ, hφc, hφs⟩
    have hint₁ := integrable_inX L₁ U.isOpen h₁.1 h₁.2.1 h₁.2.2.1 hH hφ hφc hφs hs₁
    have hint₂ := integrable_inY L₂ U.isOpen h₂.1 h₂.2.1 h₂.2.2.1 hH hφ hφc hφs hs₂
    have cv (m : E (n + n) → ℂ) : (∫ w, m w) = ∫ p, m (e p) :=
      (pe_measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding m).symm
    rw [cv (fun w => (H ∘ peInv) w * L.appT φ' w), cv (fun w => (F ∘ peInv) w * φ' w)]
    have hright : (fun p => (F ∘ peInv) (e p) * φ' (e p)) = fun p => F p * φ p := by
      funext p
      change F (e.symm (e p)) * φ' (e p) = _
      rw [e.symm_apply_apply]
      rfl
    rw [hright]
    have hleft : (fun p => (H ∘ peInv) (e p) * L.appT φ' (e p)) =
        fun p => H p * inX L₁.appT φ p + H p * inY L₂.appT φ p := by
      funext p
      rw [hpt, mul_add]
      change H (e.symm (e p)) * _ + H (e.symm (e p)) * _ = _
      rw [e.symm_apply_apply]
    rw [hleft, integral_add hint₁ hint₂, hx, hy, zero_add]
  obtain ⟨G, D, hreg, heq⟩ := interiorH2 (n + n) L V hL _ _
    (ENodeE1Product.transport_l2 hF) hweakV
  obtain ⟨hG, hD, _⟩ := weak_jets_to_euclidean hDH hD2H hLp
  have he₁ := hG.ae_eq hreg.1.2.2
  have he₂ := (hD.congr_ae he₁).ae_eq hreg.2.2
  have he : ∀ᵐ w ∂volume.restrict V,
      L.jet (H ∘ peInv) (fromProductD1 DH) (fromProductD2 D2H) w = (F ∘ peInv) w := by
    filter_upwards [heq, he₁, he₂] with w hw hw₁ hw₂
    change L.jet _ G D w = (F ∘ peInv) w at hw
    simpa only [Op.jet, hw₁, hw₂] using hw
  have hmap := pe_measurePreserving.restrict_preimage_emb e.toHomeomorph.measurableEmbedding (V : Set (E (n + n)))
  have hset : e ⁻¹' (V : Set (E (n + n))) = O := by
    ext p
    change e.symm (e p) ∈ O ↔ p ∈ O
    simp
  rw [hset] at hmap
  have hf := e.toHomeomorph.measurableEmbedding.ae_map_iff.mp (hmap.map_eq ▸ he)
  filter_upwards [hf] with p hp
  have hs := sumFactorOp_jet L₁ L₂ H DH D2H p
  rw [sumFactorOp_eq] at hs
  change L.jet (H ∘ peInv) (fromProductD1 DH) (fromProductD2 D2H) (e p) = _ at hs
  rw [← hs]
  change L.jet (H ∘ peInv) (fromProductD1 DH) (fromProductD2 D2H) (e p) =
    F (e.symm (e p)) at hp
  simpa only [e.symm_apply_apply] using hp

private def doubleOp (L : Op n) := Nrm (fun _ => (2 : ℂ)⁻¹) L

private theorem doubleOp_data {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {a : MetricField n} (ha : SmoothElliptic U a) (hp : ∀ x ∈ U, L.a x = cplx (a x)) :
    (doubleOp L).Admissible U ∧ SmoothElliptic U (fun x => (2 : ℝ) • a x) ∧
      ∀ x ∈ U, (doubleOp L).a x = cplx ((2 : ℝ) • a x) := by
  have ha' : SmoothElliptic U (fun x => (2 : ℝ) • a x) := by
    refine ⟨fun i j => ?_, fun x hx => (ha.2 x hx).smul (by norm_num)⟩
    simpa only [Matrix.smul_apply, smul_eq_mul] using contDiffOn_const.mul (ha.1 i j)
  have hp' : ∀ x ∈ U, (doubleOp L).a x = cplx ((2 : ℝ) • a x) := by
    intro x hx
    ext i j
    simp [doubleOp, Nrm, hp x hx, cplx, Matrix.smul_apply, smul_eq_mul]
  refine ⟨⟨fun i j => ?_, fun i => ?_, ?_, fun _ => 1, _, contDiffOn_const,
    fun x hx => one_ne_zero, ha', fun x hx => by rw [one_smul, hp' x hx]⟩, ha', hp'⟩
  · simpa [doubleOp, Nrm, Matrix.smul_apply, smul_eq_mul] using
      (contDiffOn_const (c := (2 : ℂ))).mul (hL.1 i j)
  · simpa [doubleOp, Nrm] using (contDiffOn_const (c := (2 : ℂ))).mul (hL.2.1 i)
  · simpa [doubleOp, Nrm] using LInfLoc.cmul hL.2.2.1 (continuousOn_const (c := (2 : ℂ)))

private theorem factorJet_double (L : Op n) (H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
    (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (p : P n) :
    factorJet (doubleOp L) Prod.fst axisLeft H DH D2H p =
      2 * factorJet L Prod.fst axisLeft H DH D2H p := by
  simp only [factorJet, doubleOp, Nrm, inv_inv, Matrix.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- Convert the separate factor tests to a.e. equations for the same given weak jets. -/
theorem genuine_factor_jets {U : Opens (E n)} {L₁ L₂ : Op n}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U)
    {a₁ a₂ : MetricField n} (ha₁ : SmoothElliptic U a₁) (ha₂ : SmoothElliptic U a₂)
    (hpr₁ : ∀ x ∈ U, L₁.a x = cplx (a₁ x)) (hpr₂ : ∀ x ∈ U, L₂.a x = cplx (a₂ x))
    {O : Opens (P n)} (hsub : (O : Set (P n)) ⊆ (U : Set (E n)) ×ˢ (U : Set (E n)))
    {H F : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ} {D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ}
    (hLp : ∀ Q ⊆ (O : Set (P n)), IsCompact Q →
      MemLp H 2 (volume.restrict Q) ∧ MemLp DH 2 (volume.restrict Q) ∧ MemLp D2H 2 (volume.restrict Q))
    (hDH : HasWeakFDerivOn volume O H DH) (hD2H : HasWeakFDerivOn volume O DH D2H)
    (hF : L2LocOn O F)
    (hweak : ∀ φ, TestOn O φ → (∫ p, H p * inX L₁.appT φ p) = 0 ∧
      (∫ p, H p * inY L₂.appT φ p) = ∫ p, F p * φ p) :
    ∀ᵐ p ∂volume.restrict O,
      factorJet L₁ Prod.fst axisLeft H DH D2H p = 0 ∧ factorJet L₂ Prod.snd axisRight H DH D2H p = F p := by
  have hsum := sum_factor_jets h₁ h₂ ha₁ ha₂ hpr₁ hpr₂ hsub hLp hDH hD2H hF hweak
  obtain ⟨h₁', ha₁', hpr₁'⟩ := doubleOp_data h₁ ha₁ hpr₁
  have hweak' (φ : P n → ℂ) (hφ : TestOn O φ) :
      (∫ p, H p * inX (doubleOp L₁).appT φ p) = 0 ∧
      (∫ p, H p * inY L₂.appT φ p) = ∫ p, F p * φ p := by
    let ψ := fun p => (2 : ℂ) * φ p
    have hψ : TestOn O ψ := ⟨contDiff_const.mul hφ.1, hφ.2.1.mul_left,
      tsupport_mul_subset_right.trans hφ.2.2⟩
    have he (p : P n) : inX (doubleOp L₁).appT φ p = inX L₁.appT ψ p := by
      simp only [inX, doubleOp, Nrm_appT, inv_inv, ψ]
    refine ⟨?_, (hweak φ hφ).2⟩
    simp_rw [he]
    exact (hweak ψ hψ).1
  have hsum' := sum_factor_jets h₁' h₂ ha₁' ha₂ hpr₁' hpr₂ hsub hLp hDH hD2H hF hweak'
  filter_upwards [hsum, hsum'] with p hp hp'
  rw [factorJet_double] at hp'
  constructor
  · linear_combination hp' - hp
  · linear_combination 2 * hp - hp'

end LocalCalderon.Thm21.Geom
