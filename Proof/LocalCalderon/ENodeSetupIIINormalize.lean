module

public import Proof.LocalCalderon.ENodeE1Reg
public import Proof.LocalCalderon.ENodeGlue
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff ENNReal
open PU

variable {n : ℕ}

/-- Divide the two distributional factor equations by their smooth, nonvanishing
principal factors, retaining the normalized source as a product of functions. -/
theorem normalize_mixed_factors {U : Opens (E n)} {L₁ L₂ : Op n}
    (h₂ : L₂.Admissible U) {O : Set (P n)}
    (hsub : O ⊆ (U : Set (E n)) ×ˢ (U : Set (E n)))
    {κ₁ κ₂ : E n → ℂ}
    (hκ₁ : ContDiffOn ℝ ∞ κ₁ U) (hκ₂ : ContDiffOn ℝ ∞ κ₂ U)
    (hκ₁0 : ∀ x ∈ U, κ₁ x ≠ 0) (hκ₂0 : ∀ x ∈ U, κ₂ x ≠ 0)
    {H src : P n → ℂ}
    (heq : ∀ φ, TestOn O φ → (∫ p, H p * inX L₁.appT φ p = 0) ∧
      (∫ p, H p * inY L₂.app φ p = ∫ p, src p * φ p)) :
    ∀ φ, TestOn O φ →
      (∫ p, H p * inX (Nrm κ₁ L₁).appT φ p = 0) ∧
      (∫ p, H p * inY (Nrm κ₂ (Lt L₂)).appT φ p =
        ∫ p, (src p * (κ₂ p.2)⁻¹) * φ p) := by
  intro φ hT
  obtain ⟨hφ, hφc, hφs⟩ := hT
  have hs1 : ∀ p ∈ tsupport φ, p.1 ∈ U := fun p hp => (hsub (hφs hp)).1
  have hs2 : ∀ p ∈ tsupport φ, p.2 ∈ U := fun p hp => (hsub (hφs hp)).2
  let ψ₁ : P n → ℂ := fun p => (κ₁ p.1)⁻¹ * φ p
  let ψ₂ : P n → ℂ := fun p => (κ₂ p.2)⁻¹ * φ p
  have hψ₁ : TestOn O ψ₁ := by
    have hO' : IsOpen (Prod.fst ⁻¹' (U : Set (E n)) : Set (P n)) :=
      U.isOpen.preimage continuous_fst
    exact ⟨contDiff_inv_mul (κ := fun p : P n => κ₁ p.1) hO'
      (hκ₁.comp contDiff_fst.contDiffOn (fun _ h => h)) (fun p hp => hκ₁0 p.1 hp) hφ hs1,
      hφc.mul_left, tsupport_mul_subset_right.trans hφs⟩
  have hψ₂ : TestOn O ψ₂ := by
    have hO' : IsOpen (Prod.snd ⁻¹' (U : Set (E n)) : Set (P n)) :=
      U.isOpen.preimage continuous_snd
    exact ⟨contDiff_inv_mul (κ := fun p : P n => κ₂ p.2) hO'
      (hκ₂.comp contDiff_snd.contDiffOn (fun _ h => h)) (fun p hp => hκ₂0 p.2 hp) hφ hs2,
      hφc.mul_left, tsupport_mul_subset_right.trans hφs⟩
  have eX : ∀ p, inX (Nrm κ₁ L₁).appT φ p = inX L₁.appT ψ₁ p := by
    intro p
    exact congrFun (Nrm_appT κ₁ L₁ (fun x => φ (x, p.2))) p.1
  have eY : ∀ p, inY (Nrm κ₂ (Lt L₂)).appT φ p = inY L₂.app ψ₂ p := by
    rintro ⟨x, y⟩
    simp only [inY, Nrm_appT]
    have hv : ContDiff ℝ ∞ (fun y' : E n => φ (x, y')) :=
      hφ.comp (contDiff_const.prodMk contDiff_id)
    have hvs : tsupport (fun y' : E n => φ (x, y')) ⊆ U := fun y' hy' =>
      hs2 _ (tsupport_slice_snd_subset x hy')
    exact Op.appT_Lt L₂ U.isOpen h₂.1 h₂.2.1
      (contDiff_inv_mul (κ := κ₂) U.isOpen hκ₂ hκ₂0 hv hvs)
      (fun _ hy' => hvs (tsupport_mul_subset_right hy')) y
  refine ⟨by simpa only [eX] using (heq ψ₁ hψ₁).1, ?_⟩
  rw [show (∫ p, H p * inY (Nrm κ₂ (Lt L₂)).appT φ p) =
    ∫ p, H p * inY L₂.app ψ₂ p by simp only [eY], (heq ψ₂ hψ₂).2]
  simp only [ψ₂, mul_assoc]

/-- A single compact subset of the joint regularity domain gives a uniform bound
on every transition set it contains. -/
theorem transition_mass_bound {Q : Set (P n)} {H : P n → ℂ}
    {DH : P n → P n →L[ℝ] ℂ}
    (hH : MemLp H 2 (volume.restrict Q)) (hDH : MemLp DH 2 (volume.restrict Q)) :
    ∃ Cprep : ℝ, ∀ T ⊆ Q,
      (∫⁻ p in T, ‖H p‖ₑ ^ 2 + ‖DH p‖ₑ ^ 2) ≤ ENNReal.ofReal Cprep := by
  have hfin {F : Type} [NormedAddCommGroup F] {f : P n → F}
      (hf : MemLp f 2 (volume.restrict Q)) :
      (∫⁻ p in Q, ‖f p‖ₑ ^ (2 : ℝ)) < ⊤ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (f := f) (μ := volume.restrict Q)
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top
    simpa using h
  let mass := ∫⁻ p in Q, ‖H p‖ₑ ^ 2 + ‖DH p‖ₑ ^ 2
  have hmass : mass < ⊤ := by
    change (∫⁻ p in Q, ‖H p‖ₑ ^ 2 + ‖DH p‖ₑ ^ 2) < ⊤
    have hmH := hH.aestronglyMeasurable.eNorm.pow_const 2
    rw [lintegral_add_left' hmH]
    exact ENNReal.add_lt_top.mpr ⟨by simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat] using hfin hH,
      by simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat] using hfin hDH⟩
  refine ⟨mass.toReal, fun T hT => ?_⟩
  rw [ENNReal.ofReal_toReal hmass.ne]
  exact lintegral_mono' (Measure.restrict_mono hT le_rfl) (fun _ => le_rfl)

/-- On a common extension domain the same weak jets apply at every collar
parameter. The transition estimate needs one compact envelope in that domain. -/
theorem traceRest_of_compact_transition (S : Setting n) {m : ℕ} {σ CF : ℝ}
    {O : Set (P n)} (hO : IsOpen O)
    (hsub : O ⊆ ((S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n))) ∩ offDiag)
    {H : P n → ℂ} (hH : WeakMixed S.L₁ S.L₂ S.B O S.G H)
    {Q : Set (P n)} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    {κ₁ κ₂ : E n → ℂ}
    (hκ₁ : ContDiffOn ℝ ∞ κ₁ S.C.Ω) (hκ₂ : ContDiffOn ℝ ∞ κ₂ S.C.Ω)
    (hκ₁0 : ∀ x ∈ S.C.Ω, κ₁ x ≠ 0) (hκ₂0 : ∀ x ∈ S.C.Ω, κ₂ x ≠ 0)
    {J : E n → ℂ}
    (htube : ∀ s ∈ Ioc (0 : ℝ) 1, S.C.Tube m s ⊆ O)
    (htransition : ∀ s ∈ Ioc (0 : ℝ) 1,
      {p : P n | p ∈ S.C.Tube m s ∧ p.2 ∈ tsupport (fderiv ℝ S.C.χ) ∧
        p.2 ∉ S.C.W} ⊆ Q)
    (hF : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ᵐ p ∂(volume.restrict (S.C.Tube m s)),
      ‖S.src p * (κ₂ p.2)⁻¹‖ ≤ CF * S.C.d p.1 p.2 ^ (-σ) * ‖J p.2‖)
    (hzero : ∀ s ∈ Ioc (0 : ℝ) 1,
      H =ᵐ[volume.restrict {p : P n | p ∈ S.C.Tube m s ∧ p.2 ∈ S.C.W}] 0) :
    ∃ DH D2H Cprep, ∀ s ∈ Ioc (0 : ℝ) 1,
      S.C.TraceRest m s σ CF Cprep (Nrm κ₁ S.L₁) (Nrm κ₂ (Lt S.L₂))
        H (fun p => S.src p * (κ₂ p.2)⁻¹) DH D2H J := by
  obtain ⟨DH, D2H, hloc, hDH, hD2H⟩ := ENodeE1Reg.mixed_h2 S hO hsub hH
  obtain ⟨_, _, heq⟩ := ENodeE1Product.mixed_has_source S hsub hH
  have heq' := normalize_mixed_factors S.adm₂ (fun p hp => (hsub hp).1)
    hκ₁ hκ₂ hκ₁0 hκ₂0 heq
  obtain ⟨hHQ, hDHQ, _⟩ := hloc Q hQO hQ
  obtain ⟨Cprep, hmass⟩ := transition_mass_bound hHQ hDHQ
  refine ⟨DH, D2H, Cprep, fun s hs => ⟨⟨⟨O, hO⟩, htube s hs, hloc, hDH, hD2H⟩,
    ?_, hF s hs, hzero s hs, hmass _ (htransition s hs)⟩⟩
  intro φ hφ
  exact heq' φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans (htube s hs)⟩

/-- The exterior agreement on the cross supplies the exterior-zero trace clause. -/
theorem Setting.traceRest_exterior_zero (S : Setting n) {m : ℕ} {s : ℝ}
    {N : Set (P n)} {H : P n → ℂ} (hVan : S.Van) (hExt : S.UnionExt m N H)
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    H =ᵐ[volume.restrict {p : P n | p ∈ S.C.Tube m s ∧ p.2 ∈ S.C.W}] 0 := by
  let T := {p : P n | p ∈ S.C.Tube m s ∧ p.2 ∈ S.C.W}
  have hTN : ∀ p ∈ T, p ∈ N := fun p hp => hExt.2.1 (mem_iUnion₂.mpr ⟨s, hs, hp.1⟩)
  have hx : T ⊆ ((S.C.Ω : Set (E n)) ×ˢ S.C.W) ∩ offDiag :=
    fun p hp => ⟨⟨hp.1.2.1, hp.2⟩, hExt.2.2.1 (hTN p hp)⟩
  have hc : T ⊆ cross (S.C.Ω : Set (E n)) S.C.W :=
    fun p hp => ⟨Or.inr (hx hp).1, (hx hp).2⟩
  exact (hExt.2.2.2.2.filter_mono (ae_mono (Measure.restrict_mono hc le_rfl))).trans
    (hVan.filter_mono (ae_mono (Measure.restrict_mono hx le_rfl)))

end LocalCalderon.Thm21.Geom
