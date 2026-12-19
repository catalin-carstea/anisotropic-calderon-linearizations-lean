module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.InteriorH2Loc
public import Proof.LocalCalderon.InteriorH2Norms
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-! Interior `H²` regularity for `L²` very weak solutions of admissible operators. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21
open MeasureTheory Set Filter Topology LocalCalderon.Thm21.IH
open scoped ContDiff ENNReal

variable {n : ℕ}

theorem int_sq_eq_gen {F : Type*} [NormedAddCommGroup F] {μ : Measure (E n)} {f : E n → F}
    (hf : MemLp f 2 μ) : ∫ x, ‖f x‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have h := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have h0 : (0 : ℝ) ≤ ∫ x, ‖f x‖ ^ (2 : ℝ≥0∞).toReal ∂μ := integral_nonneg fun x => by positivity
  rw [h, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _)]
  have h0' : (0 : ℝ) ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun x => by positivity
  have e : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  simp only [e] at h0 ⊢
  have e2 : ∀ x, ‖f x‖ ^ (2 : ℝ) = ‖f x‖ ^ 2 := fun x => by norm_cast
  simp only [e2] at h0 ⊢
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

theorem memLp_of_norm_le {F : Type*} [NormedAddCommGroup F] {μ : Measure (E n)} {f : E n → F}
    (hm : AEStronglyMeasurable f μ) {b : E n → ℝ} (hb : MemLp b 2 μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ b x) : MemLp f 2 μ :=
  hb.of_le hm (h.mono fun x hx => hx.trans (le_abs_self _) |>.trans_eq (Real.norm_eq_abs _).symm)

theorem localData {Ω : TopologicalSpace.Opens (E n)} {L : Op n} (hA : L.Admissible Ω)
    {u f : E n → ℂ} (hu : L2Loc (Ω : Set (E n)) u) (hf : L2Loc (Ω : Set (E n)) f)
    (hvws : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, u x * L.appT φ x = ∫ x, f x * φ x)
    {K : Set (E n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (V : TopologicalSpace.Opens (E n)) (w : Fin n → E n → ℂ) (gg : Fin n → Fin n → E n → ℂ),
      K ⊆ V ∧ (V : Set (E n)) ⊆ Ω ∧ (∀ k, MemLp (w k) 2 (volume.restrict V)) ∧
      (∀ i a, MemLp (gg i a) 2 (volume.restrict V)) ∧
      TauCeti.HasWeakFDerivOn volume V u (fun x => ofCoords fun k => w k x) ∧
      (∀ i, TauCeti.HasWeakFDerivOn volume V (w i) (fun x => ofCoords fun a => gg i a x)) ∧
      (∀ᵐ x ∂volume.restrict (V : Set (E n)), L.jet u (DuOf w) (D2Of gg) x = f x) := by
  obtain ⟨K', hK', hKK', hK'Ω⟩ := exists_compact_between hK Ω.isOpen hKΩ
  obtain ⟨Kh, C, hKh, hKKh, hKhK', hC, H⟩ := locReg Ω.isOpen hA hK hK' hK'Ω hKK'
  obtain ⟨w, gg, hw1, hgg1, hw, hg, hjet, -⟩ := H u f hu hf hvws
  have hV : interior Kh ⊆ Kh := interior_subset
  refine ⟨⟨interior Kh, isOpen_interior⟩, w, gg, hKKh, hV.trans (hKhK'.trans hK'Ω),
    fun k => (hw1 k).mono_measure (Measure.restrict_mono hV le_rfl),
    fun i a => (hgg1 i a).mono_measure (Measure.restrict_mono hV le_rfl),
    hw ⟨interior Kh, isOpen_interior⟩ hV, fun i => hg i ⟨interior Kh, isOpen_interior⟩ hV, hjet⟩

theorem interiorH2 (n : ℕ) : InteriorH2 n := by
  intro L Ω hA u f hf hvws
  have hu := hvws.1
  have key : ∀ K : Set (E n), IsCompact K → K ⊆ Ω → ∃ (V : TopologicalSpace.Opens (E n))
      (w : Fin n → E n → ℂ) (gg : Fin n → Fin n → E n → ℂ),
      K ⊆ V ∧ (V : Set (E n)) ⊆ Ω ∧ (∀ k, MemLp (w k) 2 (volume.restrict V)) ∧
      (∀ i a, MemLp (gg i a) 2 (volume.restrict V)) ∧
      TauCeti.HasWeakFDerivOn volume V u (fun x => ofCoords fun k => w k x) ∧
      (∀ i, TauCeti.HasWeakFDerivOn volume V (w i) (fun x => ofCoords fun a => gg i a x)) ∧
      (∀ᵐ x ∂volume.restrict (V : Set (E n)), L.jet u (DuOf w) (D2Of gg) x = f x) :=
    fun K hK hKΩ => localData hA hu hf hvws.2 hK hKΩ
  obtain ⟨Du, hDu⟩ : ∃ Du, TauCeti.HasWeakFDerivOn volume Ω u Du := by
    refine TauCeti.exists_hasWeakFDerivOn_iff_locally.2 fun x hx => ?_
    obtain ⟨V, w, gg, hxV, -, -, -, hw, -, -⟩ :=
      key {x} isCompact_singleton (singleton_subset_iff.2 hx)
    exact ⟨V, hxV rfl, _, hw⟩
  have hDuae : ∀ (V : TopologicalSpace.Opens (E n)) (w : Fin n → E n → ℂ), (V : Set (E n)) ⊆ Ω →
      TauCeti.HasWeakFDerivOn volume V u (fun x => ofCoords fun k => w k x) →
      Du =ᵐ[volume.restrict (V : Set (E n))] DuOf w := fun V w hVΩ hw =>
    ((hDu.mono hVΩ).ae_eq hw)
  obtain ⟨D2u, hD2u⟩ : ∃ D2u, TauCeti.HasWeakFDerivOn volume Ω Du D2u := by
    refine TauCeti.exists_hasWeakFDerivOn_iff_locally.2 fun x hx => ?_
    obtain ⟨V, w, gg, hxV, hVΩ, -, -, hw, hg, -⟩ :=
      key {x} isCompact_singleton (singleton_subset_iff.2 hx)
    exact ⟨V, hxV rfl, D2Of gg, (weak_DuOf hg).congr_ae (hDuae V w hVΩ hw).symm⟩
  have hD2ae : ∀ (V : TopologicalSpace.Opens (E n)) (w : Fin n → E n → ℂ)
      (gg : Fin n → Fin n → E n → ℂ), (V : Set (E n)) ⊆ Ω →
      TauCeti.HasWeakFDerivOn volume V u (fun x => ofCoords fun k => w k x) →
      (∀ i, TauCeti.HasWeakFDerivOn volume V (w i) (fun x => ofCoords fun a => gg i a x)) →
      D2u =ᵐ[volume.restrict (V : Set (E n))] D2Of gg := fun V w gg hVΩ hw hg =>
    (hD2u.mono hVΩ).ae_eq ((weak_DuOf hg).congr_ae (hDuae V w hVΩ hw).symm)
  refine ⟨Du, D2u, ⟨⟨hu, ?_, hDu⟩, ?_, hD2u⟩, ?_⟩
  · intro K hKΩ hK
    obtain ⟨V, w, gg, hKV, hVΩ, hw1, -, hw, -, -⟩ := key K hK hKΩ
    have hae : Du =ᵐ[volume.restrict K] DuOf w :=
      ae_restrict_of_ae_restrict_of_subset hKV (hDuae V w hVΩ hw)
    exact ((memLp_DuOf hw1).mono_measure (Measure.restrict_mono hKV le_rfl)).ae_eq
      (Filter.EventuallyEq.symm hae)
  · intro K hKΩ hK
    obtain ⟨V, w, gg, hKV, hVΩ, hw1, hgg1, hw, hg, -⟩ := key K hK hKΩ
    have hae : D2u =ᵐ[volume.restrict K] D2Of gg :=
      ae_restrict_of_ae_restrict_of_subset hKV (hD2ae V w gg hVΩ hw hg)
    have hint : IntegrableOn D2u K volume :=
      (hD2u.locallyIntegrableOn_deriv).integrableOn_compact_subset hKΩ hK
    refine memLp_of_norm_le (b := fun x => ∑ i, ∑ a, ‖gg i a x‖) hint.aestronglyMeasurable ?_ ?_
    · exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun a _ =>
        ((hgg1 i a).mono_measure (Measure.restrict_mono hKV le_rfl)).norm
    · filter_upwards [hae] with x hx
      rw [hx]
      exact norm_D2Of_le gg x
  · -- the equation, glued from local pieces
    have hloc : ∀ x ∈ (Ω : Set (E n)), ∃ V : TopologicalSpace.Opens (E n), x ∈ V ∧
        (V : Set (E n)) ⊆ Ω ∧
        ∀ᵐ y ∂volume.restrict (V : Set (E n)), L.jet u Du D2u y = f y := by
      intro x hx
      obtain ⟨V, w, gg, hxV, hVΩ, -, -, hw, hg, hjet⟩ :=
        key {x} isCompact_singleton (singleton_subset_iff.2 hx)
      refine ⟨V, hxV rfl, hVΩ, ?_⟩
      filter_upwards [hjet, hDuae V w hVΩ hw, hD2ae V w gg hVΩ hw hg] with y h1 h2 h3
      simp only [Op.jet, h2, h3]
      exact h1
    choose! V hxV hVΩ hP using hloc
    obtain ⟨t, htΩ, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (s := (Ω : Set (E n))) (f := fun x => (V x : Set (E n)))
      (fun x hx => mem_nhdsWithin_of_mem_nhds ((V x).isOpen.mem_nhds (hxV x hx)))
    have : ∀ᵐ y ∂volume.restrict (⋃ x ∈ t, (V x : Set (E n))), L.jet u Du D2u y = f y :=
      (ae_restrict_biUnion_iff (fun x => (V x : Set (E n))) htc _).2 fun x hx => hP x (htΩ hx)
    exact ae_restrict_of_ae_restrict_of_subset hcover this

theorem interiorH2Estimate (n : ℕ) : InteriorH2Estimate n := by
  intro L Ω hA K K' hK hK' hK'Ω hKK'
  obtain ⟨Kh, C, hKh, hKKh, hKhK', hC, H⟩ := locReg Ω.isOpen hA hK hK' hK'Ω hKK'
  refine ⟨2 * ((n + 1) * Real.sqrt C), ?_⟩
  intro u f Du D2u hf hvws hH2
  obtain ⟨w, gg, hw1, hgg1, hw, hg, -, hest⟩ := H u f hvws.1 hf hvws.2
  have hKΩ : K ⊆ Ω := (hKK'.trans interior_subset).trans hK'Ω
  have hKK' : K ⊆ K' := hKK'.trans interior_subset
  set V : TopologicalSpace.Opens (E n) := ⟨interior Kh, isOpen_interior⟩ with hVdef
  have hVKh : (V : Set (E n)) ⊆ Kh := interior_subset
  have hVΩ : (V : Set (E n)) ⊆ Ω := hVKh.trans (hKhK'.trans hK'Ω)
  have hKV : K ⊆ V := hKKh
  have hKKh' : K ⊆ Kh := hKKh.trans interior_subset
  have hwV := hw V hVKh
  have hgV := fun i => hg i V hVKh
  have hDuae : Du =ᵐ[volume.restrict K] DuOf w :=
    ae_restrict_of_ae_restrict_of_subset hKV ((hH2.1.2.2.mono hVΩ).ae_eq hwV)
  have hD2ae : D2u =ᵐ[volume.restrict K] D2Of gg :=
    ae_restrict_of_ae_restrict_of_subset hKV ((hH2.2.2.mono hVΩ).ae_eq
      ((weak_DuOf hgV).congr_ae ((hH2.1.2.2.mono hVΩ).ae_eq hwV).symm))
  have hDuL := hH2.1.2.1 K hKΩ hK
  have hD2L := hH2.2.1 K hKΩ hK
  have huL : MemLp u 2 (volume.restrict K') := hvws.1 K' hK'Ω hK'
  have hfL : MemLp f 2 (volume.restrict K') := hf K' hK'Ω hK'
  -- squares of the norms
  have hwI : Integrable (fun x => ∑ k, ‖w k x‖ ^ 2) (volume.restrict Kh) :=
    integrable_finsetSum _ fun k _ => (hw1 k).norm.integrable_sq
  have hgI : Integrable (fun x => ∑ i, ∑ a, ‖gg i a x‖ ^ 2) (volume.restrict Kh) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => (hgg1 i a).norm.integrable_sq
  have hwnn : ∀ x : E n, 0 ≤ ∑ k, ‖w k x‖ ^ 2 := fun x => Finset.sum_nonneg fun k _ => by positivity
  have hgnn : ∀ x : E n, 0 ≤ ∑ i, ∑ a, ‖gg i a x‖ ^ 2 := fun x =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => by positivity
  have hKwI : Integrable (fun x => ∑ k, ‖w k x‖ ^ 2) (volume.restrict K) :=
    hwI.mono_measure (Measure.restrict_mono hKKh' le_rfl)
  have hKgI : Integrable (fun x => ∑ i, ∑ a, ‖gg i a x‖ ^ 2) (volume.restrict K) :=
    hgI.mono_measure (Measure.restrict_mono hKKh' le_rfl)
  set N1 : ℝ := ∫ x in K, ∑ k, ‖w k x‖ ^ 2 with hN1
  set N2 : ℝ := ∫ x in K, ∑ i, ∑ a, ‖gg i a x‖ ^ 2 with hN2
  set R : ℝ := ∫ x in K', (‖u x‖ ^ 2 + ‖f x‖ ^ 2) with hR
  have hN1nn : 0 ≤ N1 := integral_nonneg hwnn
  have hN2nn : 0 ≤ N2 := integral_nonneg hgnn
  have hN : N1 + N2 ≤ C * R := by
    have h1 : ∫ x in K, ((∑ k, ‖w k x‖ ^ 2) + ∑ i, ∑ a, ‖gg i a x‖ ^ 2) =
        N1 + N2 := integral_add hKwI hKgI
    rw [← h1]
    refine le_trans ?_ hest
    exact setIntegral_mono_set (hwI.add hgI) (Eventually.of_forall fun x => by
      have := hwnn x; have := hgnn x; positivity) (Eventually.of_forall hKKh')
  -- the `L²` norms
  have eD2 : (eLpNorm D2u 2 (volume.restrict K)).toReal ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (C * R) := by
    refine le_of_eq_of_le (int_sq_eq_gen hD2L).symm ?_
    have : ∫ x in K, ‖D2u x‖ ^ 2 ≤ ∫ x in K, (n : ℝ) ^ 2 * ∑ i, ∑ a, ‖gg i a x‖ ^ 2 := by
      refine integral_mono_ae hD2L.norm.integrable_sq (hKgI.const_mul _) ?_
      filter_upwards [hD2ae] with x hx
      rw [hx]
      exact sq_D2Of_le gg x
    rw [integral_const_mul] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    calc _ ≤ (n : ℝ) ^ 2 * N2 := this
      _ ≤ ((n : ℝ) + 1) ^ 2 * (N1 + N2) := by nlinarith [mul_nonneg (sq_nonneg ((n:ℝ)+1)) hN1nn]
      _ ≤ _ := mul_le_mul_of_nonneg_left hN (sq_nonneg _)
  have eDu : (eLpNorm Du 2 (volume.restrict K)).toReal ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (C * R) := by
    refine le_of_eq_of_le (int_sq_eq_gen hDuL).symm ?_
    have : ∫ x in K, ‖Du x‖ ^ 2 ≤ ∫ x in K, (n : ℝ) * ∑ k, ‖w k x‖ ^ 2 := by
      refine integral_mono_ae hDuL.norm.integrable_sq (hKwI.const_mul _) ?_
      filter_upwards [hDuae] with x hx
      rw [hx]
      exact sq_DuOf_le w x
    rw [integral_const_mul] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    calc _ ≤ (n : ℝ) * N1 := this
      _ ≤ ((n : ℝ) + 1) ^ 2 * (N1 + N2) := by nlinarith [mul_nonneg (sq_nonneg ((n:ℝ)+1)) hN2nn]
      _ ≤ _ := mul_le_mul_of_nonneg_left hN (sq_nonneg _)
  -- the right-hand side
  set a : ℝ := (eLpNorm f 2 (volume.restrict K')).toReal with ha
  set b : ℝ := (eLpNorm u 2 (volume.restrict K')).toReal with hb
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hRab : R = b ^ 2 + a ^ 2 := by
    rw [hR, integral_add huL.norm.integrable_sq hfL.norm.integrable_sq, int_sq_eq_gen huL,
      int_sq_eq_gen hfL]
  have hC0 : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
  set c : ℝ := ((n : ℝ) + 1) * Real.sqrt C with hc
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ^ 2 = ((n : ℝ) + 1) ^ 2 * C := by
    rw [hc, mul_pow, Real.sq_sqrt hC]
  have hbound : ∀ X : ℝ, 0 ≤ X → X ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (C * R) → X ≤ c * (a + b) := by
    intro X hX hXs
    have : X ^ 2 ≤ (c * (a + b)) ^ 2 := by
      rw [mul_pow, hc2]
      rw [hRab] at hXs
      nlinarith [mul_nonneg ha0 hb0, mul_nonneg (mul_nonneg (sq_nonneg ((n:ℝ)+1)) hC) (mul_nonneg ha0 hb0)]
    exact le_of_sq_le_sq this (by positivity) |> fun h => by simpa using h
  have hX2 := hbound _ ENNReal.toReal_nonneg eD2
  have hX1 := hbound _ ENNReal.toReal_nonneg eDu
  have hfin2 : eLpNorm D2u 2 (volume.restrict K) ≠ ⊤ := hD2L.eLpNorm_ne_top
  have hfin1 : eLpNorm Du 2 (volume.restrict K) ≠ ⊤ := hDuL.eLpNorm_ne_top
  have hfina : eLpNorm f 2 (volume.restrict K') ≠ ⊤ := hfL.eLpNorm_ne_top
  have hfinb : eLpNorm u 2 (volume.restrict K') ≠ ⊤ := huL.eLpNorm_ne_top
  calc eLpNorm D2u 2 (volume.restrict K) + eLpNorm Du 2 (volume.restrict K)
      = ENNReal.ofReal (eLpNorm D2u 2 (volume.restrict K)).toReal +
          ENNReal.ofReal (eLpNorm Du 2 (volume.restrict K)).toReal := by
        rw [ENNReal.ofReal_toReal hfin2, ENNReal.ofReal_toReal hfin1]
    _ = ENNReal.ofReal ((eLpNorm D2u 2 (volume.restrict K)).toReal +
          (eLpNorm Du 2 (volume.restrict K)).toReal) :=
        (ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm
    _ ≤ ENNReal.ofReal (2 * c * (a + b)) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (2 * c) * (ENNReal.ofReal a + ENNReal.ofReal b) := by
        rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ha0 hb0]
    _ = ENNReal.ofReal (2 * c) * (eLpNorm f 2 (volume.restrict K') +
          eLpNorm u 2 (volume.restrict K')) := by
        rw [ha, hb, ENNReal.ofReal_toReal hfina, ENNReal.ofReal_toReal hfinb]

end LocalCalderon.Thm21
