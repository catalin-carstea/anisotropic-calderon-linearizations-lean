module

public import Proof.LocalCalderon.InteriorH2Loc1
public import Proof.LocalCalderon.Thm21Defs
import Mathlib
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! The local regularity theorem. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

theorem hasCompactSupport_zt {m0 : E n → Matrix (Fin n) (Fin n) ℝ} {χ : E n → ℝ}
    (hmt : MCoef (mt χ m0)) (hχc : HasCompactSupport χ) (L : Op n) (κ : E n → ℂ) (i : Fin n) :
    HasCompactSupport (zt χ m0 L κ i) := by
  have h1 : HasCompactSupport (nuv (mt χ m0) i) :=
    hcs_sum _ fun k _ => hasCompactSupport_d1 (hmt.compact i k) k
  have h2 : HasCompactSupport (fun x => ((nuv (mt χ m0) i x : ℝ) : ℂ)) :=
    h1.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  have h3 : HasCompactSupport (bt χ L κ i) :=
    (hχc.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).mul_right
  exact h2.add h3

theorem ae_bound_top {μ : Measure (E n)} {c : E n → ℂ} (hc : MemLp c ⊤ μ) :
    ∃ B : ℝ, ∀ᵐ x ∂μ, ‖c x‖ ≤ B := by
  refine ⟨(eLpNormEssSup c μ).toReal, ?_⟩
  have hfin : eLpNormEssSup c μ ≠ ⊤ := by
    have := hc.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hc.aestronglyMeasurable] at this
    exact this.ne
  filter_upwards [ae_le_eLpNormEssSup (f := c) (μ := μ)] with x hx
  have := ENNReal.toReal_mono hfin hx
  simpa using this

theorem locReg {Ω : Set (E n)} (hΩ : IsOpen Ω) {L : Op n} (hA : L.Admissible Ω)
    {K K' : Set (E n)} (hK : IsCompact K) (hK' : IsCompact K') (hK'Ω : K' ⊆ Ω)
    (hKK' : K ⊆ interior K') :
    ∃ (Kh : Set (E n)) (C : ℝ), IsCompact Kh ∧ K ⊆ interior Kh ∧ Kh ⊆ K' ∧ 0 ≤ C ∧
      ∀ u f : E n → ℂ, L2Loc Ω u → L2Loc Ω f →
        (∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          ∫ x, u x * L.appT φ x = ∫ x, f x * φ x) →
        ∃ (w : Fin n → E n → ℂ) (gg : Fin n → Fin n → E n → ℂ),
          (∀ k, MemLp (w k) 2 (volume.restrict Kh)) ∧
          (∀ i a, MemLp (gg i a) 2 (volume.restrict Kh)) ∧
          (∀ V : TopologicalSpace.Opens (E n), (V : Set (E n)) ⊆ Kh →
            TauCeti.HasWeakFDerivOn volume V u (fun x => ofCoords fun k => w k x)) ∧
          (∀ i, ∀ V : TopologicalSpace.Opens (E n), (V : Set (E n)) ⊆ Kh →
            TauCeti.HasWeakFDerivOn volume V (w i) (fun x => ofCoords fun a => gg i a x)) ∧
          (∀ᵐ x ∂volume.restrict (interior Kh), L.jet u (DuOf w) (D2Of gg) x = f x) ∧
          ∫ x in Kh, ((∑ k, ‖w k x‖ ^ 2) + ∑ i, ∑ a, ‖gg i a x‖ ^ 2) ≤
            C * ∫ x in K', (‖u x‖ ^ 2 + ‖f x‖ ^ 2) := by
  obtain ⟨ha, hb, hc, κ, m0, hκ, hκ0, ⟨hm0s, hm0pd⟩, hLa⟩ := hA
  have hLa' : ∀ x ∈ Ω, ∀ i k, L.a x i k = κ x * (m0 x i k : ℂ) := fun x hx i k => by
    rw [hLa x hx]; simp [cplx]
  have hsym : ∀ x ∈ Ω, ∀ i k, m0 x i k = m0 x k i := fun x hx i k => by
    have := (hm0pd x hx).isHermitian.apply i k
    simpa using this.symm
  have hsymL : ∀ x ∈ Ω, ∀ i k, L.a x i k = L.a x k i := fun x hx i k => by
    rw [hLa' x hx, hLa' x hx, hsym x hx i k]
  obtain ⟨K3, hK3, hK'3, hK3Ω⟩ := exists_compact_between hK' hΩ hK'Ω
  obtain ⟨K1, hK1, hKK1, hK1'⟩ := exists_compact_between hK isOpen_interior hKK'
  obtain ⟨Km, hKm, hKKm, hKm1⟩ := exists_compact_between hK isOpen_interior hKK1
  obtain ⟨Kh, hKh, hKKh, hKhm⟩ := exists_compact_between hK isOpen_interior hKKm
  obtain ⟨χ, hχ, -, hχ1, hχc, hχΩ⟩ := hK3.exists_contDiff_cutoff hΩ hK3Ω
  have hχ1' : ∀ x ∈ K3, χ x = 1 := fun x hx => interior_subset (hχ1 hx)
  have hK'K3 : K' ⊆ K3 := hK'3.trans interior_subset
  have hmt : MCoef (mt χ m0) := mcoef_mt hΩ hχ hχc hχΩ hm0s hsym
  have hz : ∀ i, ContDiff ℝ ∞ (zt χ m0 L κ i) := fun i =>
    (Complex.ofRealCLM.contDiff.comp (contDiff_nuv hmt i)).add
      (contDiff_bt hΩ hχ hχΩ hκ hκ0 hb i)
  have hzc : ∀ i, HasCompactSupport (zt χ m0 L κ i) := hasCompactSupport_zt hmt hχc L κ
  have hmt_eq : ∀ x ∈ K3, mt χ m0 x = m0 x := fun x hx => by simp [mt, hχ1' x hx]
  have hpd : ∀ x ∈ K', (mt χ m0 x).PosDef := fun x hx => by
    rw [hmt_eq x (hK'K3 hx)]; exact hm0pd x (hK'Ω hx)
  have hK1K' : K1 ⊆ K' := hK1'.trans interior_subset |>.trans (fun x hx => hx)
  have hKmK1 : Km ⊆ K1 := hKm1.trans interior_subset
  have hKhKm : Kh ⊆ Km := hKhm.trans interior_subset
  have hpdKm : ∀ x ∈ Km, (mt χ m0 x).PosDef := fun x hx => hpd x (hK1K' (hKmK1 hx))
  obtain ⟨C1, hC1, S1⟩ := stage1_abs hmt hz hzc (O := interior K3) isOpen_interior hK1 hK' hK1' hK'3 hpd
  obtain ⟨C2, hC2, S2⟩ := stage2_abs hmt hz (O := interior K1) isOpen_interior hKh hKm hK1
    hKhm hKm1 interior_subset hpdKm
  -- the global cut-off inverse of `κ`
  set c0 : E n → ℂ := fun x => (χ x : ℂ) * (κ x)⁻¹ with hc0def
  have hc0s : ContDiff ℝ ∞ c0 := by
    refine contDiff_of_ts hΩ ((Complex.ofRealCLM.contDiff.comp hχ).contDiffOn.mul (hκ.inv hκ0)) ?_
    refine (tsupport_mul_subset_left).trans ?_
    refine hχΩ.trans' (closure_mono fun x hx h0 => hx ?_)
    simp [h0]
  have hc0 : Continuous c0 := hc0s.continuous
  have hc0K : ∀ x ∈ K3, c0 x = (κ x)⁻¹ := fun x hx => by simp [hc0def, hχ1' x hx]
  obtain ⟨Bk0, hBk0⟩ := hK3.exists_bound_of_continuousOn hc0.continuousOn
  set Bk : ℝ := max Bk0 0 with hBkdef
  have hBk : 0 ≤ Bk := le_max_right _ _
  have hBkK : ∀ x ∈ K3, ‖(κ x)⁻¹‖ ≤ Bk := fun x hx => by
    rw [← hc0K x hx]; exact (hBk0 x hx).trans (le_max_left _ _)
  obtain ⟨Bc0, hBc0⟩ := ae_bound_top (hc K3 hK3Ω hK3)
  set Bc : ℝ := max Bc0 0 with hBcdef
  have hBc : 0 ≤ Bc := le_max_right _ _
  have hBcK : ∀ᵐ x ∂volume.restrict K3, ‖L.c x‖ ≤ Bc := hBc0.mono fun x hx => hx.trans (le_max_left _ _)
  set Bg : ℝ := 1 + 2 * (Bc * Bk) ^ 2 + 2 * Bk ^ 2 with hBgdef
  have hBg : 0 ≤ Bg := by positivity
  have hKhK' : Kh ⊆ K' := hKhKm.trans (hKmK1.trans hK1K')
  refine ⟨Kh, C1 * Bg + C2 * (C1 * Bg + Bg), hKh, hKKh, hKhK', by positivity, ?_⟩
  intro u f hu hf hvws
  have hu3 : MemLp (K3.indicator u) 2 volume := memLp_ind hK3 (hu K3 hK3Ω hK3)
  have hf3 : MemLp (K3.indicator (fun x => f x / κ x)) 2 volume := by
    have : K3.indicator (fun x => f x / κ x) = K3.indicator (fun x => c0 x * f x) := by
      funext x
      by_cases hx : x ∈ K3
      · simp [Set.indicator_of_mem hx, hc0K x hx, div_eq_mul_inv, mul_comm]
      · simp [hx]
    rw [this]
    exact memLp_ind_mul hK3 hc0 (hf K3 hK3Ω hK3)
  have hcu3 : MemLp (fun x => L.c x / κ x * K3.indicator u x) 2 volume := by
    have : (fun x => L.c x / κ x * K3.indicator u x) =
        K3.indicator (fun x => (L.c x * c0 x) * u x) := by
      funext x
      by_cases hx : x ∈ K3
      · simp [Set.indicator_of_mem hx, hc0K x hx, div_eq_mul_inv]
      · simp [hx]
    rw [this, memLp_indicator_iff_restrict hK3.measurableSet.nullMeasurableSet]
    have hcm : AEStronglyMeasurable (L.c) (volume.restrict K3) := (hc K3 hK3Ω hK3).aestronglyMeasurable
    refine (hu K3 hK3Ω hK3).of_le_mul (c := Bc * Bk)
      ((hcm.mul hc0.aestronglyMeasurable).mul (hu K3 hK3Ω hK3).aestronglyMeasurable) ?_
    filter_upwards [hBcK, ae_restrict_mem hK3.measurableSet] with x hx hxK
    rw [norm_mul, norm_mul, hc0K x hxK]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hx (hBkK x hxK) (norm_nonneg _) hBc) (norm_nonneg _)
  have hg1 : MemLp (fun x => K3.indicator (fun x => f x / κ x) x - L.c x / κ x * K3.indicator u x) 2
      volume := hf3.sub hcu3
  have hrel1 : ∀ ψ : E n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ interior K3 →
      ∫ x, K3.indicator u x * (-(Zt (mt χ m0) ψ x) -
        ∑ i, d1 (fun z => zt χ m0 L κ i z * ψ z) i x) =
      ∫ x, (K3.indicator (fun x => f x / κ x) x - L.c x / κ x * K3.indicator u x) * ψ x :=
    fun ψ hψ hψc hψO => hrel_of_vws hΩ hκ hκ0 hb hLa' hχ hχc hχΩ hmt
      (fun x hx => hχ1' x (interior_subset hx)) interior_subset hvws hu3 hf3 hcu3 hψ hψc hψO
  obtain ⟨w, hw1, hw2, hw3⟩ := S1 _ _ hu3 hg1 hrel1
  have hI1K3 : interior K1 ⊆ interior K3 := interior_subset.trans (hK1K'.trans hK'3)
  obtain ⟨gg, hgg1, hgg2, hgg3⟩ := S2 _ _ w hg1 hw1 (hw2 ⟨interior K1, isOpen_interior⟩ interior_subset)
    (fun ψ hψ hψc hψO => hrel1 ψ hψ hψc (hψO.trans hI1K3))
  have hKhK1 : Kh ⊆ K1 := hKhKm.trans hKmK1
  have hwK : ∀ V : TopologicalSpace.Opens (E n), (V : Set (E n)) ⊆ Kh →
      TauCeti.HasWeakFDerivOn volume V u (fun x => ofCoords fun k => w k x) := fun V hV => by
    refine (hw2 V (hV.trans hKhK1)).congr_ae ?_
    refine (ae_restrict_iff' V.isOpen.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    have : x ∈ K3 := hK'K3 (hK1K' (hKhK1 (hV hx)))
    simp [Set.indicator_of_mem this]
  have hVΩ : interior Kh ⊆ Ω := interior_subset.trans (hKhK'.trans hK'Ω)
  have hjet := jet_ae hΩ ha hb hsymL hc (V := ⟨interior Kh, isOpen_interior⟩) hVΩ hu hf hvws
    (hwK ⟨interior Kh, isOpen_interior⟩ interior_subset)
    (fun i => hgg2 i ⟨interior Kh, isOpen_interior⟩ interior_subset)
  -- pointwise bound for the data on `K'`
  have hpt : ∀ᵐ x ∂volume.restrict K', ‖K3.indicator u x‖ ^ 2 +
      ‖K3.indicator (fun x => f x / κ x) x - L.c x / κ x * K3.indicator u x‖ ^ 2 ≤
      Bg * (‖u x‖ ^ 2 + ‖f x‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hK'K3 hBcK,
      ae_restrict_mem hK'.measurableSet] with x hx hxK
    have hx3 : x ∈ K3 := hK'K3 hxK
    simp only [Set.indicator_of_mem hx3]
    have h1 : ‖f x / κ x‖ ≤ Bk * ‖f x‖ := by
      rw [div_eq_mul_inv, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hBkK x hx3 |>.trans le_rfl) (norm_nonneg _) |>.trans_eq' rfl
    have h2 : ‖L.c x / κ x * u x‖ ≤ Bc * Bk * ‖u x‖ := by
      rw [div_eq_mul_inv, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hx (hBkK x hx3) (norm_nonneg _) hBc)
        (norm_nonneg _)
    have h3 : ‖f x / κ x - L.c x / κ x * u x‖ ≤ Bk * ‖f x‖ + Bc * Bk * ‖u x‖ :=
      (norm_sub_le _ _).trans (add_le_add h1 h2)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have hu0 : 0 ≤ ‖u x‖ ^ 2 := by positivity
    have hf0 : 0 ≤ ‖f x‖ ^ 2 := by positivity
    have e1 : 0 ≤ (Bc * Bk) ^ 2 := by positivity
    have e2 : 0 ≤ Bk ^ 2 := by positivity
    nlinarith [sq_nonneg (Bk * ‖f x‖ - Bc * Bk * ‖u x‖), mul_nonneg e1 hu0, mul_nonneg e2 hf0,
      mul_nonneg e1 hf0, mul_nonneg e2 hu0]
  have iA : Integrable (fun x => ‖K3.indicator u x‖ ^ 2 +
      ‖K3.indicator (fun x => f x / κ x) x - L.c x / κ x * K3.indicator u x‖ ^ 2) volume :=
    hu3.norm.integrable_sq.add hg1.norm.integrable_sq
  have iB : Integrable (fun x => ‖u x‖ ^ 2 + ‖f x‖ ^ 2) (volume.restrict K') :=
    (hu K' hK'Ω hK').norm.integrable_sq.add (hf K' hK'Ω hK').norm.integrable_sq
  have H0 : ∫ x in K', (‖K3.indicator u x‖ ^ 2 +
      ‖K3.indicator (fun x => f x / κ x) x - L.c x / κ x * K3.indicator u x‖ ^ 2) ≤
      Bg * ∫ x in K', (‖u x‖ ^ 2 + ‖f x‖ ^ 2) := by
    rw [← integral_const_mul]
    exact integral_mono_ae iA.integrableOn (iB.const_mul Bg) hpt
  refine ⟨w, gg, fun k => (hw1 k).mono_measure (Measure.restrict_mono hKhK1 le_rfl), hgg1, hwK,
    hgg2, hjet, ?_⟩
  set R : ℝ := ∫ x in K', (‖u x‖ ^ 2 + ‖f x‖ ^ 2) with hR
  have hwI : ∀ S : Set (E n), S ⊆ K1 → Integrable (fun x => ∑ k, ‖w k x‖ ^ 2) (volume.restrict S) :=
    fun S hS => integrable_finsetSum _ fun k _ =>
      ((hw1 k).mono_measure (Measure.restrict_mono hS le_rfl)).norm.integrable_sq
  have hnn : ∀ x : E n, 0 ≤ ∑ k, ‖w k x‖ ^ 2 := fun x => Finset.sum_nonneg fun k _ => by positivity
  have E1 : ∫ x in K1, ∑ k, ‖w k x‖ ^ 2 ≤ C1 * (Bg * R) :=
    hw3.trans (mul_le_mul_of_nonneg_left H0 hC1)
  have E1h : ∫ x in Kh, ∑ k, ‖w k x‖ ^ 2 ≤ C1 * (Bg * R) :=
    (setIntegral_mono_set (hwI K1 le_rfl) (Eventually.of_forall hnn)
      (Eventually.of_forall hKhK1)).trans E1
  have E1m : ∫ x in Km, ∑ k, ‖w k x‖ ^ 2 ≤ C1 * (Bg * R) :=
    (setIntegral_mono_set (hwI K1 le_rfl) (Eventually.of_forall hnn)
      (Eventually.of_forall hKmK1)).trans E1
  have ig1 : Integrable (fun x => ‖K3.indicator (fun x => f x / κ x) x -
      L.c x / κ x * K3.indicator u x‖ ^ 2) volume := hg1.norm.integrable_sq
  have E3 : ∫ x in Km, ‖K3.indicator (fun x => f x / κ x) x -
      L.c x / κ x * K3.indicator u x‖ ^ 2 ≤ Bg * R := by
    refine le_trans ?_ H0
    refine (setIntegral_mono_set ig1.integrableOn (Eventually.of_forall fun x => by positivity)
      (Eventually.of_forall (hKmK1.trans hK1K'))).trans ?_
    exact setIntegral_mono ig1.integrableOn iA.integrableOn fun x => by
      have : 0 ≤ ‖K3.indicator u x‖ ^ 2 := by positivity
      linarith
  have E2 : ∫ x in Kh, ∑ i, ∑ a, ‖gg i a x‖ ^ 2 ≤ C2 * (C1 * (Bg * R) + Bg * R) := by
    refine hgg3.trans (mul_le_mul_of_nonneg_left ?_ hC2)
    rw [integral_add (hwI Km hKmK1) (ig1.integrableOn)]
    exact add_le_add E1m E3
  have iggs : Integrable (fun x => ∑ i, ∑ a, ‖gg i a x‖ ^ 2) (volume.restrict Kh) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => (hgg1 i a).norm.integrable_sq
  rw [integral_add (hwI Kh hKhK1) iggs]
  calc _ ≤ C1 * (Bg * R) + C2 * (C1 * (Bg * R) + Bg * R) := add_le_add E1h E2
    _ = _ := by ring

end LocalCalderon.Thm21.IH
