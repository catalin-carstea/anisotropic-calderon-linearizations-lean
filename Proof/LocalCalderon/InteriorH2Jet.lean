module

public import Proof.LocalCalderon.InteriorH2Vec
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! The almost everywhere equation for `H²` very weak solutions. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

theorem tsupport_d1_subset {θ : E n → ℂ} (k : Fin n) : tsupport (d1 θ k) ⊆ tsupport θ :=
  closure_minimal (fun x hx => tsupport_fderiv_subset ℝ
    (subset_tsupport _ (fun h0 => (show fderiv ℝ θ x (axis k) ≠ 0 from hx) (by simp [h0]))))
    (isClosed_tsupport θ)

theorem locInt_of_compact {V : Set (E n)} (hV : IsOpen V) {F : E n → ℂ}
    (h : ∀ K ⊆ V, IsCompact K → IntegrableOn F K volume) : LocallyIntegrableOn F V volume :=
  (locallyIntegrableOn_iff hV.isLocallyClosed).2 h

theorem integrableOn_of_L2 {F : E n → ℂ} {K : Set (E n)} (hK : IsCompact K)
    (h : MemLp F 2 (volume.restrict K)) : IntegrableOn F K volume := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact h.integrable (by norm_num)

theorem jet_ae {Ω : Set (E n)} (hΩ : IsOpen Ω) {L : Op n}
    (ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => L.a x i k) Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => L.b x i) Ω)
    (hasym : ∀ x ∈ Ω, ∀ i k, L.a x i k = L.a x k i) (hc : LInfLoc Ω L.c)
    {V : TopologicalSpace.Opens (E n)} (hVΩ : (V : Set (E n)) ⊆ Ω) {u f : E n → ℂ}
    (hu : L2Loc Ω u) (hf : L2Loc Ω f)
    (hvws : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, u x * L.appT φ x = ∫ x, f x * φ x)
    {w : Fin n → E n → ℂ} {g : Fin n → Fin n → E n → ℂ}
    (hw : TauCeti.HasWeakFDerivOn volume V u (fun x => ofCoords fun k => w k x))
    (hg : ∀ i, TauCeti.HasWeakFDerivOn volume V (w i) (fun x => ofCoords fun a => g i a x)) :
    ∀ᵐ x ∂volume.restrict (V : Set (E n)), L.jet u (DuOf w) (D2Of g) x = f x := by
  have hVo : IsOpen (V : Set (E n)) := V.isOpen
  have hul : LocallyIntegrableOn u V volume := (TauCeti.hasWeakFDerivOn_iff.1 hw 0).locallyIntegrableOn
  have hwl : ∀ i, LocallyIntegrableOn (w i) V volume := fun i => by
    have := (TauCeti.hasWeakFDerivOn_iff.1 hw (axis i)).locallyIntegrableOn_deriv
    simpa [ofCoords_axis] using this
  have hgl : ∀ i k, LocallyIntegrableOn (g i k) V volume := fun i k => by
    have := (TauCeti.hasWeakFDerivOn_iff.1 (hg i) (axis k)).locallyIntegrableOn_deriv
    simpa [ofCoords_axis] using this
  have hcu : LocallyIntegrableOn (fun x => L.c x * u x) V volume := by
    refine locInt_of_compact hVo fun K hKV hK => ?_
    refine integrableOn_of_L2 hK ?_
    exact (hc K (hKV.trans hVΩ) hK).mul (hu K (hKV.trans hVΩ) hK) (r := 2)
  have hfl : LocallyIntegrableOn f V volume :=
    locInt_of_compact hVo fun K hKV hK => integrableOn_of_L2 hK (hf K (hKV.trans hVΩ) hK)
  -- the main identity, for a test function supported in `V`
  have key : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ x, (L.jet u (DuOf w) (D2Of g) x - f x) * φ x = 0 := by
    intro φ hφ hφc hφV
    have hφΩ : tsupport φ ⊆ Ω := hφV.trans hVΩ
    set θ : Fin n → Fin n → E n → ℂ := fun i k z => L.a z i k * φ z with hθdef
    set η : Fin n → E n → ℂ := fun i z => L.b z i * φ z with hηdef
    have hθ : ∀ i k, ContDiff ℝ ∞ (θ i k) := fun i k =>
      contDiff_of_ts hΩ ((ha i k).mul hφ.contDiffOn) ((tsupport_mul_subset_right).trans hφΩ)
    have hη : ∀ i, ContDiff ℝ ∞ (η i) := fun i =>
      contDiff_of_ts hΩ ((hb i).mul hφ.contDiffOn) ((tsupport_mul_subset_right).trans hφΩ)
    have sθ : ∀ i k, HasCompactSupport (θ i k) := fun i k => hφc.mul_left
    have sη : ∀ i, HasCompactSupport (η i) := fun i => hφc.mul_left
    have tθ : ∀ i k, tsupport (θ i k) ⊆ V := fun i k =>
      (tsupport_mul_subset_right (f := fun z => L.a z i k) (g := φ)).trans hφV
    have tη : ∀ i, tsupport (η i) ⊆ V := fun i =>
      (tsupport_mul_subset_right (f := fun z => L.b z i) (g := φ)).trans hφV
    -- integration by parts
    have I2 : ∀ i k, ∫ x, u x * d1 (d1 (θ i k) k) i x = ∫ x, g i k x * θ i k x := by
      intro i k
      have h1 := ibp_coord hw i (contDiff_d1_top (hθ i k) k) (hasCompactSupport_d1 (sθ i k) k)
        ((tsupport_d1_subset k).trans (tθ i k))
      have h2 := ibp_coord (hg i) k (hθ i k) (sθ i k) (tθ i k)
      rw [h1, h2, neg_neg]
    have I1 : ∀ i, ∫ x, u x * d1 (η i) i x = -∫ x, w i x * η i x := fun i =>
      ibp_coord hw i (hη i) (sη i) (tη i)
    -- integrability
    have iu2 : ∀ i k, Integrable (fun x => u x * d1 (d1 (θ i k) k) i x) volume := fun i k =>
      integrable_mul_cs hul (contDiff_d1_top (contDiff_d1_top (hθ i k) k) i).continuous
        (hasCompactSupport_d1 (hasCompactSupport_d1 (sθ i k) k) i)
        (((tsupport_d1_subset i).trans (tsupport_d1_subset k)).trans (tθ i k))
    have iu1 : ∀ i, Integrable (fun x => u x * d1 (η i) i x) volume := fun i =>
      integrable_mul_cs hul (contDiff_d1_top (hη i) i).continuous (hasCompactSupport_d1 (sη i) i)
        ((tsupport_d1_subset i).trans (tη i))
    have ig : ∀ i k, Integrable (fun x => g i k x * θ i k x) volume := fun i k =>
      integrable_mul_cs (hgl i k) (hθ i k).continuous (sθ i k) (tθ i k)
    have iw : ∀ i, Integrable (fun x => w i x * η i x) volume := fun i =>
      integrable_mul_cs (hwl i) (hη i).continuous (sη i) (tη i)
    have icu : Integrable (fun x => L.c x * u x * φ x) volume :=
      integrable_mul_cs hcu hφ.continuous hφc hφV
    have iuc : Integrable (fun x => u x * (L.c x * φ x)) volume := by
      refine icu.congr (Eventually.of_forall fun x => ?_)
      simp only; ring
    have hApp : ∀ x, u x * L.appT φ x = -(∑ i, ∑ k, u x * d1 (d1 (θ i k) k) i x) -
        (∑ i, u x * d1 (η i) i x) + u x * (L.c x * φ x) := by
      intro x
      simp only [Op.appT, mul_add, mul_sub, mul_neg, Finset.mul_sum]
      rfl
    have iA : Integrable (fun x => ∑ i, ∑ k, u x * d1 (d1 (θ i k) k) i x) volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => iu2 i k
    have iB : Integrable (fun x => ∑ i, u x * d1 (η i) i x) volume :=
      integrable_finsetSum _ fun i _ => iu1 i
    have iG : Integrable (fun x => ∑ i, ∑ k, g i k x * θ i k x) volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ig i k
    have iW : Integrable (fun x => ∑ i, w i x * η i x) volume :=
      integrable_finsetSum _ fun i _ => iw i
    have sumA : ∫ x, ∑ i, ∑ k, u x * d1 (d1 (θ i k) k) i x = ∑ i, ∑ k, ∫ x, g i k x * θ i k x := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => iu2 i k]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun k _ => iu2 i k]
      exact Finset.sum_congr rfl fun k _ => I2 i k
    have sumB : ∫ x, ∑ i, u x * d1 (η i) i x = -∑ i, ∫ x, w i x * η i x := by
      rw [integral_finsetSum _ fun i _ => iu1 i, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => I1 i
    have sumG : ∫ x, ∑ i, ∑ k, g i k x * θ i k x = ∑ i, ∑ k, ∫ x, g i k x * θ i k x := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ig i k]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => ig i k
    have sumW : ∫ x, ∑ i, w i x * η i x = ∑ i, ∫ x, w i x * η i x :=
      integral_finsetSum _ fun i _ => iw i
    have E1 : ∫ x, u x * L.appT φ x =
        ∫ x, (-(∑ i, ∑ k, g i k x * θ i k x) + ∑ i, w i x * η i x + L.c x * u x * φ x) := by
      have e1 : ∫ x, u x * L.appT φ x =
          -(∫ x, ∑ i, ∑ k, u x * d1 (d1 (θ i k) k) i x) - (∫ x, ∑ i, u x * d1 (η i) i x) +
            ∫ x, u x * (L.c x * φ x) := by
        have iAn : Integrable (fun x => -∑ i, ∑ k, u x * d1 (d1 (θ i k) k) i x) volume := iA.neg
        have iAB : Integrable (fun x => -(∑ i, ∑ k, u x * d1 (d1 (θ i k) k) i x) -
            ∑ i, u x * d1 (η i) i x) volume := iAn.sub iB
        rw [← integral_neg, ← integral_sub iAn iB, ← integral_add iAB iuc]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact hApp x
      have e2 : ∫ x, (-(∑ i, ∑ k, g i k x * θ i k x) + ∑ i, w i x * η i x + L.c x * u x * φ x) =
          -(∫ x, ∑ i, ∑ k, g i k x * θ i k x) + (∫ x, ∑ i, w i x * η i x) + ∫ x, L.c x * u x * φ x := by
        have iGn : Integrable (fun x => -∑ i, ∑ k, g i k x * θ i k x) volume := iG.neg
        have iGW : Integrable (fun x => -(∑ i, ∑ k, g i k x * θ i k x) + ∑ i, w i x * η i x) volume :=
          iGn.add iW
        rw [integral_add iGW icu, integral_add iGn iW, integral_neg]
      rw [e1, e2, sumA, sumB, sumG, sumW]
      have : ∫ x, u x * (L.c x * φ x) = ∫ x, L.c x * u x * φ x :=
        integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
      rw [this]; ring
    -- compare with the jet
    have hjet : ∀ x, L.jet u (DuOf w) (D2Of g) x * φ x =
        -(∑ i, ∑ k, g i k x * θ i k x) + ∑ i, w i x * η i x + L.c x * u x * φ x := by
      intro x
      by_cases hx : φ x = 0
      · simp [hθdef, hηdef, hx]
      · have hxΩ : x ∈ Ω := hφΩ (subset_tsupport _ hx)
        simp only [Op.jet, D2Of_axis, DuOf_axis, hθdef, hηdef]
        have : ∑ i, ∑ k, L.a x i k * g k i x = ∑ i, ∑ k, L.a x i k * g i k x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hasym x hxΩ k i]
        have h3 : (∑ i, ∑ k, L.a x i k * g i k x) * φ x = ∑ i, ∑ k, g i k x * (L.a x i k * φ x) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        have h4 : (∑ i, L.b x i * w i x) * φ x = ∑ i, w i x * (L.b x i * φ x) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [add_mul, add_mul, neg_mul, this, h3, h4]
    have iExpr : Integrable (fun x => -(∑ i, ∑ k, g i k x * θ i k x) + ∑ i, w i x * η i x +
        L.c x * u x * φ x) volume := (iG.neg.add iW).add icu
    have ijφ : Integrable (fun x => L.jet u (DuOf w) (D2Of g) x * φ x) volume :=
      iExpr.congr (Eventually.of_forall fun x => (hjet x).symm)
    have ifφ : Integrable (fun x => f x * φ x) volume :=
      integrable_mul_cs hfl hφ.continuous hφc hφV
    have hF : ∫ x, (L.jet u (DuOf w) (D2Of g) x - f x) * φ x =
        (∫ x, L.jet u (DuOf w) (D2Of g) x * φ x) - ∫ x, f x * φ x := by
      rw [← integral_sub ijφ ifφ]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    have hJ : ∫ x, L.jet u (DuOf w) (D2Of g) x * φ x = ∫ x, u x * L.appT φ x := by
      rw [E1]; exact integral_congr_ae (Eventually.of_forall fun x => hjet x)
    rw [hF, hJ, hvws φ hφ hφc hφΩ, sub_self]
  have hFloc : LocallyIntegrableOn (fun x => L.jet u (DuOf w) (D2Of g) x - f x) V volume := by
    refine locInt_of_compact hVo fun K hKV hK => ?_
    have hKΩ : K ⊆ Ω := hKV.trans hVΩ
    have e : (fun x => L.jet u (DuOf w) (D2Of g) x - f x) = fun x =>
        -(∑ i, ∑ k, L.a x i k * g k i x) + (∑ i, L.b x i * w i x) + L.c x * u x - f x := by
      funext x
      simp only [Op.jet, D2Of_axis, DuOf_axis]
    rw [e]
    have i1 : ∀ i k, IntegrableOn (fun x => L.a x i k * g k i x) K volume := fun i k => by
      have := ((hgl k i).integrableOn_compact_subset hKV hK).mul_continuousOn
        ((ha i k).continuousOn.mono hKΩ) hK
      exact this.congr_fun (fun x _ => mul_comm _ _) hK.measurableSet
    have i2 : ∀ i, IntegrableOn (fun x => L.b x i * w i x) K volume := fun i => by
      have := ((hwl i).integrableOn_compact_subset hKV hK).mul_continuousOn
        ((hb i).continuousOn.mono hKΩ) hK
      exact this.congr_fun (fun x _ => mul_comm _ _) hK.measurableSet
    have i3 : IntegrableOn (fun x => L.c x * u x) K volume := hcu.integrableOn_compact_subset hKV hK
    have i4 : IntegrableOn f K volume := hfl.integrableOn_compact_subset hKV hK
    have s1 : IntegrableOn (fun x => ∑ i, ∑ k, L.a x i k * g k i x) K volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i1 i k
    have s2 : IntegrableOn (fun x => ∑ i, L.b x i * w i x) K volume :=
      integrable_finsetSum _ fun i _ => i2 i
    exact ((s1.neg.add s2).add i3).sub i4
  have := hVo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hFloc fun φ hφ hφc hφV => by
    have := key (fun x => (φ x : ℂ)) (Complex.ofRealCLM.contDiff.comp hφ)
      (hφc.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)) (by
        refine (closure_mono (fun x hx => ?_)).trans hφV
        intro h0; apply hx; simp [h0])
    simpa [Complex.real_smul, mul_comm] using this
  refine (ae_restrict_iff' hVo.measurableSet).2 ?_
  filter_upwards [this] with x hx hxV
  exact sub_eq_zero.1 (hx hxV)

end LocalCalderon.Thm21.IH
