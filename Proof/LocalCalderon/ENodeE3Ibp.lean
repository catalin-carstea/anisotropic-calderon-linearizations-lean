module
public import Proof.LocalCalderon.ENodeE3MassB
public import Proof.LocalCalderon.InteriorH2Calc
import Mathlib

/-! Integration by parts for `Lᵀ` against smooth functions; smooth very weak solutions (E3). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem e3_int_add_congr {f f' h : E n → ℂ} (hf : Integrable f) (hf' : Integrable f')
    (he : ∫ x, f x = ∫ x, f' x) : ∫ x, (f x + h x) = ∫ x, (f' x + h x) := by
  by_cases hh : Integrable h
  · rw [integral_add hf hh, integral_add hf' hh, he]
  · have h1 : ¬ Integrable (fun x => f x + h x) := fun hi =>
      hh ((hi.sub hf).congr (ae_of_all _ fun x => by simp))
    have h2 : ¬ Integrable (fun x => f' x + h x) := fun hi =>
      hh ((hi.sub hf').congr (ae_of_all _ fun x => by simp))
    rw [integral_undef h1, integral_undef h2]

theorem e3_d1_smooth {g : E n → ℂ} (hg : ContDiff ℝ ∞ g) (k : Fin n) : ContDiff ℝ ∞ (d1 g k) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem e3_d1_cpt {g : E n → ℂ} (hg : HasCompactSupport g) (k : Fin n) :
    HasCompactSupport (d1 g k) :=
  hg.fderiv_apply (𝕜 := ℝ) (axis k)

theorem e3_int_cc {f : E n → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) : Integrable f :=
  hf.integrable_of_hasCompactSupport hc

theorem e3_sum_sub {X : Fin n → Fin n → E n → ℂ} {Y : Fin n → E n → ℂ}
    (hX : ∀ i k, Integrable (X i k)) (hY : ∀ i, Integrable (Y i)) :
    ∫ x, ((-∑ i, ∑ k, X i k x) - ∑ i, Y i x) =
      -(∑ i, ∑ k, ∫ x, X i k x) - ∑ i, ∫ x, Y i x := by
  have h1 : Integrable fun x => ∑ i, ∑ k, X i k x :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hX i k
  have h2 : Integrable fun x => ∑ i, Y i x := integrable_finsetSum _ fun i _ => hY i
  have h1n : Integrable fun x => -∑ i, ∑ k, X i k x := h1.neg
  rw [integral_sub h1n h2, integral_neg, integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun k _ => hX i k, integral_finsetSum _ fun i _ => hY i]
  congr 2
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => hX i k

theorem e3_sum_add {X : Fin n → Fin n → E n → ℂ} {Y : Fin n → E n → ℂ}
    (hX : ∀ i k, Integrable (X i k)) (hY : ∀ i, Integrable (Y i)) :
    ∫ x, ((-∑ i, ∑ k, X i k x) + ∑ i, Y i x) =
      -(∑ i, ∑ k, ∫ x, X i k x) + ∑ i, ∫ x, Y i x := by
  have h1 : Integrable fun x => ∑ i, ∑ k, X i k x :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hX i k
  have h2 : Integrable fun x => ∑ i, Y i x := integrable_finsetSum _ fun i _ => hY i
  have h1n : Integrable fun x => -∑ i, ∑ k, X i k x := h1.neg
  rw [integral_add h1n h2, integral_neg, integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun k _ => hX i k, integral_finsetSum _ fun i _ => hY i]
  congr 2
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => hX i k

/-- Integration by parts for the formal transpose against a smooth function. -/
theorem e3_ibp_op (L : Op n) {U : Set (E n)} (hU : IsOpen U)
    (ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => L.a x i k) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => L.b x i) U) {w : E n → ℂ} (hw : ContDiff ℝ ∞ w)
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x, w x * L.appT φ x = ∫ x, L.app w x * φ x := by
  have hA : ∀ i k, ContDiff ℝ ∞ (fun z => L.a z i k * φ z) := fun i k =>
    Cross.contDiff_mul_of_tsub hU (ha i k) hφ hφU
  have hBs : ∀ i, ContDiff ℝ ∞ (fun z => L.b z i * φ z) := fun i =>
    Cross.contDiff_mul_of_tsub hU (hb i) hφ hφU
  have hAc : ∀ i k, HasCompactSupport (fun z => L.a z i k * φ z) := fun i k =>
    hφc.mul_left (f := fun z => L.a z i k)
  have hBc : ∀ i, HasCompactSupport (fun z => L.b z i * φ z) := fun i =>
    hφc.mul_left (f := fun z => L.b z i)
  have h1 : ContDiff ℝ 1 w := hw.of_le (by simp)
  -- the two integrations by parts
  have I2 : ∀ i k, ∫ x, w x * d2 (fun z => L.a z i k * φ z) i k x =
      ∫ x, d2 w k i x * (L.a x i k * φ x) := by
    intro i k
    have e1 := IH.ibp h1 ((e3_d1_smooth (hA i k) k).of_le (by simp))
      (e3_d1_cpt (hAc i k) k) i
    have e2 := IH.ibp ((e3_d1_smooth hw i).of_le (by simp)) ((hA i k).of_le (by simp))
      (hAc i k) k
    change ∫ x, w x * d1 (d1 (fun z => L.a z i k * φ z) k) i x = _
    rw [e1, e2, neg_neg]
    rfl
  have I1 : ∀ i, ∫ x, w x * d1 (fun z => L.b z i * φ z) i x =
      -∫ x, d1 w i x * (L.b x i * φ x) := fun i =>
    IH.ibp h1 ((hBs i).of_le (by simp)) (hBc i) i
  -- integrability of the terms
  have hw0 := hw.continuous
  have iL2 : ∀ i k, Integrable fun x => w x * d2 (fun z => L.a z i k * φ z) i k x := fun i k =>
    e3_int_cc (hw0.mul (e3_d1_smooth (e3_d1_smooth (hA i k) k) i).continuous)
      ((e3_d1_cpt (e3_d1_cpt (hAc i k) k) i).mul_left)
  have iL1 : ∀ i, Integrable fun x => w x * d1 (fun z => L.b z i * φ z) i x := fun i =>
    e3_int_cc (hw0.mul (e3_d1_smooth (hBs i) i).continuous) ((e3_d1_cpt (hBc i) i).mul_left)
  have iR2 : ∀ i k, Integrable fun x => d2 w k i x * (L.a x i k * φ x) := fun i k =>
    e3_int_cc ((e3_d1_smooth (e3_d1_smooth hw i) k).continuous.mul (hA i k).continuous)
      (hAc i k).mul_left
  have iR1 : ∀ i, Integrable fun x => d1 w i x * (L.b x i * φ x) := fun i =>
    e3_int_cc ((e3_d1_smooth hw i).continuous.mul (hBs i).continuous) (hBc i).mul_left
  -- split
  have eL : ∀ x, w x * L.appT φ x =
      ((-∑ i, ∑ k, w x * d2 (fun z => L.a z i k * φ z) i k x) -
        ∑ i, w x * d1 (fun z => L.b z i * φ z) i x) + w x * (L.c x * φ x) := fun x => by
    simp only [Op.appT, mul_add, mul_sub, mul_neg, Finset.mul_sum]
  have hsym : ∀ x i k, fderiv ℝ (fderiv ℝ w) x (axis i) (axis k) = d2 w k i x := fun x i k => by
    rw [PU.d2_eq_fderiv (hw.contDiffAt.of_le (by simp)) k i]
    exact (hw.contDiffAt.isSymmSndFDerivAt (by simp)) (axis i) (axis k)
  have eR : ∀ x, L.app w x * φ x =
      ((-∑ i, ∑ k, d2 w k i x * (L.a x i k * φ x)) + ∑ i, d1 w i x * (L.b x i * φ x)) +
        w x * (L.c x * φ x) := fun x => by
    have s2 : (∑ i, ∑ k, L.a x i k * fderiv ℝ (fderiv ℝ w) x (axis i) (axis k)) * φ x =
        ∑ i, ∑ k, d2 w k i x * (L.a x i k * φ x) := by
      simp only [Finset.sum_mul, hsym]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have s1 : (∑ i, L.b x i * fderiv ℝ w x (axis i)) * φ x =
        ∑ i, d1 w i x * (L.b x i * φ x) := by
      simp only [Finset.sum_mul, d1]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Op.app, Op.jet]
    rw [add_mul, add_mul, neg_mul, s2, s1]
    ring
  simp only [eL, eR]
  refine e3_int_add_congr ?_ ?_ ?_
  · exact ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      iL2 i k).neg).sub (integrable_finsetSum _ fun i _ => iL1 i)
  · exact ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      iR2 i k).neg).add (integrable_finsetSum _ fun i _ => iR1 i)
  refine (e3_sum_sub (X := fun i k x => w x * d2 (fun z => L.a z i k * φ z) i k x)
    (Y := fun i x => w x * d1 (fun z => L.b z i * φ z) i x) iL2 iL1).trans ?_
  refine Eq.trans ?_ (e3_sum_add (X := fun i k x => d2 w k i x * (L.a x i k * φ x))
    (Y := fun i x => d1 w i x * (L.b x i * φ x)) iR2 iR1).symm
  simp only [I2, I1, Finset.sum_neg_distrib, sub_neg_eq_add]

theorem e3_app_local_eq (L : Op n) {u v : E n → ℂ} {x : E n} (h : v =ᶠ[𝓝 x] u) :
    L.app v x = L.app u x := by
  unfold Op.app Op.jet
  rw [h.fderiv_eq (𝕜 := ℝ), h.fderiv (𝕜 := ℝ) |>.fderiv_eq (𝕜 := ℝ), h.self_of_nhds]

/-- A smooth function on `U`, cut off to a global test function equal to it near `K`. -/
theorem e3_cut_ext {K U : Set (E n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U) :
    ∃ v : E n → ℂ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U ∧
      ∃ V : Set (E n), IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, v x = u x := by
  obtain ⟨ζ, hζ, hζc, hζU, V, hV, hKV, hζV⟩ := e3_exists_cutoff hK hU hKU
  have hζ' : ContDiff ℝ ∞ (fun z => (ζ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hζ
  have hts : tsupport (fun z => (ζ z : ℂ)) ⊆ tsupport ζ :=
    tsupport_comp_subset Complex.ofReal_zero _
  refine ⟨fun z => u z * (ζ z : ℂ), Cross.contDiff_mul_of_tsub hU hu hζ' (hts.trans hζU),
    (hζc.comp_left Complex.ofReal_zero).mul_left,
    (tsupport_mul_subset_right).trans (hts.trans hζU), V, hV, hKV, fun x hx => ?_⟩
  simp [hζV x hx]

/-- A smooth very weak solution of `L u = 0` solves it almost everywhere. -/
theorem e3_app_zero (L : Op n) {U : Set (E n)} (hU : IsOpen U) (hL : L.Admissible U)
    {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U)
    (hs : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * L.appT φ x = 0) :
    ∀ᵐ x ∂(volume : Measure (E n)), x ∈ U → L.app u x = 0 := by
  have gA := Cross.goodOp_app hL hU
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ ?_
  · rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hKU hK
    obtain ⟨v, hv, hvc, hvU, V, hV, hKV, hvV⟩ := e3_cut_ext hK hU hKU hu
    have : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have hi : IntegrableOn (L.app v) K :=
      (e3_memLp_cpt gA ⟨hv, hvc, hvU⟩ hK).integrable (by norm_num)
    exact hi.congr_fun (fun x hx => e3_app_local_eq L
      (Filter.eventually_of_mem (hV.mem_nhds (hKV hx)) hvV)) hK.measurableSet
  · intro g hg hgc hgU
    set φ : E n → ℂ := fun x => (g x : ℂ)
    have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hg
    have hφc : HasCompactSupport φ := hgc.comp_left Complex.ofReal_zero
    have hφU : tsupport φ ⊆ U := (tsupport_comp_subset Complex.ofReal_zero _).trans hgU
    obtain ⟨v, hv, hvc, hvU, V, hV, hKV, hvV⟩ := e3_cut_ext hφc hU hφU hu
    have h1 := hs φ hφ hφc hφU
    have h2 : ∫ x, u x * L.appT φ x = ∫ x, v x * L.appT φ x := by
      congr 1; funext x
      by_cases hx : x ∈ tsupport φ
      · rw [hvV x (hKV hx)]
      · simp [Cross.appT_local L (Cross.ev_zero_of_notMem hx)]
    have h3 := e3_ibp_op L hU hL.1 hL.2.1 hv hφ hφc hφU
    have h4 : ∫ x, L.app v x * φ x = ∫ x, g x • L.app u x := by
      congr 1; funext x
      rw [Complex.real_smul, mul_comm]
      by_cases hx : x ∈ tsupport φ
      · rw [e3_app_local_eq L (Filter.eventually_of_mem (hV.mem_nhds (hKV hx)) hvV)]
      · simp [φ, image_eq_zero_of_notMem_tsupport hx]
    rw [← h4, ← h3, ← h2, h1]

end LocalCalderon.Thm21.Geom
