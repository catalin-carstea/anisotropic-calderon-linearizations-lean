module

public import Proof.LocalCalderon.GreenB0Setup
public import Proof.LocalCalderon.ProductUCPTranspose
public import TauCeti.MeasureTheory.Function.Lp.Dual
import Proof.LocalCalderon.GreenJoint
import Mathlib

/-! B0, step 4: the transpose of `R` on a compact set `A`, obtained by `L²` duality; it solves
the transposed equation in the interior of `A`.  Its pointwise bound gives an `L¹` bound for `R`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 Metric
open TauCeti TauCeti.MeasureTheory
open scoped ContDiff Topology ENNReal NNReal

variable {n : ℕ} {L : Op n} {U : Opens (E n)} {R : (E n → ℂ) → E n → ℂ} {A : Set (E n)}

theorem B0Hyp.R_zero (H : B0Hyp L U R) : R 0 = 0 := by
  have h := H.lin 0 0 1
  rw [smul_zero, add_zero, one_smul] at h
  have := congrArg (· - R 0) h
  simpa using this.symm

theorem B0Hyp.memLp_R_ind (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U) {f : E n → ℂ}
    (hf : MemLp f 2 (volume.restrict A)) : MemLp (R (A.indicator f)) 2 (volume.restrict A) := by
  have h := admD_indicator hA le_rfl hf
  exact H.memLp_R hA hAU h.1 h.2 hA hAU

theorem B0Hyp.R_ind_lin (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U)
    {f₁ f₂ g : E n → ℂ} (c : ℂ) (h : g =ᵐ[volume.restrict A] f₁ + c • f₂) :
    R (A.indicator g) =ᵐ[volume.restrict A] R (A.indicator f₁) + c • R (A.indicator f₂) := by
  have e : A.indicator g =ᵐ[volume] A.indicator f₁ + c • A.indicator f₂ := by
    rw [← indicator_add_smul]
    exact indicator_ae_congr hA.isClosed.measurableSet h
  have := H.ae _ _ e
  rw [H.lin] at this
  exact ae_restrict_of_ae_restrict_of_subset hAU this

/-- The pairing `h ↦ ∫_A g · R(1_A h)` on `L²(A)`. -/
def tPairL (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U)
    (g : Lp ℂ 2 (volume.restrict A)) : Lp ℂ 2 (volume.restrict A) →ₗ[ℂ] ℂ where
  toFun h := ∫ x in A, g x * R (A.indicator h) x
  map_add' h₁ h₂ := by
    have e := H.R_ind_lin hA hAU (c := 1) (g := ⇑(h₁ + h₂)) (f₁ := h₁) (f₂ := h₂) (by
      filter_upwards [Lp.coeFn_add h₁ h₂] with z hz
      rw [hz]; simp)
    have i₁ : Integrable (fun x => g x * R (A.indicator h₁) x) (volume.restrict A) :=
      (Lp.memLp g).integrable_mul (H.memLp_R_ind hA hAU (Lp.memLp h₁))
    have i₂ : Integrable (fun x => g x * R (A.indicator h₂) x) (volume.restrict A) :=
      (Lp.memLp g).integrable_mul (H.memLp_R_ind hA hAU (Lp.memLp h₂))
    rw [← integral_add i₁ i₂]
    refine integral_congr_ae ?_
    filter_upwards [e] with z hz
    rw [hz]
    simp [mul_add]
  map_smul' c h := by
    have e := H.R_ind_lin hA hAU (c := c) (g := ⇑(c • h)) (f₁ := 0) (f₂ := h) (by
      filter_upwards [Lp.coeFn_smul c h] with z hz
      rw [hz]; simp)
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [e] with z hz
    rw [hz]
    simp only [indicator_zero', H.R_zero, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    ring

theorem B0Hyp.tPair_bound (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g h : Lp ℂ 2 (volume.restrict A),
      ‖tPairL H hA hAU g h‖ ≤ C * ‖g‖ * ‖h‖ := by
  obtain ⟨C, hC⟩ := H.bd A hAU hA
  refine ⟨max C 0, le_max_right _ _, fun g h => ?_⟩
  have hk := H.memLp_R_ind hA hAU (Lp.memLp h)
  have e1 : tPairL H hA hAU g h =
      Lp.dualEquiv ℂ (volume.restrict A) 2 2 (by simp) g (hk.toLp _) := by
    rw [Lp.dualEquiv_apply]
    change ∫ x in A, g x * R (A.indicator h) x = _
    refine integral_congr_ae ?_
    filter_upwards [hk.coeFn_toLp] with z hz
    rw [hz]
  rw [e1]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp]
  have h2 : (eLpNorm (R (A.indicator ⇑h)) 2 (volume.restrict A)).toReal ≤ max C 0 * ‖h‖ := by
    have a := admD_indicator hA le_rfl (Lp.memLp h)
    have := hC _ a.1 a.2
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hA.isClosed.measurableSet.nullMeasurableSet]
      at this
    rw [Lp.norm_def]
    calc _ ≤ (ENNReal.ofReal C * eLpNorm h 2 (volume.restrict A)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top h))
            this
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  calc ‖g‖ * _ ≤ ‖g‖ * (max C 0 * ‖h‖) := by gcongr
    _ = _ := by ring

/-- The pairing as a continuous functional. -/
def tPair (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U)
    (g : Lp ℂ 2 (volume.restrict A)) : StrongDual ℂ (Lp ℂ 2 (volume.restrict A)) :=
  (tPairL H hA hAU g).mkContinuousOfExistsBound (by
    obtain ⟨C, -, hC⟩ := H.tPair_bound hA hAU
    exact ⟨C * ‖g‖, fun h => hC g h⟩)

theorem tPair_apply (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U)
    (g h : Lp ℂ 2 (volume.restrict A)) :
    tPair H hA hAU g h = ∫ x in A, g x * R (A.indicator h) x := rfl

theorem tPair_norm_le (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖tPair H hA hAU g‖ ≤ C * ‖g‖ := by
  obtain ⟨C, hC0, hC⟩ := H.tPair_bound hA hAU
  exact ⟨C, hC0, fun g => ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun h => hC g h⟩

theorem tPair_add_smul (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U)
    (g₁ g₂ : Lp ℂ 2 (volume.restrict A)) (c : ℂ) :
    tPair H hA hAU (g₁ + c • g₂) = tPair H hA hAU g₁ + c • tPair H hA hAU g₂ := by
  ext h
  change _ = tPair H hA hAU g₁ h + c * tPair H hA hAU g₂ h
  simp only [tPair_apply]
  have hk := H.memLp_R_ind hA hAU (Lp.memLp h)
  have i₁ : Integrable (fun x => g₁ x * R (A.indicator h) x) (volume.restrict A) :=
    (Lp.memLp g₁).integrable_mul hk
  have i₂ : Integrable (fun x => c * (g₂ x * R (A.indicator h) x)) (volume.restrict A) :=
    ((Lp.memLp g₂).integrable_mul hk).const_mul c
  rw [← integral_const_mul, ← integral_add i₁ i₂]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add g₁ (c • g₂), Lp.coeFn_smul c g₂] with z h1 h2
  rw [h1]
  simp only [Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  ring

/-- The transpose of `R` on `A`. -/
def RT (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U) (g : E n → ℂ) : E n → ℂ := by
  classical
  exact if hg : MemLp g 2 (volume.restrict A) then
    A.indicator ⇑((Lp.dualEquiv ℂ (volume.restrict A) 2 2 (by simp)).symm
      (tPair H hA hAU (hg.toLp g)))
  else 0

theorem RT_of_memLp (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U) {g : E n → ℂ}
    (hg : MemLp g 2 (volume.restrict A)) :
    RT H hA hAU g = A.indicator ⇑((Lp.dualEquiv ℂ (volume.restrict A) 2 2 (by simp)).symm
      (tPair H hA hAU (hg.toLp g))) := by
  simp only [RT, dite_eq_left hg]

theorem RT_eq_zero_of_notMem (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U)
    (g : E n → ℂ) {x : E n} (hx : x ∉ A) : RT H hA hAU g x = 0 := by
  unfold RT
  split_ifs
  · exact indicator_of_notMem hx _
  · rfl

/-- **The transpose identity** `∫_A Rᵀg · h = ∫_A g · R(1_A h)`. -/
theorem RT_pair (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U) {g h : E n → ℂ}
    (hg : MemLp g 2 (volume.restrict A)) (hh : MemLp h 2 (volume.restrict A)) :
    ∫ x in A, RT H hA hAU g x * h x = ∫ x in A, g x * R (A.indicator h) x := by
  have hAm : MeasurableSet A := hA.isClosed.measurableSet
  set a := (Lp.dualEquiv ℂ (volume.restrict A) 2 2 (by simp)).symm
    (tPair H hA hAU (hg.toLp g)) with ha
  have e0 : ∀ᵐ x ∂(volume.restrict A), RT H hA hAU g x * h x = a x * hh.toLp h x := by
    filter_upwards [ae_restrict_mem hAm, hh.coeFn_toLp] with x hx hz
    rw [RT_of_memLp H hA hAU hg, indicator_of_mem hx, hz]
  rw [integral_congr_ae e0]
  have e1 : ∫ x in A, a x * hh.toLp h x =
      Lp.dualEquiv ℂ (volume.restrict A) 2 2 (by simp) a (hh.toLp h) :=
    (Lp.dualEquiv_apply _ _ _).symm
  rw [e1, ha, LinearIsometryEquiv.apply_symm_apply, tPair_apply]
  have e2 : R (A.indicator ⇑(hh.toLp h)) =ᵐ[volume.restrict A] R (A.indicator h) :=
    ae_restrict_of_ae_restrict_of_subset hAU
      (H.ae _ _ (indicator_ae_congr hAm hh.coeFn_toLp))
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp, e2] with x h1 h2
  rw [h1, h2]

theorem RT_memLp (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U) :
    ∃ C : ℝ, ∀ g : E n → ℂ, MemLp g 2 (volume.restrict A) →
      MemLp (RT H hA hAU g) 2 volume ∧
      eLpNorm (RT H hA hAU g) 2 volume ≤ ENNReal.ofReal C * eLpNorm g 2 (volume.restrict A) := by
  have hAm : MeasurableSet A := hA.isClosed.measurableSet
  obtain ⟨C, hC0, hC⟩ := tPair_norm_le H hA hAU
  refine ⟨C, fun g hg => ?_⟩
  rw [RT_of_memLp H hA hAU hg]
  set a := (Lp.dualEquiv ℂ (volume.restrict A) 2 2 (by simp)).symm
    (tPair H hA hAU (hg.toLp g)) with ha
  refine ⟨(memLp_indicator_iff_restrict hAm.nullMeasurableSet).2 (Lp.memLp a), ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hAm.nullMeasurableSet]
  have hn : ‖a‖ ≤ C * ‖hg.toLp g‖ := by
    rw [ha, LinearIsometryEquiv.norm_map]; exact hC _
  rw [Lp.norm_toLp, Lp.norm_def] at hn
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top a), ← ENNReal.ofReal_toReal hg.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal hn

theorem memLp_app_test {L : Op n} {U : Opens (E n)} (hL : L.Admissible U) {K : Set (E n)}
    (hK : IsCompact K) (hKU : K ⊆ U) {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : MemLp (L.app φ) 2 (volume.restrict K) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (m := ∞) (by simp)
  have c0 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have c1 : MemLp (fderiv ℝ φ) 2 volume :=
    h1.continuous.memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have c2 : MemLp (fderiv ℝ (fderiv ℝ φ)) 2 volume :=
    (h1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc.fderiv ℝ).fderiv ℝ)
  exact memLp_jet hL hK hKU (c0.restrict K) (c1.restrict K) (c2.restrict K)

/-- `Rᵀ` is a solution operator for the transposed operator inside `A`. -/
theorem B0Hyp.solOp_RT (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U) {Ω₂ : Opens (E n)}
    (hΩA : (Ω₂ : Set (E n)) ⊆ A) : SolOp (PU.Lt L) Ω₂ A (RT H hA hAU) := by
  have hAm : MeasurableSet A := hA.isClosed.measurableSet
  obtain ⟨C, hC⟩ := RT_memLp H hA hAU
  have hfA : ∀ f : E n → ℂ, AdmD A f → MemLp f 2 (volume.restrict A) := fun f hf => hf.1.restrict A
  refine ⟨fun f₁ f₂ h₁ h₂ c => ?_, fun f₁ f₂ h₁ h₂ h => ?_, fun K hK _ => ⟨C, fun f hf => ?_⟩,
    fun f hf => ⟨fun K _ _ => ((hC f (hfA f hf)).1).restrict K, fun φ hφ hc hs => ?_⟩⟩
  · have h₃ := (hfA f₁ h₁).add ((hfA f₂ h₂).const_smul c)
    rw [RT_of_memLp H hA hAU h₃, RT_of_memLp H hA hAU (hfA f₁ h₁),
      RT_of_memLp H hA hAU (hfA f₂ h₂)]
    have e : h₃.toLp (f₁ + c • f₂) = (hfA f₁ h₁).toLp f₁ + c • (hfA f₂ h₂).toLp f₂ := by
      rw [MemLp.toLp_add (hfA f₁ h₁) ((hfA f₂ h₂).const_smul c),
        MemLp.toLp_const_smul c (hfA f₂ h₂)]
    rw [e, tPair_add_smul, map_add, map_smul, ← indicator_add_smul]
    refine ae_restrict_of_ae (indicator_ae_congr hAm ?_)
    filter_upwards [Lp.coeFn_add (((Lp.dualEquiv ℂ (volume.restrict A) 2 2 (by simp)).symm
        (tPair H hA hAU ((hfA f₁ h₁).toLp f₁))))
        (c • ((Lp.dualEquiv ℂ (volume.restrict A) 2 2 (by simp)).symm
        (tPair H hA hAU ((hfA f₂ h₂).toLp f₂)))),
      Lp.coeFn_smul c (((Lp.dualEquiv ℂ (volume.restrict A) 2 2 (by simp)).symm
        (tPair H hA hAU ((hfA f₂ h₂).toLp f₂))))] with z hz1 hz2
    rw [hz1]; simp [hz2]
  · rw [RT_of_memLp H hA hAU (hfA f₁ h₁), RT_of_memLp H hA hAU (hfA f₂ h₂),
      MemLp.toLp_congr (hfA f₁ h₁) (hfA f₂ h₂) (ae_restrict_of_ae h)]
  · obtain ⟨h1, h2⟩ := hC f (hfA f hf)
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h2.trans ?_)
    gcongr
    exact Measure.restrict_le_self
  · -- the transposed equation
    have hφU : tsupport φ ⊆ U := hs.trans (hΩA.trans hAU)
    have hφA : tsupport φ ⊆ A := hs.trans hΩA
    obtain ⟨ha, hb, -⟩ := H.adm
    have e1 : ∀ x, (PU.Lt L).appT φ x = L.app φ x :=
      PU.Op.appT_Lt L U.isOpen ha hb hφ hφU
    simp_rw [e1]
    have hk : MemLp (L.app φ) 2 (volume.restrict A) := memLp_app_test H.adm hA hAU hφ hc
    have hk0 : ∀ x, x ∉ tsupport φ → L.app φ x = 0 := fun x hx => (PU.app_appT_zero L hx).1
    have hkA : A.indicator (L.app φ) = L.app φ := by
      funext x
      by_cases hx : x ∈ A
      · simp [hx]
      · rw [indicator_of_notMem hx, hk0 x (fun h => hx (hφA h))]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [RT_eq_zero_of_notMem H hA hAU f hx, zero_mul]),
      RT_pair H hA hAU (hfA f hf) hk, hkA]
    have hl := H.left φ (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ)) (GK.h2Loc_smooth U hφ hc) hc hφU
    have hl' : R (L.app φ) =ᵐ[volume.restrict A] φ :=
      ae_restrict_of_ae_restrict_of_subset hAU hl
    rw [integral_congr_ae (g := fun x => f x * φ x) (by
      filter_upwards [hl'] with x hx
      rw [hx])]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => f x * φ x)
      (fun x hx => by rw [hf.2 x hx, zero_mul])

end LocalCalderon.Thm21.GK0
