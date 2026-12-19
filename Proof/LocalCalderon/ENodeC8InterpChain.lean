module

public import Proof.LocalCalderon.PropGermC2
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology MeasureTheory _root_.Metric
open scoped ENNReal ContDiff
open LocalCalderon.Thm21
variable {n : ℕ}


/-- Restrict a solution to a smaller open domain. -/
theorem l2sol_restrict {T : (E n → ℂ) → E n → ℂ} {Ω D : Set (E n)}
    (hsub : D ⊆ Ω) {w : E n → ℂ} (hw : L2Sol T Ω w)
    (hlocal : ∀ φ, ContDiff ℝ ∞ φ → ∀ x ∉ tsupport φ, T φ x = 0) :
    L2Sol T D w := by
  refine ⟨hw.1.mono_measure (Measure.restrict_mono hsub le_rfl), fun φ hφ hc hs => ?_⟩
  have hA : (∫ x in D, w x * T φ x) = ∫ x, w x * T φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      mul_eq_zero_of_right _ (hlocal φ hφ x fun h => hx (hs h))
  have hB : (∫ x in Ω, w x * T φ x) = ∫ x, w x * T φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      mul_eq_zero_of_right _ (hlocal φ hφ x fun h => hx (hsub (hs h)))
  rw [hA, ← hB]
  exact hw.2 φ hφ hc (hs.trans hsub)

theorem interp_output_mono {T : (E n → ℂ) → E n → ℂ} {Ω S A B : Set (E n)} {σ : ℝ}
    (hAB : A ⊆ B) (hB : B ⊆ Ω) (h : Interp T Ω S B σ) : Interp T Ω S A σ := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun w hw => (PG.toReal_eLpNorm_mono hAB
      (hw.1.mono_measure (Measure.restrict_mono hB le_rfl))).trans (hC w hw)⟩

theorem interp_identity (T : (E n → ℂ) → E n → ℂ) (Ω S : Set (E n)) :
    Interp T Ω S S 1 := ⟨1, fun w _ => by simp⟩

theorem interp_lower_exponent {T : (E n → ℂ) → E n → ℂ} {Ω S O : Set (E n)} {τ σ : ℝ}
    (hS : S ⊆ Ω) (hτ : 0 ≤ τ) (hτσ : τ ≤ σ) (hσ : σ ≤ 1) (h : Interp T Ω S O σ) :
    Interp T Ω S O τ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun w hw => ?_⟩
  let a := (eLpNorm w 2 (volume.restrict S)).toReal
  let b := (eLpNorm w 2 (volume.restrict Ω)).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hab : a ≤ b := PG.toReal_eLpNorm_mono hS hw.1
  have hb : 0 ≤ b := ha.trans hab
  have he : a ^ σ * b ^ (1 - σ) ≤ a ^ τ * b ^ (1 - τ) := calc
    _ = a ^ τ * a ^ (σ - τ) * b ^ (1 - σ) := by
      rw [← Real.rpow_add_of_nonneg ha hτ (sub_nonneg.mpr hτσ)]
      ring_nf
    _ ≤ a ^ τ * b ^ (σ - τ) * b ^ (1 - σ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab (sub_nonneg.mpr hτσ)) (Real.rpow_nonneg ha _))
        (Real.rpow_nonneg hb _)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add_of_nonneg hb (sub_nonneg.mpr hτσ) (sub_nonneg.mpr hσ)]
      ring_nf
  change (eLpNorm w 2 (volume.restrict O)).toReal ≤ max C 0 * a ^ τ * b ^ (1 - τ)
  calc
    _ ≤ C * a ^ σ * b ^ (1 - σ) := hC w hw
    _ ≤ max C 0 * a ^ σ * b ^ (1 - σ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha _)) (Real.rpow_nonneg hb _)
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left he (le_max_right _ _)

theorem interp_output_union {T : (E n → ℂ) → E n → ℂ} {Ω S A B : Set (E n)} {σ : ℝ}
    (hA : A ⊆ Ω) (hB : B ⊆ Ω) (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (ha : Interp T Ω S A σ) (hb : Interp T Ω S B σ) : Interp T Ω S (A ∪ B) σ := by
  obtain ⟨Ca, hCa⟩ := ha
  obtain ⟨Cb, hCb⟩ := hb
  refine ⟨Ca + Cb, fun w hw => ?_⟩
  let ν := volume.restrict Ω
  have hrest (C : Set (E n)) (hC : C ⊆ Ω) : ν.restrict C = volume.restrict C := by
    exact Measure.restrict_restrict_of_subset hC
  have hI : (A ∪ B).indicator w = A.indicator w + (B \ A).indicator w := by
    ext x
    by_cases hxa : x ∈ A <;> by_cases hxb : x ∈ B <;> simp [hxa,hxb]
  have hBA : B \ A ⊆ B := sdiff_subset
  have h := eLpNorm_add_le (μ := ν) (p := 2) (f := A.indicator w) (g := (B \ A).indicator w)
    (by norm_num)
  rw [← hI, eLpNorm_indicator_eq_eLpNorm_restrict (hAm.union hBm).nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hAm.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict (hBm.diff hAm).nullMeasurableSet,
    hrest _ (union_subset hA hB), hrest _ hA, hrest _ (hBA.trans hB)] at h
  have hwA := hw.1.mono_measure (Measure.restrict_mono hA le_rfl)
  have hwB := hw.1.mono_measure (Measure.restrict_mono hB le_rfl)
  have hwBA := hwB.mono_measure (Measure.restrict_mono hBA le_rfl)
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hwA.eLpNorm_ne_top, hwBA.eLpNorm_ne_top⟩) h
  rw [ENNReal.toReal_add hwA.eLpNorm_ne_top hwBA.eLpNorm_ne_top] at h'
  have h'' := (PG.toReal_eLpNorm_mono hBA hwB)
  calc
    _ ≤ (eLpNorm w 2 (volume.restrict A)).toReal + (eLpNorm w 2 (volume.restrict B)).toReal :=
      h'.trans (add_le_add_right h'' _)
    _ ≤ _ := by rw [add_mul, add_mul]; exact add_le_add (hCa w hw) (hCb w hw)


theorem interp_compose_domains {T : (E n → ℂ) → E n → ℂ} {Ω B S I O : Set (E n)}
    (hB : B ⊆ Ω) (hlocal : ∀ φ, ContDiff ℝ ∞ φ → ∀ x ∉ tsupport φ, T φ x = 0)
    {σ τ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hI : Interp T Ω S I σ) (hO : Interp T B I O τ) :
    Interp T Ω S O (σ * τ) := by
  obtain ⟨C, hC⟩ := hI
  obtain ⟨D, hD⟩ := hO
  let C' := max C 0
  let D' := max D 0
  have hC' : 0 ≤ C' := le_max_right .. 
  have hD' : 0 ≤ D' := le_max_right ..
  refine ⟨D' * C' ^ τ, fun w hw => ?_⟩
  let s := (eLpNorm w 2 (volume.restrict S)).toReal
  let b := (eLpNorm w 2 (volume.restrict Ω)).toReal
  let b' := (eLpNorm w 2 (volume.restrict B)).toReal
  let i := (eLpNorm w 2 (volume.restrict I)).toReal
  let o := (eLpNorm w 2 (volume.restrict O)).toReal
  have hs : 0 ≤ s := ENNReal.toReal_nonneg
  have hbb : b' ≤ b := PG.toReal_eLpNorm_mono hB hw.1
  have hb' : 0 ≤ b' := ENNReal.toReal_nonneg
  have hb := hb'.trans hbb
  have hi : 0 ≤ i := ENNReal.toReal_nonneg
  have hσe : 0 ≤ 1 - σ := sub_nonneg.mpr hσ.2
  have hτe : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  have hci : i ≤ C' * s ^ σ * b ^ (1 - σ) :=
    (hC w hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hs _)) (Real.rpow_nonneg hb _))
  have hdo : o ≤ D' * i ^ τ * b' ^ (1 - τ) :=
    (hD w (l2sol_restrict hB hw hlocal)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hi _)) (Real.rpow_nonneg hb' _))
  change o ≤ D' * C' ^ τ * s ^ (σ * τ) * b ^ (1 - σ * τ)
  calc
    o ≤ D' * i ^ τ * b' ^ (1 - τ) := hdo
    _ ≤ D' * (C' * s ^ σ * b ^ (1 - σ)) ^ τ * b ^ (1 - τ) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hi hci hτ.1) hD')
        (Real.rpow_le_rpow hb' hbb hτe) (Real.rpow_nonneg hb' _)
        (mul_nonneg hD' (Real.rpow_nonneg (by positivity) _))
    _ = _ := by
      rw [Real.mul_rpow (mul_nonneg hC' (Real.rpow_nonneg hs _)) (Real.rpow_nonneg hb _),
        Real.mul_rpow hC' (Real.rpow_nonneg hs _), ← Real.rpow_mul hs, ← Real.rpow_mul hb]
      rw [show 1 - σ * τ = (1 - σ) * τ + (1 - τ) by ring,
        Real.rpow_add_of_nonneg hb (mul_nonneg hσe hτ.1) hτe]
      ring


/-- Enlargement of the ambient solution domain leaves a local
interpolation estimate valid with the same exponent. -/
theorem interp_domain_mono {T : (E n → ℂ) → E n → ℂ} {Ω B S O : Set (E n)}
    (hB : B ⊆ Ω) (hlocal : ∀ φ, ContDiff ℝ ∞ φ → ∀ x ∉ tsupport φ, T φ x = 0)
    {σ : ℝ} (hσ : σ ≤ 1) (h : Interp T B S O σ) : Interp T Ω S O σ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun w hw => ?_⟩
  have hb := PG.toReal_eLpNorm_mono hB hw.1
  have hσe := sub_nonneg.mpr hσ
  have ha : 0 ≤ (eLpNorm w 2 (volume.restrict S)).toReal ^ σ :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  exact (hC w (l2sol_restrict hB hw hlocal)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_max_left ..) ha)
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hb hσe)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) (mul_nonneg (le_max_right ..) ha))

/-- Propagate local interpolation across a connected domain. Only the
exponent and the observation domains are fixed as the parameter varies. -/
theorem interp_compact_chain {α : Type*} {l : Filter α}
    (T : α → (E n → ℂ) → E n → ℂ) {Ω S K : Set (E n)}
    (hΩ : IsConnected Ω) (hS : IsOpen S) (hSne : S.Nonempty) (hSΩ : S ⊆ Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hlocal : ∀ k φ, ContDiff ℝ ∞ φ → ∀ x ∉ tsupport φ, T k φ x = 0)
    (hstep : ∀ x ∈ Ω, ∃ R > 0, ∀ y ∈ ball x R, ∀ N ∈ 𝓝 y,
      ∃ J ⊆ N, ∃ O : Set (E n), IsOpen O ∧ x ∈ O ∧ O ⊆ Ω ∧
        ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ k in l, Interp (T k) Ω J O τ) :
    ∃ σ ∈ Ioc (0 : ℝ) 1, ∀ᶠ k in l, Interp (T k) Ω S K σ := by
  let V := {x | ∃ W : Set (E n), IsOpen W ∧ x ∈ W ∧ W ⊆ Ω ∧
    ∃ σ ∈ Ioc (0 : ℝ) 1, ∀ᶠ k in l, Interp (T k) Ω S W σ}
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨W,hWo,hxW,hWΩ,σ,hσ,hinterp⟩
    exact Filter.mem_of_superset (hWo.mem_nhds hxW) fun y hy => ⟨W,hWo,hy,hWΩ,σ,hσ,hinterp⟩
  have hSV : S ⊆ V :=
    fun x hx => ⟨S,hS,hx,hSΩ,1,⟨zero_lt_one,le_rfl⟩, Filter.Eventually.of_forall fun k =>
      interp_identity (T k) Ω S⟩
  have hVcl : closure V ∩ Ω ⊆ V := by
    rintro x ⟨hxc,hxΩ⟩
    obtain ⟨R,hR,hs⟩ := hstep x hxΩ
    obtain ⟨y,hy,hyV⟩ := mem_closure_iff_nhds.mp hxc _ (ball_mem_nhds x hR)
    obtain ⟨W,hWo,hyW,hWΩ,σ,hσ,hinterp⟩ := hyV
    obtain ⟨J,hJW,O,hOo,hxO,hOΩ,τ,hτ,hj⟩ := hs y hy W (hWo.mem_nhds hyW)
    refine ⟨O,hOo,hxO,hOΩ,σ * τ,⟨mul_pos hσ.1 hτ.1, (mul_le_mul hσ.2 hτ.2 hτ.1.le zero_le_one).trans_eq (one_mul 1)⟩,?_⟩
    filter_upwards [hinterp,hj] with k hk hkj
    exact interp_compose_domains subset_rfl (hlocal k) ⟨hσ.1.le,hσ.2⟩ ⟨hτ.1.le,hτ.2⟩
      (interp_output_mono hJW hWΩ hk) hkj
  have hΩV : Ω ⊆ V :=
    hΩ.isPreconnected.subset_of_closure_inter_subset hVo
      (hSne.mono (subset_inter hSΩ hSV)) hVcl
  choose W hWo hWx hWΩ σ hσ hI using fun x : K => hΩV (hKΩ x.2)
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover W hWo fun x hx => mem_iUnion.2 ⟨⟨x,hx⟩,hWx _⟩
  classical
  have hfin (t : Finset K) :
      ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ k in l, Interp (T k) Ω S (⋃ i ∈ t, W i) τ := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨1,⟨zero_lt_one,le_rfl⟩,Filter.Eventually.of_forall fun k =>
        ⟨0,fun w hw => by simp⟩⟩
    | insert i t hi ih =>
      obtain ⟨τ,hτ,hinterp⟩ := ih
      refine ⟨min (σ i) τ, ⟨lt_min (hσ i).1 hτ.1, (min_le_right ..).trans hτ.2⟩, ?_⟩
      rw [Finset.set_biUnion_insert]
      filter_upwards [hI i,hinterp] with k hk hkt
      have hz : 0 ≤ min (σ i) τ := le_min (hσ i).1.le hτ.1.le
      exact interp_output_union (hWΩ i) (iUnion₂_subset fun j _ => hWΩ j)
        (hWo i).measurableSet (isOpen_biUnion fun j _ => hWo j).measurableSet
        (interp_lower_exponent hSΩ hz (min_le_left ..) (hσ i).2 hk)
        (interp_lower_exponent hSΩ hz (min_le_right ..) hτ.2 hkt)
  obtain ⟨τ,hτ,hinterp⟩ := hfin t
  exact ⟨τ,hτ,hinterp.mono (fun _ => interp_output_mono ht (iUnion₂_subset fun j _ => hWΩ j))⟩

end LocalCalderon.Thm21.Geom.C8
