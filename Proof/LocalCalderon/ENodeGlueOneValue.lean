module
public import Proof.LocalCalderon.ENodeGlueMetric
public import Proof.LocalCalderon.ENodeGlueRep
import Mathlib
import Proof.LocalCalderon.CollarBG

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

private theorem enode_z_below_R (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ y ∈ C.Y, 3 * C.z m s y < C.R := by
  obtain ⟨m₁, -, hscale⟩ := BG.scale_m0
  obtain ⟨j, hj⟩ := exists_nat_gt (K 0)
  refine ⟨m₁ + j, fun m hm s hs C hC y hy => ?_⟩
  have hmj : j ≤ m := by omega
  have hKm : K 0 < (m : ℝ) := hj.trans_le (by exact_mod_cast hmj)
  have hyψ : |C.ψ y| ≤ 3 * C.t₀ := by rw [C.Y_def] at hy; exact hy.2.2
  have ht : C.t y ≤ 1 / 16 := by
    unfold Collar.t
    linarith [(abs_le.mp hyψ).2, C.t₀_small]
  have hw := RadiusAux.wS_pos s (C.t y) hs.1
  have hwW := BG.wS_le_W0 hs.1 hs.2 ht
  have h := hscale m (by omega) _ hw hwW
  rw [← BG.Collar_r_eq C hs.1 y] at h
  change 10 * (m : ℝ) * C.z m s y ≤ _ at h
  have hK : 0 < K 0 := by
    have hy' := hC.2.2.2.2.2.1 (C.Y_sub_Ω hy)
    exact Metric.pos_of_mem_ball hy'
  have hR := hC.2.2.2.2.2.2.2.2.2.2.1
  have hz : 0 ≤ C.z m s y := Real.rpow_nonneg (BG.Collar_r_pos C hs.1 y).le _
  apply lt_of_lt_of_le _ hR
  have h1 : 3 * C.z m s y * K 0 < 1 := by nlinarith [BG.W0_lt_one, mul_nonneg hz (sub_nonneg.mpr hKm.le)]
  rw [← one_div]
  exact (lt_div_iff₀ hK).2 h1

/-- Multiplying an integrable slice by a continuous function on a compact set
containing its support preserves integrability. -/
private theorem enode_integrable_mul_on_compact {A : Set (E n)} (hA : IsCompact A)
    {f g : E n → ℂ} (hf : Integrable f) (hs : ∀ w ∉ A, f w = 0) (hg : ContinuousOn g A) :
    Integrable (fun w => f w * g w) := by
  obtain ⟨M, hM⟩ := hA.bddAbove_image hg.norm
  have hAm := hA.isClosed.measurableSet
  have hgi : AEStronglyMeasurable (A.indicator g) (volume : Measure (E n)) :=
    (aestronglyMeasurable_indicator_iff hAm).2 (hg.aestronglyMeasurable hAm)
  have hgi' : ∀ᵐ w ∂(volume : Measure (E n)), ‖A.indicator g w‖ ≤ max M 0 := by
    apply ae_of_all
    intro w
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      exact (hM (mem_image_of_mem _ hw)).trans (le_max_left _ _)
    · simp [indicator_of_notMem hw]
  have hi := hf.mul_bdd hgi hgi'
  refine hi.congr (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ A
  · simp [indicator_of_mem hw]
  · simp [hs w hw]

theorem one_value_rep : OneValueRepStmt n := by
  classical
  intro hn K Kc θ₀ hθ
  obtain ⟨m₁, h₁⟩ := enode_z_below_R (n := n) K
  obtain ⟨m₂, h₂⟩ := enode_annulus_separation (n := n)
  refine ⟨m₁ + m₂, fun CG Cv m hm s hs S hS hG v hv N H' Cc R₁ R₂c hExt hE hI => ?_⟩
  let C := S.C
  let Gr (p : P n) := ∫ w, S.G (p.1, w) * R₁ (w, p.2)
  let Hr (p : P n) := if p ∈ C.midP m s then Gr p else H' p
  have hsep (y : E n) (hy : y ∈ C.Y) : 3 * C.r m s y ≤ C.z m s y / 2 :=
    h₂ m (by omega) s hs C y hy
  have hsmall (y : E n) (hy : y ∈ C.Y) : 3 * C.z m s y < C.R :=
    h₁ m (by omega) s hs C hS.bounded y hy
  have hcut (p : P n) (hp : p ∈ C.midP m s) : S.C.cut θ₀ m s p = 1 := by
    have hh : ENNReal.ofReal (3 * C.r m s p.2) ≤ C.ed p.1 p.2 :=
      ((ENNReal.ofReal_le_ofReal (hsep p.2 hp.1)).trans hp.2.1.le)
    exact ite_eq_right (not_lt_of_ge hh)
  have hsub : C.midP m s ∩ (Prod.snd ⁻¹' interior C.Y) ⊆ C.innerTube := by
    rintro p ⟨hp, hpy⟩
    exact ⟨hpy, hp.2.2.trans_le (ENNReal.ofReal_le_ofReal (hsmall p.2 hp.1).le)⟩
  have hfr : ∀ᵐ y ∂(volume : Measure (E n)), y ∉ frontier C.Y := by
    rw [ae_iff]
    simpa using hS.cstd.Yfront
  have hfr' : ∀ᵐ p ∂(volume : Measure (P n)), p.2 ∉ frontier C.Y := by
    change ∀ᵐ p ∂((volume : Measure (E n)).prod (volume : Measure (E n))), _
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (E n)))
      (ν := (volume : Measure (E n)))).tendsto_ae.eventually hfr
  have hTubeMeas : MeasurableSet C.innerTube :=
    (isOpen_interior.measurableSet.preimage measurable_snd).inter
      (C.enode_ed_isOpen_lt _).measurableSet
  have hAE := (ae_restrict_iff' hTubeMeas).1 hI.2
  have hAnn (y w : E n) (hw : w ∈ C.ann m s y) : Hr (w, y) = H' (w, y) := by
    apply ite_eq_right
    intro hh
    exact not_lt_of_ge (hw.2.le.trans (ENNReal.ofReal_le_ofReal (hsep y hh.1))) hh.2.1
  have hAnnMeas (y : E n) : MeasurableSet (C.ann m s y) := by
    have he := C.enode_ed_measurable.comp
      (show Measurable (fun w : E n => (w, y)) from measurable_id.prodMk measurable_const)
    exact (measurableSet_lt measurable_const he).inter (measurableSet_lt he measurable_const)
  refine ⟨Hr, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hAE, hfr'] with p hp hpf
    by_cases hm' : p ∈ C.midP m s
    · have hpy : p.2 ∈ interior C.Y := by
        by_contra hn
        exact hpf ⟨subset_closure hm'.1, hn⟩
      have he := hp (hsub ⟨hm', hpy⟩)
      change ((S.C.cut θ₀ m s p : ℂ) * H' p) = Gr p at he
      rw [hcut p hm', Complex.ofReal_one, one_mul] at he
      simpa [Hr, hm'] using he.symm
    · exact ite_eq_right hm'
  · intro y
    unfold Collar.M2
    congr 1
    apply lintegral_congr_ae
    exact ae_restrict_of_forall_mem (hAnnMeas y) fun w hw => by dsimp only; rw [hAnn y w hw]
  · intro y hy φ hφ
    have h := hE.2.2.2.2.2.2.2.2.1 y hy φ hφ
    have hEq : (∫⁻ w in C.ann m s y, ‖Hr (w, y)‖ₑ *
        ENNReal.ofReal ((C.r m s y ^ 2)⁻¹ * ‖φ w‖ +
          (C.r m s y)⁻¹ * ‖fderiv ℝ φ w‖)) =
        ∫⁻ w in C.ann m s y, ‖H' (w, y)‖ₑ *
          ENNReal.ofReal ((C.r m s y ^ 2)⁻¹ * ‖φ w‖ +
            (C.r m s y)⁻¹ * ‖fderiv ℝ φ w‖) := by
      apply lintegral_congr_ae
      exact ae_restrict_of_forall_mem (hAnnMeas y) fun w hw => by dsimp only; rw [hAnn y w hw]
    change _ ≤ ENNReal.ofReal Cc * (∫⁻ w in C.ann m s y, _)
    rw [hEq]
    exact h
  · intro y hy x hx₁ hx₂
    have hmid : (x, y) ∈ C.midP m s := ⟨hy, hx₁, hx₂⟩
    have hxy := C.enode_midP_sub_domain m s hmid
    have hxy' : x ∈ C.Ω := hxy.1
    have hy' : y ∈ C.Ω := C.Y_sub_Ω hy
    have hr' : 3 * C.r m s y < 2 * C.R := lt_of_le_of_lt (hsep y hy)
      (by linarith [hsmall y hy, C.R_pos])
    obtain ⟨Kc', hK, hKΩ, hnear⟩ := C.near_collar
    let A := Kc' ∩ (fun w => C.ed w y) ⁻¹' Iic (ENNReal.ofReal (3 * C.r m s y))
    have hcont : ContinuousOn (fun w => C.ed w y) Kc' := by
      intro w hw
      exact ((C.enode_ed_continuousAt (hKΩ hw |> C.Ωc_sub) hy').comp
        (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
    have hA : IsCompact A := hK.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic) inter_subset_left
    have hAΩ : A ⊆ C.Ω := fun _ hw => C.Ωc_sub (hKΩ hw.1)
    have hAx : A ⊆ (C.Ω : Set (E n)) \ {x} := by
      intro w hw
      refine ⟨hAΩ hw, ?_⟩
      rintro rfl
      exact (not_le_of_gt (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hsep y hy)) hx₁)) hw.2
    have hSupp (w : E n) (hw : R₁ (w, y) ≠ 0) : w ∈ A := by
      have he : C.ed w y ≤ ENNReal.ofReal (3 * C.r m s y) := (hE.1 (w, y) hw).2.2.2
      have hlt : C.ed w y < ENNReal.ofReal (2 * C.R) := he.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos] : 0 < 2 * C.R)).2 hr')
      refine ⟨?_, he⟩
      rw [C.enode_ed_symm] at hlt
      exact (hnear y hy w hlt).1
    have hR := hE.2.2.2.2.1 y
    have hGint := enode_integrable_mul_on_compact hA hR
      (fun w hw => not_not.mp (mt (hSupp w) hw)) ((hG.2 x hxy').continuousOn.mono hAx)
    have hvint := enode_integrable_mul_on_compact hA hR
      (fun w hw => not_not.mp (mt (hSupp w) hw)) (hv.1.continuousOn.mono hAΩ)
    change Hr (x, y) = _
    rw [show Hr (x, y) = Gr (x, y) from ite_eq_left hmid]
    unfold Gr mom1
    simpa only [mul_comm (S.G (x, _) ) (R₁ (_, y))] using
      (enode_one_value_algebra (fun w => R₁ (w, y)) (fun w => S.G (x, w)) v
        (S.G (x, y)) (v y) hGint hvint)

end LocalCalderon.Thm21.Geom
