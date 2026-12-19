module

public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ENodeSetupIIINormalize
import Proof.LocalCalderon.CollarD5SweepOrder
import Proof.LocalCalderon.ENodeGlueTubeGeometry
import Proof.LocalCalderon.ENodeC8Ell
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.InhomUniform
import Proof.LocalCalderon.ENodeSetupIIISetting
import Proof.LocalCalderon.CollarF2Preparation
import Proof.LocalCalderon.CollarD5Seed
import Proof.LocalCalderon.ENodeE1Cut
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology ContDiff ENNReal

variable {n : ℕ}

/-- All transition sets are contained in one compact part of the preparation
domain, including their outer distance boundary. -/
theorem Setting.transition_compact_in_cone (S : Setting n) (m : ℕ) {A : ℝ}
    (hA : 2 * S.C.Cdepth / (S.C.c₀ * S.C.dstar m) < A) :
    ∃ Q : Set (P n), IsCompact Q ∧
      Q ⊆ cross (S.C.Ω : Set (E n)) S.C.W ∪ S.cone A ∧
      ∀ s ∈ Ioc (0 : ℝ) 1,
        {p : P n | p ∈ S.C.Tube m s ∧ p.2 ∈ tsupport (fderiv ℝ S.C.χ) ∧
          p.2 ∉ S.C.W} ⊆ Q := by
  let C := S.C
  obtain ⟨K, hK, hKΩ, hfar⟩ := E12.e12_far C
  let Yd := tsupport (fderiv ℝ C.χ)
  have hYd : Yd ⊆ tsupport C.χ := by
    intro y hy
    by_contra hz
    have h := notMem_tsupport_iff_eventuallyEq.mp hz
    have he : (fderiv ℝ C.χ) =ᶠ[𝓝 y] 0 := by
      filter_upwards [h.eventuallyEq_nhds] with z hz
      rw [hz.fderiv_eq]
      simp
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  have hYdY : Yd ⊆ C.Y := hYd.trans (C.χ_supp.trans interior_subset)
  have hYd' : IsCompact Yd := C.Y_compact.of_isClosed_subset (isClosed_tsupport _) hYdY
  let K' := K ×ˢ (Yd \ C.W)
  have hK' : IsCompact K' := hK.prod (hYd'.diff C.W_open)
  let Q := {p ∈ K' | ENNReal.ofReal (C.dstar m) ≤ C.ed p.1 p.2 ∧
    C.ed p.1 p.2 ≤ ENNReal.ofReal (2 * C.R)}
  have hcont : ContinuousOn (fun p : P n => C.ed p.1 p.2) K' := fun p hp =>
    (C.enode_ed_continuousAt (hKΩ hp.1) (C.Y_sub_Ω (hYdY hp.2.1))).continuousWithinAt
  have hQc : IsCompact Q :=
    hK'.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed hK'.isClosed (isClosed_Icc (α := ℝ≥0∞)))
      (fun _ hp => hp.1)
  have hd : 0 < C.dstar m := by unfold Collar.dstar; have := C.t₀_pos; positivity
  refine ⟨Q, hQc, ?_, ?_⟩
  · rintro p ⟨hp, hl, hR⟩
    have hgap : ENNReal.ofReal (C.dstar m / 2) < C.ed p.1 p.2 :=
      ((ENNReal.ofReal_lt_ofReal_iff hd).mpr (half_lt_self hd)).trans_le hl
    exact separated_seed S m hA (hYdY hp.2.1) hgap hR
  · intro s hs p hp
    have hy : p.2 ∈ C.Y := interior_subset hp.1.1
    have ht := Trace.cutoff_support_depth C hy hp.2.1 hp.2.2
    have hpow : (C.t₀ / 2) ^ m ≤ C.r m s p.2 := by
      rw [BG.Collar_r_eq C hs.1]
      exact pow_le_pow_left₀ (half_pos C.t₀_pos).le (ht.le.trans (RadiusAux.le_wS s _ hs.1)) _
    have hlo : C.dstar m ≤ 2 * C.r m s p.2 / 3 := by
      change (C.t₀ / 2) ^ m / 4 ≤ _
      have hp0 : 0 ≤ (C.t₀ / 2) ^ m := pow_nonneg (half_pos C.t₀_pos).le _
      linarith
    have hlow := hp.1.2.2.1
    rw [min_eq_left hlo] at hlow
    exact ⟨⟨hfar _ hy _ hp.1.2.2.2, hp.2.1, hp.2.2⟩, hlow.le, hp.1.2.2.2.le⟩

/-- At the initial sweep parameter the lower face is the fixed separation cutoff. -/
theorem Collar.initial_tube_lower (C : Collar n) (m : ℕ) {y : E n} (hy : y ∈ C.Y) :
    min (C.dstar m) (2 * C.r m 1 y / 3) = C.dstar m := by
  have ht : -1 / 16 ≤ C.t y := by
    have hψ := (C.Y_def ▸ hy).2.2
    rw [abs_le] at hψ
    unfold Collar.t
    linarith [C.t₀_small]
  have hsoft := half_lt_initial_softplus ht
  have hpow : (C.t₀ / 2) ^ m ≤ C.r m 1 y := by
    rw [BG.Collar_r_eq C one_pos]
    exact pow_le_pow_left₀ (half_pos C.t₀_pos).le (by linarith [C.t₀_small]) _
  apply min_eq_left
  change (C.t₀ / 2) ^ m / 4 ≤ _
  linarith [pow_nonneg (half_pos C.t₀_pos).le m]

/-- A union-tube extension agrees with the cone continuation on the initial
tube. Their first weak derivatives there consequently agree a.e. -/
theorem Setting.traceRest_of_unionExt_and_cone (S : Setting n) (hn : 2 ≤ n) {m : ℕ}
    (hY : IsConnected (interior S.C.Y)) {A : ℝ}
    (hA : 2 * S.C.Cdepth / (S.C.c₀ * S.C.dstar m) < A) (hCone : S.ExtendsTo (S.cone A))
    (hVan : S.Van)
    {N : Set (P n)} {H : P n → ℂ} (hU : S.UnionExt m N H)
    {κ₁ κ₂ : E n → ℂ}
    (hκ₁ : ContDiffOn ℝ ∞ κ₁ S.C.Ω) (hκ₂ : ContDiffOn ℝ ∞ κ₂ S.C.Ω)
    (hκ₁0 : ∀ x ∈ S.C.Ω, κ₁ x ≠ 0) (hκ₂0 : ∀ x ∈ S.C.Ω, κ₂ x ≠ 0)
    {σ CF : ℝ} {J : E n → ℂ}
    (hF : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ᵐ p ∂(volume.restrict (S.C.Tube m s)),
      ‖S.src p * (κ₂ p.2)⁻¹‖ ≤ CF * S.C.d p.1 p.2 ^ (-σ) * ‖J p.2‖) :
    ∃ DH D2H Cprep, ∀ s ∈ Ioc (0 : ℝ) 1,
      S.C.TraceRest m s σ CF Cprep (PU.Nrm κ₁ S.L₁) (PU.Nrm κ₂ (PU.Lt S.L₂))
        H (fun p => S.src p * (κ₂ p.2)⁻¹) DH D2H J := by
  let C := S.C
  let X := cross (C.Ω : Set (E n)) C.W
  let T := C.Tube m 1
  let O := (X ∪ N) ∩ C8.Src.UU C.Ω
  have hXo : IsOpen X := ((C.W_open.prod C.Ω.isOpen).union (C.Ω.isOpen.prod C.W_open)).inter
    isClosed_diagonal.isOpen_compl
  have hX : X ⊆ C8.Src.UU C.Ω := by
    rintro p ⟨h | h, hp⟩
    · exact ⟨⟨C.W_sub h.1, h.2⟩, hp⟩
    · exact ⟨⟨h.1, C.W_sub h.2⟩, hp⟩
  have hOo : IsOpen O := (hXo.union hU.1).inter (C8.Src.UU_open C.Ω)
  have hT (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : C.Tube m s ⊆ O := by
    intro p hp
    have hpN := hU.2.1 (mem_iUnion₂.mpr ⟨s, hs, hp⟩)
    exact ⟨Or.inr hpN, ⟨⟨hp.2.1, C.Y_sub_Ω (interior_subset hp.1)⟩, hU.2.2.1 hpN⟩⟩
  have hOne : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos, le_rfl⟩
  have hTo : IsOpen T := C.enode_tube_open m 1
  have hTO : T ⊆ O := hT 1 hOne
  have hOweak := weakMixed_mono_atScale hU.2.2.2.1
    (inter_subset_left : O ⊆ X ∪ N)
  obtain ⟨DH, D2H, hloc, hDH, hD2H⟩ := ENodeE1Reg.mixed_h2 S hOo inter_subset_right hOweak
  obtain ⟨_, _, heq⟩ := ENodeE1Product.mixed_has_source S inter_subset_right hOweak
  have heqn := normalize_mixed_factors S.adm₂ (fun p hp => (show p ∈ O from hp).2.1)
    hκ₁ hκ₂ hκ₁0 hκ₂0 heq
  obtain ⟨N₀, hN₀, hcN₀, hN₀d, hN₀U, F, hFw, hFa⟩ := hCone
  let O₀ := X ∪ N₀
  have hO₀ : O₀ ⊆ C8.Src.UU C.Ω := union_subset hX (fun p hp => ⟨hN₀U hp, hN₀d hp⟩)
  have hTO₀ : T ⊆ O₀ := by
    intro p hp
    have hd : 0 < C.dstar m := by unfold Collar.dstar; have := C.t₀_pos; positivity
    have hlow := hp.2.2.1
    rw [C.initial_tube_lower m (interior_subset hp.1)] at hlow
    have hgap : ENNReal.ofReal (C.dstar m / 2) < C.ed p.1 p.2 :=
      ((ENNReal.ofReal_lt_ofReal_iff hd).mpr (half_lt_self hd)).trans hlow
    exact (separated_seed S m hA (interior_subset hp.1) hgap hp.2.2.2.le).elim Or.inl (fun h => Or.inr (hcN₀ h))
  obtain ⟨DF, _, hFloc, hDF, _⟩ := ENodeE1Reg.mixed_h2 S (hXo.union hN₀) hO₀ hFw
  obtain ⟨hFL2, _, hFeq⟩ := ENodeE1Product.mixed_has_source S hO₀ hFw
  have hsa : H =ᵐ[volume.restrict X] F := hU.2.2.2.2.trans hFa.symm
  have hTF : H =ᵐ[volume.restrict T] F := by
    have wH : C8.Src.WeakSrc S.L₁ S.L₂ S.src O H := ⟨hOweak.1, heq⟩
    have wF : C8.Src.WeakSrc S.L₁ S.L₂ S.src O₀ F := ⟨hFL2, hFeq⟩
    have hdiff := C8.Src.weakSrc_sub S.adm₁ S.adm₂ (hTO.trans inter_subset_right)
      (C8.Src.weakSrc_mono wH hTO) (C8.Src.weakSrc_mono wF hTO₀)
    have hzero : H - F =ᵐ[volume.restrict T] 0 := by
      apply PG.ae_zero_of_local
      intro p hp
      let U := connectedComponentIn T p
      have hUo : IsOpen U := hTo.connectedComponentIn
      have hUT : U ⊆ T := connectedComponentIn_subset _ _
      have hVz : H - F =ᵐ[volume.restrict (U ∩ X)] 0 :=
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right hsa).mono
          fun _ h => sub_eq_zero.mpr h
      refine ⟨U, hUo, mem_connectedComponentIn hp, hUT, ?_⟩
      exact productUCP S.adm₁ S.adm₂ hUo (isConnected_connectedComponentIn_iff.mpr hp)
        (hUT.trans (hTO.trans (inter_subset_right.trans (C8.Src.UU_sub C.Ω))))
        (PG.weakJoint_mono hdiff hUT) (hUo.inter hXo)
        (C.enode_tube_component_contact hn m one_pos hY hp) inter_subset_left hVz
    exact hzero.mono fun _ h => sub_eq_zero.mp h
  have hTDeriv : DH =ᵐ[volume.restrict T] DF :=
    (hDH.mono (show (⟨T, hTo⟩ : Opens (P n)) ≤ ⟨O, hOo⟩ from hTO)).ae_eq
      ((hDF.mono (show (⟨T, hTo⟩ : Opens (P n)) ≤ ⟨O₀, hXo.union hN₀⟩ from hTO₀)).congr_ae hTF.symm)
  obtain ⟨Q, hQ, hQsub, hQtrans⟩ := S.transition_compact_in_cone m hA
  obtain ⟨hFQ, hDFQ, _⟩ := hFloc Q (hQsub.trans (union_subset_union subset_rfl hcN₀)) hQ
  obtain ⟨Cprep, hmass⟩ := transition_mass_bound hFQ hDFQ
  refine ⟨DH, D2H, Cprep, fun s hs => ⟨⟨⟨O, hOo⟩, hT s hs, hloc, hDH, hD2H⟩,
    ?_, hF s hs, S.traceRest_exterior_zero hVan hU hs, ?_⟩⟩
  · intro φ hφ
    exact heqn φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans (hT s hs)⟩
  · let D := {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ tsupport (fderiv ℝ C.χ) ∧ p.2 ∉ C.W}
    have hDT : D ⊆ T := by
      intro p hp
      have hy : p.2 ∈ C.Y := interior_subset hp.1.1
      have ht := Trace.cutoff_support_depth C hy hp.2.1 hp.2.2
      have hpow : (C.t₀ / 2) ^ m ≤ C.r m s p.2 := by
        rw [BG.Collar_r_eq C hs.1]
        exact pow_le_pow_left₀ (half_pos C.t₀_pos).le (ht.le.trans (RadiusAux.le_wS s _ hs.1)) _
      have hl : C.dstar m ≤ 2 * C.r m s p.2 / 3 := by
        change (C.t₀ / 2) ^ m / 4 ≤ _
        linarith [pow_nonneg (half_pos C.t₀_pos).le m]
      have hlo := hp.1.2.2.1
      rw [min_eq_left hl] at hlo
      refine ⟨hp.1.1, hp.1.2.1, ?_, hp.1.2.2.2⟩
      rwa [C.initial_tube_lower m hy]
    change (∫⁻ p in D, ‖H p‖ₑ ^ 2 + ‖DH p‖ₑ ^ 2) ≤ _
    calc
      _ = ∫⁻ p in D, ‖F p‖ₑ ^ 2 + ‖DF p‖ₑ ^ 2 := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hDT hTF,
          ae_restrict_of_ae_restrict_of_subset hDT hTDeriv] with p hp hd
        rw [hp, hd]
      _ ≤ _ := hmass D (hQtrans s hs)

/-- Near the compact set of centers, distances below the tube ceiling have
a uniform Euclidean upper bound. Short Euclidean segments stay in the chart. -/
theorem Collar.tube_distance_le_euclid (C : Collar n) :
    ∃ B > (0 : ℝ), ∀ y ∈ C.Y, ∀ x,
      C.ed x y ≤ ENNReal.ofReal (2 * C.R) → C.d x y ≤ B * ‖x-y‖ := by
  obtain ⟨Q, hQ, hQΩ, δ, hδ, hballs⟩ :=
    Inhom.compact_ball_neighborhood C.Y_compact C.Y_sub_Ω
  have hg : SmoothElliptic C.Ω C.g := by
    refine ⟨fun i k => ?_, fun x hx => ?_⟩
    · change ContDiffOn ℝ ∞ (fun x => Real.exp (-2 * (C.ε * x C.vert)) *
        C.gm 0 x i k) C.Ω
      exact (show ContDiff ℝ ∞ (fun x : E n => Real.exp (-2 * (C.ε * x C.vert))) by fun_prop).contDiffOn.mul
        (C.gm_smooth 0 i k)
    · exact (C.gm_posDef 0 x hx).smul (Real.exp_pos _)
  obtain ⟨B, hB, hBd⟩ := C8.ell_upper hg hQ hQΩ
  let D := max 1 (max (Real.sqrt B) (2 * C.R / δ))
  have hR : 0 < C.R := C.R_pos
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨D, hD, fun y hy x hx => ?_⟩
  by_cases hxy : ‖x-y‖ < δ
  · have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y-x) ∈ Q := by
      intro t ht
      have hx' : x ∈ Metric.closedBall y δ := Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hxy.le)
      have hy' : y ∈ Metric.closedBall y δ := Metric.mem_closedBall_self hδ.le
      have h := (convex_closedBall y δ) hx' hy' (sub_nonneg.mpr ht.2) ht.1 (by ring)
      apply hballs y hy
      convert h using 1
      rw [smul_sub, sub_smul, one_smul]
      abel
    have h := D4Local.cedist_segment_le C.g hB (fun i k => (hg.1 i k).continuousOn.mono hQΩ) hBd hseg
    have hadd := (BG.cedist_mono C.g hQΩ x y).trans h
    rw [norm_sub_rev] at hadd
    have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hadd
    rw [ENNReal.toReal_ofReal (by positivity)] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · have hδxy : δ ≤ ‖x-y‖ := le_of_not_gt hxy
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    rw [ENNReal.toReal_ofReal (by linarith [C.R_pos])] at hreal
    refine hreal.trans ?_
    calc
      2 * C.R = (2 * C.R / δ) * δ := by field_simp
      _ ≤ (2 * C.R / δ) * ‖x-y‖ := mul_le_mul_of_nonneg_left hδxy (by positivity)
      _ ≤ D * ‖x-y‖ := mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)

/-- After division by the metric density, the case (iii) source is bounded by
the Green estimate with intrinsic distance and the actual forcing multiplier. -/
theorem Collar.caseIII_trace_source_bound (C : Collar n) (hn : 2 ≤ n)
    {G : P n → ℂ} {CG : ℝ} (hG : C.GreenBd CG G) (hCG : 0 ≤ CG) :
    ∃ CF ≥ (0 : ℝ), ∀ (f : E n → ℂ) (m : ℕ) (s : ℝ), 0 < s →
      ∀ p ∈ C.Tube m s, ‖G p * f p.2‖ ≤
        CF * C.d p.1 p.2 ^ (-(n - 2 * alphaN n)) * ‖f p.2‖ := by
  obtain ⟨B, hB, hBd⟩ := C.tube_distance_le_euclid
  let σ : ℝ := n - 2 * alphaN n
  have hσ : 0 ≤ σ := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [σ, alphaN]
    split <;> linarith
  refine ⟨CG * B ^ σ, mul_nonneg hCG (Real.rpow_nonneg hB.le _), fun f m s hs p hp => ?_⟩
  have hy := C.Y_sub_Ω (interior_subset hp.1)
  have hdstar : 0 < C.dstar m := by unfold Collar.dstar; have := C.t₀_pos; positivity
  have hr : 0 < C.r m s p.2 := BG.Collar_r_pos C hs _
  have hl : 0 < min (C.dstar m) (2 * C.r m s p.2 / 3) := lt_min hdstar (by positivity)
  have he : 0 < C.ed p.1 p.2 := (ENNReal.ofReal_pos.mpr hl).trans hp.2.2.1
  have hfin := hp.2.2.2.trans ENNReal.ofReal_lt_top
  have hd : 0 < C.d p.1 p.2 := ENNReal.toReal_pos he.ne' hfin.ne
  have hne : p.1 ≠ p.2 := by
    intro h
    rw [h, C.enode_ed_self hy] at he
    exact lt_irrefl _ he
  have hnrm : 0 < ‖p.1-p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hu := hBd p.2 (interior_subset hp.1) p.1 hp.2.2.2.le
  have hgreen := (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
    (hG.1 p.1 hp.2.1 p.2 hy hne).2
  have hpow : ‖p.1 - p.2‖ ^ (-σ) ≤ B ^ σ * C.d p.1 p.2 ^ (-σ) := by
    have hdiv : C.d p.1 p.2 / B ≤ ‖p.1-p.2‖ := (div_le_iff₀ hB).mpr (by simpa [mul_comm] using hu)
    have hm := Real.rpow_le_rpow_of_nonpos (div_pos hd hB) hdiv (neg_nonpos.mpr hσ)
    rwa [Real.div_rpow hd.le hB.le, div_eq_mul_inv, Real.rpow_neg hB.le, inv_inv, mul_comm] at hm
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖G p‖ ≤ CG * ‖p.1-p.2‖ ^ (-σ) := by
      simpa only [σ, neg_sub] using hgreen
    _ ≤ CG * (B ^ σ * C.d p.1 p.2 ^ (-σ)) := mul_le_mul_of_nonneg_left hpow hCG
    _ = _ := by ring

end LocalCalderon.Thm21.Geom
