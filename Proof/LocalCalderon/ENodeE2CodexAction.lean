module

public import Proof.LocalCalderon.ENodeE2CodexGeom
public import Proof.LocalCalderon.ENodeE3MassE
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.E2Codex

open Set MeasureTheory Filter TopologicalSpace
open LocalCalderon.Thm21.E12 LocalCalderon.Thm21.Geom
open scoped ENNReal ContDiff Topology

variable {n : ℕ}

/-- The distributional second error acting on one smooth input. -/
def errorAction (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (R₂ : P n → ℂ)
    (φ : E n → ℂ) (x : E n) : ℂ :=
  (∫ y, R₂ (x, y) * φ y) - ∫ y in interior S.C.Y, S.G (x, y) * e3β S θ₀ m s φ (x, y)

theorem errorAction_l2 (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    {Kbd : ℕ → ℝ} {Kc : ℝ} (hstd : S.Std Kbd Kc)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφY : tsupport φ ⊆ interior S.C.Y) :
    MemLp (errorAction S θ₀ m s R₂ φ) 2 volume ∧
      HasCompactSupport (errorAction S θ₀ m s R₂ φ) ∧
      tsupport (errorAction S θ₀ m s R₂ φ) ⊆ S.C.Ω := by
  obtain ⟨K, hK, hKΩ, hfar⟩ := e12_far S.C
  let Q := tsupport φ
  let Z := filledBand S.C m s Q
  have hZc : IsCompact Z := filledBand_compact S.C hsmall hφc (hφY.trans interior_subset)
  have hZT : Z ⊆ S.C.innerTube := filledBand_subset S.C hsmall hφY
  have hQΩ : Q ⊆ S.C.Ω := hφY.trans (interior_subset.trans S.C.Y_sub_Ω)
  have hR0 : ∀ p : P n, p.2 ∈ Q → R₂ p ≠ 0 → p ∈ Z := fun p hp hne =>
    ⟨hp, (hE.2.1 p hne).2.2.2⟩
  have hR : MemLp R₂ 2 (volume.restrict (univ ×ˢ Q)) :=
    e3_memLp_of_support hZc.measurableSet (hE.2.2.2.1 Z hZT hZc)
      (fun p hp hne => hR0 p hp.2 hne) (MeasurableSet.univ.prod hφc.measurableSet)
  rw [Cross.volume_restrict_rect, Measure.restrict_univ] at hR
  have hφL : MemLp φ 2 (volume.restrict Q) :=
    e3_memLp_contOn hφ.continuous.continuousOn hφc (subset_univ Q)
  have hcomm : MemLp (fun x => ∫ y, R₂ (x, y) * φ y) 2 volume := by
    apply (e3_slice_pair hR hφL).ae_eq
    exact Eventually.of_forall fun x => setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
  obtain ⟨c2, c1, c0, hB⟩ := hstd.bform
  have hfar' : ∀ y ∈ S.C.Y, ∀ x, S.C.ed y x < ENNReal.ofReal (2 * S.C.R) → x ∈ K := by
    intro y hy x hx
    rw [S.C.enode_ed_symm] at hx
    exact hfar y hy x hx
  obtain ⟨hz, ⟨M, hM, hb⟩, hm⟩ :=
    e3_beta_smooth S hB θ₀ m s hcut hsmall hK hKΩ hfar' hφ hφc hφY
  have hsupp : ∀ p : P n, e3β S θ₀ m s φ p ≠ 0 → p.1 ∈ K ∧ p.2 ∈ Q := by
    intro p hp
    have hpZ : p ∈ e3Z S.C m s K Q := by
      by_contra hnot
      exact hp (hz p hnot)
    exact hpZ.1
  have hG := e3_green_beta_l2 hn S hB hK hKΩ hφc hQΩ hφY hsupp hM hb hm
  have hA : tsupport (errorAction S θ₀ m s R₂ φ) ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    by_contra hxK
    have hcomm0 : ∫ y, R₂ (x, y) * φ y = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hφ0 : φ y = 0
      · simp [hφ0]
      have hRz : R₂ (x, y) = 0 := by
        by_contra hne
        have hZ := hR0 (x, y) (subset_tsupport _ hφ0) hne
        have hT := hZT hZ
        exact hxK (hfar y (interior_subset hT.1) x
          (hT.2.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith [S.C.R_pos])).2
            (by linarith [S.C.R_pos]))))
      simp [hRz]
    have hG0 : ∫ y in interior S.C.Y, S.G (x, y) * e3β S θ₀ m s φ (x, y) = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      have hzero : e3β S θ₀ m s φ (x, y) = 0 := by
        by_contra hne
        exact hxK (hsupp (x, y) hne).1
      simp [hzero]
    exact hx (by simp [errorAction, hcomm0, hG0])
  exact ⟨hcomm.sub hG, hK.of_isClosed_subset (isClosed_tsupport _) hA, hA.trans hKΩ⟩

theorem errorAction_pair (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    {Kbd : ℕ → ℝ} {Kc : ℝ} (hstd : S.Std Kbd Kc)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφY : tsupport φ ⊆ interior S.C.Y)
    {ψ : E n → ℂ} (hψ : Cross.TestFn (S.C.Ω : Set (E n)) ψ) :
    (∫ x, errorAction S θ₀ m s R₂ φ x * S.L₁.appT ψ x) =
      S.R2pair θ₀ m s R₂ (fun p => S.L₁.appT ψ p.1 * φ p.2) := by
  obtain ⟨K, hK, hKΩ, hfar⟩ := e12_far S.C
  obtain ⟨c2, c1, c0, hB⟩ := hstd.bform
  let Q := tsupport φ
  let Z := e3Z S.C m s K Q
  have hQΩ : Q ⊆ S.C.Ω := hφY.trans (interior_subset.trans S.C.Y_sub_Ω)
  have hZc : IsCompact Z := e3_Z_compact S.C m s hK hKΩ hφc (hφY.trans interior_subset)
  have hZT : Z ⊆ S.C.innerTube := e3_Z_tube S.C m s hφY hsmall
  let a := S.L₁.appT ψ
  have gT := Cross.goodOp_appT S.adm₁ S.C.Ω.isOpen
  have haM := gT.meas ψ hψ
  have haL := e3_memLp_cpt gT hψ hK
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hI : Integrable (fun p => R₂ p * (a p.1 * φ p.2)) :=
    e3_integrable_prod hφc (W := Z) inter_subset_left (hE.2.2.2.1 Z hZT hZc)
      hφ.continuous.aestronglyMeasurable (Cg := C) (ae_of_all _ hC)
      (fun p hR hφ' => by
        obtain ⟨hy, -, -, hd⟩ := hE.2.1 p hR
        exact ⟨⟨hfar p.2 (interior_subset hy) p.1
          (e3_lt_two_R S.C m s hsmall (interior_subset hy) hd), subset_tsupport _ hφ'⟩, hd⟩)
      haL
  have hfar' : ∀ y ∈ S.C.Y, ∀ x, S.C.ed y x < ENNReal.ofReal (2 * S.C.R) → x ∈ K := by
    intro y hy x hx
    rw [S.C.enode_ed_symm] at hx
    exact hfar y hy x hx
  obtain ⟨hz, ⟨M, hM, hb⟩, hm⟩ :=
    e3_beta_smooth S hB θ₀ m s hcut hsmall hK hKΩ hfar' hφ hφc hφY
  let β := e3β S θ₀ m s φ
  have hsupp : ∀ p : P n, β p ≠ 0 → p.1 ∈ K ∧ p.2 ∈ Q := by
    intro p hp
    have hpZ : p ∈ Z := by
      by_contra hnot
      exact hp (hz p hnot)
    exact hpZ.1
  have hJ := e3_int_Gab hn S hB hK hKΩ hφc hQΩ hsupp hM hb hm haM haL
  have hIeq : ∀ x, (∫ y, R₂ (x, y) * (a x * φ y)) = (∫ y, R₂ (x, y) * φ y) * a x := by
    intro x
    rw [← integral_mul_const]
    congr 1
    funext y
    ring
  have hJy : ∀ x y, y ∉ interior S.C.Y → β (x, y) = 0 := fun x y hy => by
    by_contra hn
    exact hy (hφY (hsupp _ hn).2)
  have hJeq : ∀ x, (∫ y, S.G (x, y) * (a x * β (x, y))) =
      (∫ y in interior S.C.Y, S.G (x, y) * β (x, y)) * a x := by
    intro x
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hJy x y hy]),
      ← integral_mul_const]
    congr 1
    funext y
    ring
  have hI' := hI.integral_prod_left.congr (ae_of_all _ hIeq)
  have hJ' := hJ.integral_prod_left.congr (ae_of_all _ hJeq)
  unfold errorAction Setting.R2pair
  have hβeq : inY S.B (fun q => (1 - (S.C.cut θ₀ m s q : ℂ)) * (S.L₁.appT ψ q.1 * φ q.2)) =
      fun p => a p.1 * β p := funext (e3_inY_beta S hB θ₀ m s hcut hφ hφY a)
  rw [hβeq]
  change (∫ x, ((∫ y, R₂ (x, y) * φ y) -
      ∫ y in interior S.C.Y, S.G (x, y) * β (x, y)) * a x) =
    (∫ p, R₂ p * (a p.1 * φ p.2)) - ∫ p in {p : P n | p.2 ∈ interior S.C.Y}, S.G p * (a p.1 * β p)
  simp only [sub_mul]
  rw [integral_sub hI' hJ']
  have hJset : (∫ p in {p : P n | p.2 ∈ interior S.C.Y}, S.G p * (a p.1 * β p)) =
      ∫ p, S.G p * (a p.1 * β p) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by simp [hJy p.1 p.2 hp])
  rw [hJset]
  congr 1
  · exact ((integral_prod _ hI).trans (congrArg _ (funext hIeq))).symm
  · exact ((integral_prod _ hJ).trans (congrArg _ (funext hJeq))).symm

#print axioms errorAction_l2
#print axioms errorAction_pair

end LocalCalderon.Thm21.E2Codex
