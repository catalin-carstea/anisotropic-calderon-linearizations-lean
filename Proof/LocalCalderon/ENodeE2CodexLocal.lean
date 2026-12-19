module

public import Proof.LocalCalderon.ENodeE2CodexWeights
public import Proof.LocalCalderon.ENodeE2CodexInverse
import Proof.LocalCalderon.ENodeE3Moments
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.E2Codex

open Set MeasureTheory Filter TopologicalSpace
open LocalCalderon.Thm21.E12 LocalCalderon.Thm21.Geom
open scoped ENNReal ContDiff Topology

variable {n : ℕ}

theorem integrable_l2_mul {U Q : Set (P n)} {F g : P n → ℂ}
    (hF : L2LocOn U F) (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hM : ∀ᵐ p ∂volume, ‖g p‖ ≤ M)
    (hz : ∀ p ∉ Q, g p = 0) : Integrable fun p => F p * g p := by
  let : IsFiniteMeasure ((volume : Measure (P n)).restrict Q) :=
    isFiniteMeasure_restrict.2 hQ.measure_lt_top.ne
  have hi : IntegrableOn (fun p => F p * g p) Q :=
    Cross.integrable_mul_bdd (hF Q hQU hQ) hg.restrict (ae_restrict_of_ae hM)
  exact hi.integrable_of_forall_notMem_eq_zero (fun p hp => by simp [hz p hp])

theorem integrable_l2_tensor {U : Set (P n)} {F : P n → ℂ} {A B : Set (E n)}
    (hF : L2LocOn U F) (hAB : A ×ˢ B ⊆ U) {Q₁ Q₂ : Set (E n)}
    (hQ₁ : IsCompact Q₁) (hQ₂ : IsCompact Q₂) (hA : Q₁ ⊆ A) (hB : Q₂ ⊆ B)
    {f g : E n → ℂ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    {M₁ M₂ : ℝ} (hb₁ : ∀ᵐ x ∂volume, ‖f x‖ ≤ M₁) (hb₂ : ∀ᵐ y ∂volume, ‖g y‖ ≤ M₂)
    (hz₁ : ∀ x ∉ Q₁, f x = 0) (hz₂ : ∀ y ∉ Q₂, g y = 0) :
    Integrable fun p => F p * (f p.1 * g p.2) := by
  obtain ⟨hf', hb₁'⟩ := Cross.bdd_fst hf hb₁
  obtain ⟨hg', hb₂'⟩ := Cross.bdd_snd hg hb₂
  refine integrable_l2_mul (M := M₁ * M₂) hF (hQ₁.prod hQ₂) ((prod_mono hA hB).trans hAB) (hf'.mul hg') ?_ ?_
  · filter_upwards [hb₁', hb₂'] with p h₁ h₂
    exact (norm_mul_le _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))
  · intro p hp
    by_cases h₁ : p.1 ∈ Q₁
    · simp [hz₂ p.2 (fun h₂ => hp ⟨h₁, h₂⟩)]
    · simp [hz₁ p.1 h₁]

theorem local_pair_x (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    (hK : L2LocOn S.C.innerTube (S.Kker θ₀ m s H))
    {A B : Set (E n)} (hAB : A ×ˢ B ⊆ S.C.innerTube)
    (hAΩ : A ⊆ S.C.Ω) (hBΩ : B ⊆ S.C.Ω) (hBo : IsOpen B)
    {ψ φ : E n → ℂ} (hψ : Cross.TestFn A ψ) (hφ : Cross.TestFn B φ) :
    (∫ p, S.Kker θ₀ m s H p * (S.L₁.appT ψ p.1 * S.L₂.app φ p.2)) =
      ∫ p, R₁ p * (ψ p.1 * S.L₂.app φ p.2) := by
  let a := S.L₁.appT ψ
  let b := S.L₂.app φ
  let K := S.Kker θ₀ m s H
  have gT := Cross.goodOp_appT S.adm₁ S.C.Ω.isOpen
  have gB := Cross.goodOp_app S.adm₂ S.C.Ω.isOpen
  have hψΩ : Cross.TestFn (S.C.Ω : Set (E n)) ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hAΩ⟩
  have hφΩ : Cross.TestFn (S.C.Ω : Set (E n)) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hBΩ⟩
  obtain ⟨ζ, hζ, -, hζ1, hζc, hζB⟩ := hφ.2.1.exists_contDiff_cutoff hBo hφ.2.2
  let ξ : E n → ℂ := fun y => (ζ y : ℂ)
  have hξ : Cross.TestFn B ξ := Cross.testFn_ofReal hζ hζc hζB
  obtain ⟨Ma, hMa⟩ := gT.bdd ψ hψΩ
  obtain ⟨Mb, hMb⟩ := gB.bdd φ hφΩ
  obtain ⟨Mψ, hMψ⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
  obtain ⟨Mξ, hMξ⟩ := hξ.1.continuous.bounded_above_of_compact_support hξ.2.1
  have iK : Integrable (fun p => K p * (a p.1 * ξ p.2)) :=
    integrable_l2_tensor hK hAB hψ.2.1 hξ.2.1 hψ.2.2 hξ.2.2
      (gT.meas ψ hψΩ) hξ.1.continuous.aestronglyMeasurable hMa (ae_of_all _ hMξ)
      (gT.zero ψ hψΩ) (fun _ hy => image_eq_zero_of_notMem_tsupport hy)
  have iR : Integrable (fun p => R₁ p * (ψ p.1 * ξ p.2)) :=
    integrable_l2_tensor hE.2.2.1 hAB hψ.2.1 hξ.2.1 hψ.2.2 hξ.2.2
      hψ.1.continuous.aestronglyMeasurable hξ.1.continuous.aestronglyMeasurable
      (ae_of_all _ hMψ) (ae_of_all _ hMξ)
      (fun _ hx => image_eq_zero_of_notMem_tsupport hx) (fun _ hy => image_eq_zero_of_notMem_tsupport hy)
  let F : P n → ℂ := fun p => K p * (a p.1 * ξ p.2) - R₁ p * (ψ p.1 * ξ p.2)
  have hzero : ∀ f : E n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ p, (f p.2 : ℂ) * F p = 0 := by
    intro f hf _
    let t : E n → ℂ := fun y => (f y : ℂ) * ξ y
    have ht : Cross.TestFn B t :=
      ⟨(Complex.ofRealCLM.contDiff.comp hf).mul hξ.1, hξ.2.1.mul_left,
        (tsupport_mul_subset_right).trans hξ.2.2⟩
    obtain ⟨hd, hc, hs⟩ := Cross.testOn_tensor hψ ht
    have he := hE.2.2.2.2.2.2.1 _ ⟨hd, hc, hs.trans hAB⟩
    simp_rw [Cross.inX_tensor gT.cmul ψ t] at he
    obtain ⟨Mf, hMf⟩ := (by
      have hfc : Continuous t := ht.1.continuous
      exact hfc.bounded_above_of_compact_support ht.2.1 : ∃ M, ∀ y, ‖t y‖ ≤ M)
    have itK := integrable_l2_tensor hK hAB hψ.2.1 ht.2.1 hψ.2.2 ht.2.2
      (gT.meas ψ hψΩ) ht.1.continuous.aestronglyMeasurable hMa (ae_of_all _ hMf)
      (gT.zero ψ hψΩ) (fun _ hy => image_eq_zero_of_notMem_tsupport hy)
    have itR := integrable_l2_tensor hE.2.2.1 hAB hψ.2.1 ht.2.1 hψ.2.2 ht.2.2
      hψ.1.continuous.aestronglyMeasurable ht.1.continuous.aestronglyMeasurable
      (ae_of_all _ hMψ) (ae_of_all _ hMf)
      (fun _ hx => image_eq_zero_of_notMem_tsupport hx) (fun _ hy => image_eq_zero_of_notMem_tsupport hy)
    have e : (fun p : P n => (f p.2 : ℂ) * F p) =
        fun p => (K p * (a p.1 * t p.2)) - R₁ p * (ψ p.1 * t p.2) := by
      funext p
      simp only [F, t]
      ring
    rw [e, integral_sub itK itR, sub_eq_zero]
    exact (integral_congr_ae (ae_of_all _ fun p => by
      change K p * (a p.1 * t p.2) = K p * (t p.2 * a p.1)
      ring)).trans he
  have iK' := integrable_l2_tensor hK hAB hψ.2.1 hφ.2.1 hψ.2.2 hφ.2.2
    (gT.meas ψ hψΩ) (gB.meas φ hφΩ) hMa hMb (gT.zero ψ hψΩ) (gB.zero φ hφΩ)
  have iR' := integrable_l2_tensor hE.2.2.1 hAB hψ.2.1 hφ.2.1 hψ.2.2 hφ.2.2
    hψ.1.continuous.aestronglyMeasurable (gB.meas φ hφΩ) (ae_of_all _ hMψ) hMb
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx) (gB.zero φ hφΩ)
  have e : (fun p : P n => b p.2 * F p) =
      fun p => K p * (a p.1 * b p.2) - R₁ p * (ψ p.1 * b p.2) := by
    funext p
    by_cases hy : p.2 ∈ tsupport φ
    · have h1 : ξ p.2 = 1 := by
        have hreal : ζ p.2 = 1 := interior_subset (hζ1 hy)
        simp [ξ, hreal]
      simp only [F, h1, mul_one]
      ring
    · simp [F, show b p.2 = 0 from gB.zero φ hφΩ p.2 hy]
  have hi : Integrable (fun p : P n => b p.2 * F p) := by rw [e]; exact iK'.sub iR'
  have hh := integrate_weight_snd (F := F) (iK.sub iR) hzero b hi
  rw [e, integral_sub iK' iR', sub_eq_zero] at hh
  exact hh

/-- A smooth cutoff in the first variable localizes both source pairings. -/
theorem green_local_terms (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s : ℝ}
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) {t φ : E n → ℂ}
    (ht : Cross.TestFn (S.C.Ω : Set (E n)) t) (hφ : Cross.TestFn (interior S.C.Y) φ) :
    Integrable (fun p => S.G p * (t p.1 * S.B φ p.2)) ∧
    Integrable (fun p => S.G p * (t p.1 * e3β S θ₀ m s φ p)) := by
  have hφΩ : Cross.TestFn (S.C.Ω : Set (E n)) φ :=
    ⟨hφ.1, hφ.2.1, hφ.2.2.trans (interior_subset.trans S.C.Y_sub_Ω)⟩
  obtain ⟨h1, h2, h3⟩ := Cross.testOn_tensor ht hφΩ
  constructor
  · have hi := e12_G_inYB_integrable hn S hB h1 h2 h3
    have e : (fun p => inY S.B (fun q => t q.1 * φ q.2) p) = fun p => t p.1 * S.B φ p.2 :=
      funext fun p => e3_B_cmul S hB hφ.1 (t p.1) p.2
    exact hi.congr (ae_of_all _ fun p => congrArg (S.G p * ·) (congrFun e p))
  · let F : P n → ℂ := fun p => t p.1 * e3F S.C θ₀ m s φ p
    have hF : ContDiff ℝ ∞ F :=
      (ht.1.comp contDiff_fst).mul (e3F_contDiff S.C θ₀ m s hcut hφ.1 hφ.2.2)
    have hFs : tsupport F ⊆ tsupport t ×ˢ tsupport φ := by
      apply closure_minimal _ ((isClosed_tsupport t).prod (isClosed_tsupport φ))
      intro p hp
      exact ⟨subset_tsupport _ (fun h => hp (by simp [F, h])),
        subset_tsupport _ (fun h => hp (by simp [F, e3F, h]))⟩
    have hFc := (ht.2.1.prod hφ.2.1).of_isClosed_subset (isClosed_tsupport F) hFs
    have hi := e12_G_inYB_integrable hn S hB hF hFc
      (hFs.trans (prod_mono ht.2.2 hφΩ.2.2))
    have e : inY S.B F = fun p => t p.1 * e3β S θ₀ m s φ p := by
      funext p
      exact e3_B_cmul S hB ((e3F_contDiff S.C θ₀ m s hcut hφ.1 hφ.2.2).comp
        (contDiff_const.prodMk contDiff_id)) (t p.1) p.2
    rw [e] at hi
    exact hi

theorem local_pair_y (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    (hK : L2LocOn S.C.innerTube (S.Kker θ₀ m s H))
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0)
    {A B : Set (E n)} (hAB : A ×ˢ B ⊆ S.C.innerTube)
    (hAΩ : A ⊆ S.C.Ω) (hBY : B ⊆ interior S.C.Y) (hAo : IsOpen A)
    {ψ φ : E n → ℂ} (hψ : Cross.TestFn A ψ) (hφ : Cross.TestFn B φ) :
    (∫ p, S.Kker θ₀ m s H p * (S.L₁.appT ψ p.1 * S.L₂.app φ p.2)) -
      (∫ p, S.G p * (S.L₁.appT ψ p.1 * S.B φ p.2)) =
      S.R2pair θ₀ m s R₂ (fun p => S.L₁.appT ψ p.1 * φ p.2) := by
  let a := S.L₁.appT ψ
  let b := S.L₂.app φ
  let K := S.Kker θ₀ m s H
  let β := e3β S θ₀ m s φ
  have gT := Cross.goodOp_appT S.adm₁ S.C.Ω.isOpen
  have gB := Cross.goodOp_app S.adm₂ S.C.Ω.isOpen
  have hψΩ : Cross.TestFn (S.C.Ω : Set (E n)) ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hAΩ⟩
  have hφY : Cross.TestFn (interior S.C.Y) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hBY⟩
  have hφΩ : Cross.TestFn (S.C.Ω : Set (E n)) φ := ⟨hφ.1, hφ.2.1,
    hφY.2.2.trans (interior_subset.trans S.C.Y_sub_Ω)⟩
  obtain ⟨ζ, hζ, -, hζ1, hζc, hζA⟩ := hψ.2.1.exists_contDiff_cutoff hAo hψ.2.2
  let ξ : E n → ℂ := fun x => (ζ x : ℂ)
  have hξ : Cross.TestFn A ξ := Cross.testFn_ofReal hζ hζc hζA
  have hξΩ : Cross.TestFn (S.C.Ω : Set (E n)) ξ := ⟨hξ.1, hξ.2.1, hξ.2.2.trans hAΩ⟩
  obtain ⟨Mb, hMb⟩ := gB.bdd φ hφΩ
  obtain ⟨Mφ, hMφ⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  have hβ0 : ∀ p : P n, p.2 ∉ interior S.C.Y → β p = 0 := by
    intro p hp
    have hov : φ =ᶠ[𝓝 p.2] 0 := Cross.ev_zero_of_notMem (fun hy => hp (hφY.2.2 hy))
    have he : (fun y => e3F S.C θ₀ m s φ (p.1, y)) =ᶠ[𝓝 p.2] 0 := by
      filter_upwards [hov] with y hy
      simp [e3F, hy]
    have hs : ContDiff ℝ ∞ (fun y => e3F S.C θ₀ m s φ (p.1, y)) :=
      (e3F_contDiff S.C θ₀ m s hcut hφ.1 hφY.2.2).comp (contDiff_const.prodMk contDiff_id)
    change S.B _ _ = 0
    rw [e3_B_local S hB hs contDiff_const he]
    change S.B (0 : E n → ℂ) p.2 = 0
    have h1 : ∀ i, d1 (0 : E n → ℂ) i p.2 = 0 := fun i =>
      PU.d1_eq_zero_of_eventuallyEq Filter.EventuallyEq.rfl i
    have h2 : ∀ i j, d2 (0 : E n → ℂ) i j p.2 = 0 := fun i j =>
      PU.d2_eq_zero_of_eventuallyEq Filter.EventuallyEq.rfl i j
    rw [hB.1 0 (show ContDiff ℝ ∞ (0 : E n → ℂ) from contDiff_const) p.2]
    simp only [h1, h2, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, add_zero]
  have hBexpr (t : E n → ℂ) :
      inY S.B (fun p => t p.1 * φ p.2) = fun p => t p.1 * S.B φ p.2 :=
    funext fun p => e3_B_cmul S hB hφ.1 (t p.1) p.2
  have hβexpr (t : E n → ℂ) :
      inY S.B (fun p => (1 - (S.C.cut θ₀ m s p : ℂ)) * (t p.1 * φ p.2)) =
        fun p => t p.1 * β p := funext (e3_inY_beta S hB θ₀ m s hcut hφ.1 hφY.2.2 t)
  have hβfull (t : E n → ℂ) :
      (∫ p in {p : P n | p.2 ∈ interior S.C.Y}, S.G p * (t p.1 * β p)) =
        ∫ p, S.G p * (t p.1 * β p) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by simp [hβ0 p hp])
  let F : P n → ℂ := fun p =>
    K p * (ξ p.1 * b p.2) - S.G p * (ξ p.1 * S.B φ p.2) -
      (R₂ p * (ξ p.1 * φ p.2) - S.G p * (ξ p.1 * β p))
  have hInts {t : E n → ℂ} (ht : Cross.TestFn A t) :
      Integrable (fun p => K p * (t p.1 * b p.2)) ∧
      Integrable (fun p => S.G p * (t p.1 * S.B φ p.2)) ∧
      Integrable (fun p => R₂ p * (t p.1 * φ p.2)) ∧
      Integrable (fun p => S.G p * (t p.1 * β p)) := by
    obtain ⟨Mt, hMt⟩ := ht.1.continuous.bounded_above_of_compact_support ht.2.1
    obtain ⟨hG1, hG2⟩ := green_local_terms hn S hcut hB ⟨ht.1, ht.2.1, ht.2.2.trans hAΩ⟩ hφY
    exact ⟨integrable_l2_tensor hK hAB ht.2.1 hφ.2.1 ht.2.2 hφ.2.2
      ht.1.continuous.aestronglyMeasurable (gB.meas φ hφΩ) (ae_of_all _ hMt) hMb
      (fun _ hx => image_eq_zero_of_notMem_tsupport hx) (gB.zero φ hφΩ),
      hG1, integrable_l2_tensor hE.2.2.2.1 hAB ht.2.1 hφ.2.1 ht.2.2 hφ.2.2
      ht.1.continuous.aestronglyMeasurable hφ.1.continuous.aestronglyMeasurable
      (ae_of_all _ hMt) (ae_of_all _ hMφ)
      (fun _ hx => image_eq_zero_of_notMem_tsupport hx) (fun _ hy => image_eq_zero_of_notMem_tsupport hy),
      hG2⟩
  obtain ⟨iK, iB, iR, iβ⟩ := hInts hξ
  have hF : Integrable F := (iK.sub iB).sub (iR.sub iβ)
  have hzero : ∀ f : E n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ p, (f p.1 : ℂ) * F p = 0 := by
    intro f hf _
    let t : E n → ℂ := fun x => (f x : ℂ) * ξ x
    have ht : Cross.TestFn A t :=
      ⟨(Complex.ofRealCLM.contDiff.comp hf).mul hξ.1, hξ.2.1.mul_left,
        (tsupport_mul_subset_right).trans hξ.2.2⟩
    obtain ⟨hd, hc, hs⟩ := Cross.testOn_tensor ht hφ
    have he := hE.2.2.2.2.2.2.2.1 _ ⟨hd, hc, hs.trans hAB⟩
    unfold Setting.R2pair at he
    simp_rw [Cross.inY_tensor gB.cmul t φ] at he
    rw [hBexpr t, hβexpr t, hβfull t] at he
    obtain ⟨jK, jB, jR, jβ⟩ := hInts ht
    have e : (fun p : P n => (f p.1 : ℂ) * F p) = fun p =>
        K p * (t p.1 * b p.2) - S.G p * (t p.1 * S.B φ p.2) -
          (R₂ p * (t p.1 * φ p.2) - S.G p * (t p.1 * β p)) := by
      funext p
      simp only [F, t]
      ring
    rw [e]
    have hsub := integral_sub (jK.sub jB) (jR.sub jβ)
    simp only [Pi.sub_apply] at hsub
    rw [integral_sub jK jB, integral_sub jR jβ] at hsub
    exact hsub.trans (sub_eq_zero.mpr he)
  obtain ⟨Ma, hMa⟩ := gT.bdd ψ hψΩ
  obtain ⟨ha, hMa'⟩ := Cross.bdd_fst (gT.meas ψ hψΩ) hMa
  have haξ (x : E n) : a x * ξ x = a x := by
    by_cases hx : x ∈ tsupport ψ
    · have hreal : ζ x = 1 := interior_subset (hζ1 hx)
      simp [ξ, hreal]
    · simp [show a x = 0 from gT.zero ψ hψΩ x hx]
  have ew (f : P n → ℂ) (g : P n → ℂ) :
      (fun p => a p.1 * (f p * (ξ p.1 * g p))) = fun p => f p * (a p.1 * g p) := by
    funext p
    calc a p.1 * (f p * (ξ p.1 * g p)) = f p * ((a p.1 * ξ p.1) * g p) := by ring
         _ = _ := by rw [haξ]
  have iKa := (iK.bdd_mul ha hMa').congr (ae_of_all _ (congrFun (ew K (fun p => b p.2))))
  have iBa := (iB.bdd_mul ha hMa').congr (ae_of_all _ (congrFun (ew S.G (fun p => S.B φ p.2))))
  have iRa := (iR.bdd_mul ha hMa').congr (ae_of_all _ (congrFun (ew R₂ (fun p => φ p.2))))
  have iβa := (iβ.bdd_mul ha hMa').congr (ae_of_all _ (congrFun (ew S.G β)))
  have h := integrate_weight_fst hF hzero a (hF.bdd_mul ha hMa')
  have e : (fun p : P n => a p.1 * F p) = fun p =>
      K p * (a p.1 * b p.2) - S.G p * (a p.1 * S.B φ p.2) -
        (R₂ p * (a p.1 * φ p.2) - S.G p * (a p.1 * β p)) := by
    funext p
    simp only [F, mul_sub, congrFun (ew K (fun p => b p.2)),
      congrFun (ew S.G (fun p => S.B φ p.2)), congrFun (ew R₂ (fun p => φ p.2)),
      congrFun (ew S.G β)]
  rw [e] at h
  have hsub := integral_sub (iKa.sub iBa) (iRa.sub iβa)
  simp only [Pi.sub_apply] at hsub
  rw [integral_sub iKa iBa, integral_sub iRa iβa] at hsub
  have hf := sub_eq_zero.mp (hsub.symm.trans h)
  unfold Setting.R2pair
  rw [hβexpr a, hβfull a]
  exact hf

theorem green_B_pair (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s : ℝ}
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) {ψ φ : E n → ℂ}
    (hψ : Cross.TestFn (S.C.Ω : Set (E n)) ψ) (hφ : Cross.TestFn (interior S.C.Y) φ) :
    (∫ p, S.G p * (S.L₁.appT ψ p.1 * S.B φ p.2)) = ∫ x, ψ x * S.B φ x := by
  let a := S.L₁.appT ψ
  let Q := tsupport φ
  have hQΩ : Q ⊆ S.C.Ω := hφ.2.2.trans (interior_subset.trans S.C.Y_sub_Ω)
  obtain ⟨hf0, hf⟩ := e3_Bphi S hB hφ.1 hφ.2.1 hQΩ
  have hfL : MemLp (S.B φ) 2 volume := by
    apply ((memLp_indicator_iff_restrict hφ.2.1.measurableSet.nullMeasurableSet).2 hf).ae_eq
    exact ae_of_all _ fun x => by
      change Q.indicator (S.B φ) x = S.B φ x
      by_cases hx : x ∈ Q
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hf0 x hx]
  have hfs : tsupport (S.B φ) ⊆ Q :=
    closure_minimal (fun x hx => by by_contra hout; exact hx (hf0 x hout)) (isClosed_tsupport φ)
  have hfc := hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hfs
  have hright := S.green.right_inv (S.B φ) hfL hfc (hfs.trans hQΩ) ψ hψ.1 hψ.2.1 hψ.2.2
  obtain ⟨ζ, hζ, -, hζ1, hζc, hζΩ⟩ := hψ.2.1.exists_contDiff_cutoff S.C.Ω.isOpen hψ.2.2
  let ξ : E n → ℂ := fun x => (ζ x : ℂ)
  have hξ : Cross.TestFn (S.C.Ω : Set (E n)) ξ := Cross.testFn_ofReal hζ hζc hζΩ
  have gT := Cross.goodOp_appT S.adm₁ S.C.Ω.isOpen
  obtain ⟨M, hM⟩ := gT.bdd ψ hψ
  obtain ⟨ha, hb⟩ := Cross.bdd_fst (gT.meas ψ hψ) hM
  have haξ (x : E n) : a x * ξ x = a x := by
    by_cases hx : x ∈ tsupport ψ
    · have hreal : ζ x = 1 := interior_subset (hζ1 hx)
      simp [ξ, hreal]
    · simp [show a x = 0 from gT.zero ψ hψ x hx]
  have hi := (green_local_terms hn S hcut hB hξ hφ).1
  have hi' : Integrable (fun p => S.G p * (a p.1 * S.B φ p.2)) :=
    (hi.bdd_mul ha hb).congr (ae_of_all _ fun p => by
      calc a p.1 * (S.G p * (ξ p.1 * S.B φ p.2)) = S.G p * ((a p.1 * ξ p.1) * S.B φ p.2) := by ring
           _ = _ := by rw [haξ])
  calc
    (∫ p, S.G p * (a p.1 * S.B φ p.2)) = ∫ x, (kernelOp S.C.Ω S.G (S.B φ) x) * a x := by
      refine (integral_prod _ hi').trans (congrArg _ (funext fun x => ?_))
      unfold kernelOp
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        have hz := hf0 y (fun hy' => hy (hQΩ hy'))
        simp [hz]), ← integral_mul_const]
      congr 1
      funext y
      ring
    _ = ∫ x, S.B φ x * ψ x := hright
    _ = ∫ x, ψ x * S.B φ x := integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

theorem commutation_rectangle (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    (hK : L2LocOn S.C.innerTube (S.Kker θ₀ m s H))
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0)
    {A B : Set (E n)} (hAB : A ×ˢ B ⊆ S.C.innerTube)
    (hAΩ : A ⊆ S.C.Ω) (hBY : B ⊆ interior S.C.Y) (hAo : IsOpen A) (hBo : IsOpen B)
    {ψ φ : E n → ℂ} (hψ : Cross.TestFn A ψ) (hφ : Cross.TestFn B φ) :
    S.R2pair θ₀ m s R₂ (fun p => S.L₁.appT ψ p.1 * φ p.2) -
        (∫ p, R₁ p * (ψ p.1 * S.L₂.app φ p.2)) = -∫ x, ψ x * S.B φ x := by
  have hφY : Cross.TestFn (interior S.C.Y) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hBY⟩
  have hψΩ : Cross.TestFn (S.C.Ω : Set (E n)) ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hAΩ⟩
  have hx := local_pair_x S hE hK hAB hAΩ (hBY.trans (interior_subset.trans S.C.Y_sub_Ω)) hBo hψ hφ
  have hy := local_pair_y hn S hE hK hcut hB hAB hAΩ hBY hAo hψ hφ
  have hz := green_B_pair hn S hcut hB hψΩ hφY
  rw [← hy, hx, hz]
  ring

#print axioms commutation_rectangle

end LocalCalderon.Thm21.E2Codex
