module

public import Proof.LocalCalderon.ENodeE2CodexCompose
import Proof.LocalCalderon.InhomCurry
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.E2Codex

open Set MeasureTheory Filter TopologicalSpace
open LocalCalderon.Thm21.E12 LocalCalderon.Thm21.Geom
open scoped ENNReal ContDiff Topology

variable {n : ℕ}

theorem rep_equation_x (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    {Φ : P n → ℂ} (hΦ : TestOn S.C.innerTube Φ) :
    (∫ p, repKernel S R₁ p * inX S.L₁.appT Φ p) = ∫ p, R₁ p * Φ p := by
  let D := Prod.fst '' tsupport Φ
  let Q := Prod.snd '' tsupport Φ
  have hD : IsCompact D := hΦ.2.1.image continuous_fst
  have hQ : IsCompact Q := hΦ.2.1.image continuous_snd
  have hDΩ : D ⊆ S.C.Ω := by
    rintro _ ⟨p, hp, rfl⟩
    exact (e12_innerTube_ΩΩ S.C (hΦ.2.2 hp)).1
  have hQY : Q ⊆ interior S.C.Y := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hΦ.2.2 hp).1
  obtain ⟨K, hK, hKΩ, hDK, -, hR0, hR, hRep, -⟩ :=
    rep_kernel_data hn S hE hsmall hD hDΩ hQ hQY
  have hΦK : TestOn (K ×ˢ Q) Φ := ⟨hΦ.1, hΦ.2.1, fun p hp =>
    ⟨hDK ⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩⟩
  let gX := Cross.goodX_appT S.adm₁ S.C.Ω.isOpen
  obtain ⟨hgX, ⟨M, hM⟩, hg0⟩ := gX Φ hΦ.1 hΦ.2.1
    (hΦK.2.2.trans (prod_mono hKΩ (subset_univ Q)))
  let : IsFiniteMeasure ((volume : Measure (P n)).restrict (K ×ˢ Q)) :=
    isFiniteMeasure_restrict.2 (hK.prod hQ).measure_lt_top.ne
  have hRepI : Integrable (fun p => repKernel S R₁ p * inX S.L₁.appT Φ p)
      ((volume.restrict K).prod (volume.restrict Q)) := by
    rw [← Cross.volume_restrict_rect] at hRep ⊢
    exact Cross.integrable_mul_bdd hRep hgX.restrict (ae_restrict_of_ae hM)
  have hRI : Integrable (fun p => R₁ p * Φ p) ((volume.restrict K).prod (volume.restrict Q)) := by
    obtain ⟨M, hM⟩ := hΦ.1.continuous.bounded_above_of_compact_support hΦ.2.1
    rw [← Cross.volume_restrict_rect] at hR ⊢
    exact Cross.integrable_mul_bdd hR hΦ.1.continuous.aestronglyMeasurable.restrict
      (ae_restrict_of_ae (ae_of_all _ hM))
  have heR : (∫ p in K ×ˢ Q, R₁ p * Φ p) = ∫ p, R₁ p * Φ p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
      simp [image_eq_zero_of_notMem_tsupport (fun ht => hp (hΦK.2.2 ht))])
  rw [Cross.integral_inX_eq gX (X := K ×ˢ Q) (prod_mono hKΩ (subset_univ Q)) hΦK, ← heR]
  rw [Cross.volume_restrict_rect, integral_prod_symm _ hRepI, integral_prod_symm _ hRI]
  apply integral_congr_ae
  have hRs : ∀ᵐ y ∂volume.restrict Q, MemLp (fun w => R₁ (w, y)) 2 (volume.restrict K) :=
    MemLp.ae_memLp_prod_right (f := fun q : P n => R₁ q.swap)
      (hR.comp_measurePreserving Measure.measurePreserving_swap)
  filter_upwards [hRs, ae_restrict_mem hQ.measurableSet] with y hy hyQ
  let f : E n → ℂ := fun w => R₁ (w, y)
  let ψ : E n → ℂ := fun x => Φ (x, y)
  have hψ := Cross.testFn_slice_x hΦK y
  have hψΩ : Cross.TestFn (S.C.Ω : Set (E n)) ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hKΩ⟩
  have hfL : MemLp f 2 volume := by
    apply ((memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 hy).ae_eq
    exact ae_of_all _ fun w => by
      change K.indicator f w = f w
      by_cases hw : w ∈ K
      · exact indicator_of_mem hw _
      · exact (indicator_of_notMem hw _).trans (hR0 y hyQ w hw).symm
  have hfs : tsupport f ⊆ K :=
    closure_minimal (fun w hw => by by_contra hout; exact hw (hR0 y hyQ w hout)) hK.isClosed
  have hfc := hK.of_isClosed_subset (isClosed_tsupport _) hfs
  have e (x : E n) : repKernel S R₁ (x, y) = kernelOp S.C.Ω S.G f x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      simp [hR0 y hyQ w (fun hwK => hw (hKΩ hwK))]).symm
  change (∫ x in K, repKernel S R₁ (x, y) * S.L₁.appT ψ x) = ∫ x in K, f x * ψ x
  simp_rw [e]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by simp [(Cross.goodOp_appT S.adm₁ S.C.Ω.isOpen).zero ψ hψΩ x (fun hs => hx (hψ.2.2 hs))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by
        have hzero : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hx (hψ.2.2 hs))
        rw [hzero, mul_zero])]
  exact S.green.right_inv f hfL hfc (hfs.trans hKΩ) ψ hψ.1 hψ.2.1 hψΩ.2.2

theorem rep_integrate_y (S : Setting n) {R : P n → ℂ} {K Q : Set (E n)}
    (hKΩ : K ⊆ S.C.Ω)
    (hR0 : ∀ y ∈ Q, ∀ w ∉ K, R (w, y) = 0)
    (hI : Integrable (fun z : E n × (E n × E n) => S.G (z.1, z.2.1) * R z.2)
      ((volume.restrict K).prod ((volume.restrict K).prod (volume.restrict Q))))
    {b : E n → ℂ} (hb : AEStronglyMeasurable b volume) {M : ℝ}
    (hM : ∀ᵐ y ∂volume, ‖b y‖ ≤ M) (hb0 : ∀ y ∉ Q, b y = 0) :
    ∀ᵐ x ∂volume.restrict K, (∫ y, repKernel S R (x, y) * b y) =
      kernelOp S.C.Ω S.G (fun w => ∫ y, R (w, y) * b y) x := by
  let μ := (volume : Measure (E n)).restrict K
  let ν := (volume : Measure (E n)).restrict Q
  have hqw : QuasiMeasurePreserving (fun z : E n × (E n × E n) => z.2.2) (μ.prod (μ.prod ν)) ν :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).comp
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ.prod ν))
  have hi : Integrable (fun z : E n × (E n × E n) => S.G (z.1, z.2.1) * R z.2 * b z.2.2)
      (μ.prod (μ.prod ν)) :=
    hI.mul_bdd (hb.restrict.comp_quasiMeasurePreserving hqw) (hqw.ae (ae_restrict_of_ae hM))
  filter_upwards [hi.prod_right_ae] with x hx
  have h₁ : (∫ y, repKernel S R (x, y) * b y) =
      ∫ y in Q, ∫ w in K, S.G (x, w) * R (w, y) * b y := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q)
      (fun y hy => by simp [hb0 y hy])]
    congr 1
    funext y
    by_cases hy : y ∈ Q
    · rw [integral_mul_const]
      congr 1
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun w hw => by simp [hR0 y hy w hw])).symm
    · simp [hb0 y hy]
  have h₂ :
      (∫ w in K, ∫ y in Q, S.G (x, w) * R (w, y) * b y) =
        kernelOp S.C.Ω S.G (fun w => ∫ y, R (w, y) * b y) x := by
    unfold kernelOp
    have hR0' : ∀ w ∉ K, (∫ y, R (w, y) * b y) = 0 := by
      intro w hw
      apply integral_eq_zero_of_ae
      refine ae_of_all _ fun y => ?_
      by_cases hy : y ∈ Q
      · simp [hR0 y hy w hw]
      · simp [hb0 y hy]
    have he1 :
        (∫ w in K, S.G (x, w) * ∫ y, R (w, y) * b y) = ∫ w in S.C.Ω, S.G (x, w) * ∫ y, R (w, y) * b y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by simp [hR0' w hw])).trans
        ((setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
          simp [hR0' w (fun hwK => hw (hKΩ hwK))])).symm)
    refine Eq.trans ?_ he1
    congr 1
    funext w
    have he : (∫ y in Q, R (w, y) * b y) = ∫ y, R (w, y) * b y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hb0 y hy])
    rw [← he, ← integral_const_mul]
    congr 1
    funext y
    ring
  exact h₁.trans ((integral_integral_swap hx).symm.trans h₂)


theorem rep_equation_y_rectangle (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    {Kbd : ℕ → ℝ} {Kc : ℝ} (hstd : S.Std Kbd Kc)
    (hK : L2LocOn S.C.innerTube (S.Kker θ₀ m s H))
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {A B : Set (E n)} (hAB : A ×ˢ B ⊆ S.C.innerTube)
    (hAΩ : A ⊆ S.C.Ω) (hBY : B ⊆ interior S.C.Y)
    {ψ φ : E n → ℂ} (hψ : Cross.TestFn A ψ) (hφ : Cross.TestFn B φ) :
    (∫ p, repKernel S R₁ p * (ψ p.1 * S.L₂.app φ p.2)) =
      ∫ p, S.Kker θ₀ m s H p * (ψ p.1 * S.L₂.app φ p.2) := by
  let D := tsupport ψ
  let Q := tsupport φ
  let b := S.L₂.app φ
  let g := S.B φ
  let v : E n → ℂ := fun w => ∫ y, R₁ (w, y) * b y
  let β := e3β S θ₀ m s φ
  have hDΩ : D ⊆ S.C.Ω := hψ.2.2.trans hAΩ
  have hQY : Q ⊆ interior S.C.Y := hφ.2.2.trans hBY
  have hQΩ : Q ⊆ S.C.Ω := hQY.trans (interior_subset.trans S.C.Y_sub_Ω)
  have hψΩ : Cross.TestFn (S.C.Ω : Set (E n)) ψ := ⟨hψ.1, hψ.2.1, hDΩ⟩
  have hφΩ : Cross.TestFn (S.C.Ω : Set (E n)) φ := ⟨hφ.1, hφ.2.1, hQΩ⟩
  have hφY : Cross.TestFn (interior S.C.Y) φ := ⟨hφ.1, hφ.2.1, hQY⟩
  obtain ⟨K, hKc, hKΩ, hDK, hQK, hR0, hR, hRep, hI⟩ :=
    rep_kernel_data hn S hE hsmall hψ.2.1 hDΩ hφ.2.1 hQY
  obtain ⟨c2, c1, c0, hBf⟩ := hstd.bform
  have gA := Cross.goodOp_app S.adm₂ S.C.Ω.isOpen
  obtain ⟨Mb, hMb⟩ := gA.bdd φ hφΩ
  have hb0 : ∀ y ∉ Q, b y = 0 := gA.zero φ hφΩ
  have hψ0 : ∀ x ∉ K, ψ x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport (fun hxD => hx (hDK hxD))
  have hFub := rep_integrate_y S hKΩ hR0 hI (gA.meas φ hφΩ) hMb hb0
  have hc (χ : E n → ℂ) (hχ : Cross.TestFn (S.C.Ω : Set (E n)) χ) :=
    commutation_all hn S hE hK hsmall hcut hBf hχ hφY
  have hinv := invert_error_of_commutation hn S hE hstd hsmall hcut hφY hc
  obtain ⟨hg0, hgL⟩ := e3_Bphi S hBf hφ.1 hφ.2.1 hQΩ
  have hgFull : MemLp g 2 volume := by
    apply ((memLp_indicator_iff_restrict hφ.2.1.measurableSet.nullMeasurableSet).2 hgL).ae_eq
    exact ae_of_all _ fun w => by
      change Q.indicator g w = g w
      by_cases hw : w ∈ Q
      · exact indicator_of_mem hw _
      · exact (indicator_of_notMem hw _).trans (hg0 w hw).symm
  have hvFull : MemLp v 2 volume := by
    have hv' : v = fun w => sourceAction S R₁ φ w + g w := by
      funext w
      simp [sourceAction, v, b, g]
    rw [hv']
    exact ((sourceAction_pair S hE hstd hsmall hφY).1).add hgFull
  have hv0 (w : E n) (hw : w ∉ K) : v w = 0 := by
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ Q
    · simp [hR0 y hy w hw]
    · simp [hb0 y hy]
  obtain ⟨_, hbounded⟩ := S.green.bounded K hKΩ hKc
  have hGv := (hbounded v hvFull hv0).1
  have hGg := (hbounded g hgFull (fun w hw => hg0 w (fun hwQ => hw (hQK hwQ)))).1
  have hGV : ∀ᵐ x ∂volume.restrict K,
      kernelOp S.C.Ω S.G v x = errorAction S θ₀ m s R₂ φ x + kernelOp S.C.Ω S.G g x := by
    filter_upwards [hGv, hGg, ae_restrict_of_ae_restrict_of_subset hKΩ hinv] with x hxv hxg hx
    have hsub (w : E n) : sourceAction S R₁ φ w = v w - g w := rfl
    unfold kernelOp at hx ⊢
    simp_rw [hsub, mul_sub] at hx
    rw [integral_sub hxv hxg] at hx
    linear_combination hx
  have hinner : ∀ᵐ x ∂volume.restrict K,
      (∫ y, repKernel S R₁ (x, y) * b y) =
      errorAction S θ₀ m s R₂ φ x + kernelOp S.C.Ω S.G g x := by
    filter_upwards [hFub, hGV] with x h1 h2
    exact h1.trans h2
  obtain ⟨Mψ, hMψ⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
  obtain ⟨Mφ, hMφ⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  have hR₂I : Integrable (fun p => R₂ p * (ψ p.1 * φ p.2)) :=
    integrable_l2_tensor hE.2.2.2.1 hAB hψ.2.1 hφ.2.1 hψ.2.2 hφ.2.2
      hψ.1.continuous.aestronglyMeasurable hφ.1.continuous.aestronglyMeasurable
      (ae_of_all _ hMψ) (ae_of_all _ hMφ)
      (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
      (fun _ hy => image_eq_zero_of_notMem_tsupport hy)
  obtain ⟨hGgI, hGβI⟩ := green_local_terms hn S hcut hBf hψΩ hφY
  have hβ0 (p : P n) (hp : p.2 ∉ interior S.C.Y) : β p = 0 := by
    obtain ⟨W, hW, hWΩ, hw⟩ := e12_far S.C
    have hw' : ∀ y ∈ S.C.Y, ∀ x, S.C.ed y x < ENNReal.ofReal (2 * S.C.R) → x ∈ W := by
      intro y hy x hx
      rw [S.C.enode_ed_symm] at hx
      exact hw y hy x hx
    exact (e3_beta_smooth S hBf θ₀ m s hcut hsmall hW hWΩ hw' hφ.1 hφ.2.1 hQY).1 p
      (fun hz => hp (hQY hz.1.2))
  have hGgEq (x : E n) :
      (∫ y, S.G (x, y) * (ψ x * g y)) = ψ x * kernelOp S.C.Ω S.G g x := by
    unfold kernelOp
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      have hz : g y = 0 := hg0 y (fun hyQ => hy (hQΩ hyQ))
      simp [hz]), ← integral_const_mul]
    congr 1
    funext y
    ring
  have hGβEq (x : E n) :
      (∫ y, S.G (x, y) * (ψ x * β (x, y))) =
        ψ x * ∫ y in interior S.C.Y, S.G (x, y) * β (x, y) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hβ0 (x, y) hy]),
      ← integral_const_mul]
    congr 1
    funext y
    ring
  have hR₂Eq (x : E n) :
      (∫ y, R₂ (x, y) * (ψ x * φ y)) = ψ x * ∫ y, R₂ (x, y) * φ y := by
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  have hβset :
      (∫ p in {p : P n | p.2 ∈ interior S.C.Y}, S.G p * (ψ p.1 * β p)) =
        ∫ p, S.G p * (ψ p.1 * β p) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by simp [hβ0 p hp])
  have hRepI : Integrable (fun p => repKernel S R₁ p * (ψ p.1 * b p.2))
      ((volume.restrict K).prod (volume.restrict Q)) := by
    obtain ⟨hmψ, hbψ⟩ := Cross.bdd_fst hψ.1.continuous.aestronglyMeasurable (ae_of_all _ hMψ)
    obtain ⟨hmb, hbb⟩ := Cross.bdd_snd (gA.meas φ hφΩ) hMb
    let : IsFiniteMeasure ((volume : Measure (P n)).restrict (K ×ˢ Q)) :=
      isFiniteMeasure_restrict.2 (hKc.prod hφ.2.1).measure_lt_top.ne
    rw [← Cross.volume_restrict_rect] at hRep ⊢
    refine Cross.integrable_mul_bdd hRep (hmψ.mul hmb).restrict (C := Mψ * Mb) ?_
    apply ae_restrict_of_ae
    filter_upwards [hbψ, hbb] with p h1 h2
    exact (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
  have heRep :
      (∫ p, repKernel S R₁ p * (ψ p.1 * b p.2)) =
        ∫ x in K, ψ x * (errorAction S θ₀ m s R₂ φ x + kernelOp S.C.Ω S.G g x) := by
    have he : (∫ p in K ×ˢ Q, repKernel S R₁ p * (ψ p.1 * b p.2)) =
        ∫ p, repKernel S R₁ p * (ψ p.1 * b p.2) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
        by_cases hx : p.1 ∈ K
        · simp [hb0 p.2 (fun hy => hp ⟨hx, hy⟩)]
        · simp [hψ0 p.1 hx])
    rw [← he, Cross.volume_restrict_rect, integral_prod _ hRepI]
    apply integral_congr_ae
    filter_upwards [hinner] with x hx
    rw [← hx, ← integral_const_mul]
    have he' : (∫ y in Q, ψ x * (repKernel S R₁ (x, y) * b y)) =
        ∫ y, ψ x * (repKernel S R₁ (x, y) * b y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hb0 y hy])
    rw [← he']
    congr 1
    funext y
    ring
  have ir := hR₂I.integral_prod_left.congr (ae_of_all _ hR₂Eq)
  have ib := hGβI.integral_prod_left.congr (ae_of_all _ hGβEq)
  have ig := hGgI.integral_prod_left.congr (ae_of_all _ hGgEq)
  have e2 := hE.2.2.2.2.2.2.2.1 _ (GK.testOn_mono hAB (Cross.testOn_tensor hψ hφ))
  have hBexpr : inY S.B (fun p => ψ p.1 * φ p.2) = fun p => ψ p.1 * g p.2 :=
    funext fun p => e3_B_cmul S hBf hφ.1 (ψ p.1) p.2
  have hβexpr :
      inY S.B (fun p => (1 - (S.C.cut θ₀ m s p : ℂ)) * (ψ p.1 * φ p.2)) =
        fun p => ψ p.1 * β p := funext (e3_inY_beta S hBf θ₀ m s hcut hφ.1 hQY ψ)
  unfold Setting.R2pair at e2
  simp_rw [Cross.inY_tensor gA.cmul ψ φ] at e2
  rw [hBexpr, hβexpr, hβset] at e2
  have hGgI' : Integrable (fun p : P n => S.G p * (ψ p.1 * g p.2)) := hGgI
  have hGβI' : Integrable (fun p : P n => S.G p * (ψ p.1 * β p)) := hGβI
  let μp : Measure (P n) := (volume : Measure (E n)).prod (volume : Measure (E n))
  change (∫ p, S.Kker θ₀ m s H p * (ψ p.1 * b p.2)) -
    (∫ p : P n, S.G p * (ψ p.1 * g p.2) ∂μp) =
    (∫ p : P n, R₂ p * (ψ p.1 * φ p.2) ∂μp) -
      (∫ p : P n, S.G p * (ψ p.1 * β p) ∂μp) at e2
  rw [integral_prod _ hGgI', integral_prod _ hR₂I, integral_prod _ hGβI'] at e2
  simp_rw [hGgEq, hR₂Eq, hGβEq] at e2
  rw [heRep, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hψ0 x hx])]
  unfold errorAction
  simp only [mul_add, mul_sub]
  have hsum := integral_add (ir.sub ib) ig
  simp only [Pi.sub_apply] at hsum
  rw [integral_sub ir ib] at hsum
  exact hsum.trans (by linear_combination -e2)

#print axioms rep_equation_y_rectangle

end LocalCalderon.Thm21.E2Codex
