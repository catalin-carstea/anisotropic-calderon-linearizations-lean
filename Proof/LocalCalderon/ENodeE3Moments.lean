module
public import Proof.LocalCalderon.ENodeE3MassE
public import Proof.LocalCalderon.ENodeE3Mass
public import Proof.LocalCalderon.ENodeE3Support
public import Proof.LocalCalderon.CutReg
import Mathlib

/-! E3 `mass`, `moments_ii` and `moments_iii`, unconditionally (the cut regularity premise is
supplied by `cutReg`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- The common threshold: the cut function is smooth and `3r < R` on `Y`. -/
theorem e3_threshold (hn : 2 ≤ n) (K : ℕ → ℝ) {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ContDiffOn ℝ ∞ (C.cut θ₀ m s) {p : P n | p.2 ∈ interior C.Y} ∧
      ∀ y ∈ C.Y, 3 * C.r m s y < C.R := by
  obtain ⟨m₁, _Cj, h₁⟩ := cutReg n hn K θ₀ hθ
  obtain ⟨m₂, h₂⟩ := e3_radius_small (n := n) K
  exact ⟨max m₁ m₂, fun m hm s hs C hC =>
    ⟨(h₁ m (le_of_max_le_left hm) s hs C hC).1, h₂ m (le_of_max_le_right hm) s hs C hC⟩⟩

/-- **E3 mass**, for fixed data. -/
theorem e3_massId (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) (m : ℕ)
    (s Cc : ℝ) (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hI : S.Inner θ₀ m s H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) (v u : E n → ℂ) (hv : ContinuousOn v S.C.Ω)
    (hu : ContinuousOn u S.C.Ω) (hvs : S.SolT v) (hus : S.Sol u)
    (hbr : ContDiffOn ℝ ∞ u S.C.Ω ∨ ∃ b0 : E n → ℂ, ∀ φ y, S.B φ y = b0 y * φ y) :
    S.MassId θ₀ m s R₁ R₂ v u := by
  refine ⟨e3_mom1_l2 S θ₀ m s Cc H R₁ R₂ h hsmall v hv,
    fun φ hφ hφc hφY => e3_mass_b hn S θ₀ m s Cc H R₁ R₂ h hI hsmall hcut hB v hv hvs φ hφ hφc hφY,
    e3_mom1_vanishes_on_W S θ₀ m s Cc H R₁ R₂ h v,
    e3_mass_d hn S θ₀ m s Cc H R₁ R₂ h hsmall hcut hB u hu hbr,
    fun ψ hψ hψc hψY => ?_, e3_mass_f S θ₀ m s Cc H R₁ R₂ h hsmall hcut hB u hu hbr⟩
  rcases hbr with hsm | ⟨b0, hmul⟩
  · exact e3_mass_e_smooth hn S θ₀ m s Cc H R₁ R₂ h hI hsmall hcut hB u hsm hus ψ hψ hψc hψY
  · exact e3_mass_e_mul hn S hθ m s Cc H R₁ R₂ h hI hsmall hcut hB b0 hmul u hu hus ψ hψ hψc hψY

/-- **E3 `mass`** (TeX (mass)), unconditionally. -/
theorem mass : MassStmt n := by
  intro hn K Kc θ₀ hθ
  obtain ⟨m₀, hm₀⟩ := e3_threshold hn K hθ
  refine ⟨m₀, fun m hm s hs S hS N H' Cc R₁ R₂c _hExt h hI v u hv hu hvs hus hbr => ?_⟩
  obtain ⟨hcut, hsmall⟩ := hm₀ m hm s hs S.C hS.bounded
  obtain ⟨c2, c1, c0, hB⟩ := hS.bform
  exact e3_massId hn S hθ m s Cc H' R₁ R₂c h hI hsmall hcut hB v u hv.continuousOn
    hu.continuousOn hvs hus hbr

theorem e3_admissible_mono {L : Op n} {U V : Set (E n)} (hL : L.Admissible U) (hVU : V ⊆ U) :
    L.Admissible V := by
  obtain ⟨ha, hb, hc, κ, m, hκ, hκ0, hm, ham⟩ := hL
  exact ⟨fun i k => (ha i k).mono hVU, fun i => (hb i).mono hVU,
    fun K hK hKc => hc K (hK.trans hVU) hKc, κ, m, hκ.mono hVU, fun x hx => hκ0 x (hVU hx),
    ⟨fun i k => (hm.1 i k).mono hVU, fun x hx => hm.2 x (hVU hx)⟩, fun x hx => ham x (hVU hx)⟩

/-- A locally `L²` function against `T φ` for a test function `φ` supported in `O`. -/
theorem e3_int_test_mul {O Ω : Set (E n)} {f : E n → ℂ} (hf : L2Loc O f)
    {T : (E n → ℂ) → E n → ℂ} (hT : Cross.GoodOp T Ω) {φ : E n → ℂ}
    (hφ : Cross.TestFn Ω φ) (hφO : tsupport φ ⊆ O) :
    Integrable (fun x => f x * T φ x) := by
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have hi : IntegrableOn (fun x => f x * T φ x) (tsupport φ) :=
    (hf _ hφO hK).integrable_mul (e3_memLp_cpt hT hφ hK)
  exact hi.integrable_of_forall_notMem_eq_zero fun x hx => by simp [hT.zero φ hφ x hx]

/-- In the multiplication case the second moment vanishes on any ball whose `2R`-neighbourhood
lies in `W`. -/
theorem e3_mom2_zero_ball (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 b0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) (hmul : ∀ φ y, S.B φ y = b0 y * φ y) (u : E n → ℂ)
    {Z : Set (E n)}
    (hnear : ∀ x ∈ Z, ∀ y, S.C.ed x y < ENNReal.ofReal (2 * S.C.R) → y ∈ S.C.W) :
    ∀ x ∈ Z, S.mom2 θ₀ m s R₂ u x = 0 := by
  have hc : b0 =ᵐ[volume.restrict S.C.W] 0 :=
    Filter.EventuallyEq.trans (ae_of_all _ (e3_b0_eq S hB hmul)) hB.2.2.2.2.2.2
  intro x hx
  have hdist (y : E n) (hy : y ∈ S.C.Y)
      (hd : S.C.ed x y ≤ ENNReal.ofReal (3 * S.C.r m s y)) : y ∈ S.C.W :=
    hnear x hx y (e3_lt_two_R S.C m s hsmall hy hd)
  have hR (y : E n) : R₂ (x, y) = 0 := by
    by_contra hn
    obtain ⟨hy, hyW, -, hd⟩ := h.2.1 (x, y) hn
    exact hyW (hdist y (interior_subset hy) hd)
  have hcz := (ae_restrict_iff' S.C.W_open.measurableSet).1 hc
  have hz : ∀ᵐ y ∂volume.restrict (interior S.C.Y),
      S.G (x, y) * S.B (fun y' =>
        (1 - (S.C.cut θ₀ m s (x, y') : ℂ)) * (S.C.χ y' : ℂ) * u y') y = 0 := by
    filter_upwards [ae_restrict_of_ae hcz, ae_restrict_mem isOpen_interior.measurableSet]
      with y hyW hy
    rw [hmul]
    by_cases hd : S.C.ed x y < ENNReal.ofReal (3 * S.C.r m s y)
    · simp [hyW (hdist y (interior_subset hy) hd.le)]
    · rw [show S.C.cut θ₀ m s (x, y) = 1 from if_neg hd]
      simp
  simp [Setting.mom2, hR, integral_eq_zero_of_ae hz]

/-- **E3 (iii)**: the moments of fixed solutions do not depend on `s`. -/
theorem moments_iii : MomentsIIIStmt n := by
  intro hn K Kc θ₀ hθ
  obtain ⟨m₀, hm₀⟩ := e3_threshold hn K hθ
  refine ⟨m₀, fun m hm S hS v u hv hu hvs hus hmul' s₁ hs₁ s₂ hs₂ N₁ N₂ H₁ H₂ Cc₁ Cc₂
    R₁ R₂c R₁' R₂c' _ h₁ hI₁ _ h₂ hI₂ => ?_⟩
  obtain ⟨b0, hmul⟩ := hmul'
  obtain ⟨hcut₁, hsm₁⟩ := hm₀ m hm s₁ hs₁ S.C hS.bounded
  obtain ⟨hcut₂, hsm₂⟩ := hm₀ m hm s₂ hs₂ S.C hS.bounded
  obtain ⟨c2, c1, c0, hB⟩ := hS.bform
  have M₁ := e3_massId hn S hθ m s₁ Cc₁ H₁ R₁ R₂c h₁ hI₁ hsm₁ hcut₁ hB v u hv.continuousOn
    hu.continuousOn hvs hus (Or.inr ⟨b0, hmul⟩)
  have M₂ := e3_massId hn S hθ m s₂ Cc₂ H₂ R₁' R₂c' h₂ hI₂ hsm₂ hcut₂ hB v u hv.continuousOn
    hu.continuousOn hvs hus (Or.inr ⟨b0, hmul⟩)
  obtain ⟨b, ρ, hρ, hbW, hnear⟩ := S.C.near_W
  have hΩo : IsOpen (S.C.Ω : Set (E n)) := S.C.Ω.isOpen
  have gA := Cross.goodOp_app S.adm₂ hΩo
  have gT := Cross.goodOp_appT S.adm₁ hΩo
  have hYΩ : interior S.C.Y ⊆ S.C.Ω := fun y hy => S.C.Y_sub_Ω (interior_subset hy)
  have hY₀Ω : S.C.Y₀ ⊆ S.C.Ω := fun y hy => hYΩ (S.C.Y₀_sub_int hy)
  constructor
  · refine e3_equal_of_common_source (⟨interior S.C.Y, isOpen_interior⟩ : Opens (E n))
      hS.cstd.Yconn hn S.L₂ (e3_admissible_mono S.adm₂ hYΩ) false _ _ M₁.1 M₂.1
      (fun φ hφ hφc hφY => ?_) (Metric.ball b ρ) Metric.isOpen_ball (Metric.nonempty_ball.2 hρ)
      (fun x hx => S.C.Y₀_sub_int (hbW hx).1) ?_
    · have hφT : Cross.TestFn (S.C.Ω : Set (E n)) φ := ⟨hφ, hφc, hφY.trans hYΩ⟩
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨e3_int_test_mul M₁.1 gA hφT hφY, e3_int_test_mul M₂.1 gA hφT hφY,
        by rw [M₁.2.1 φ hφ hφc hφY, M₂.2.1 φ hφ hφc hφY]⟩
    · refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (ae_of_all _ fun x hx => ?_)
      rw [M₁.2.2.1 x (hbW hx).2, M₂.2.2.1 x (hbW hx).2]
  · refine e3_equal_of_common_source (⟨S.C.Y₀, S.C.Y₀_open⟩ : Opens (E n))
      S.C.Y₀_conn hn S.L₁ (e3_admissible_mono S.adm₁ hY₀Ω) true _ _ M₁.2.2.2.1 M₂.2.2.2.1
      (fun ψ hψ hψc hψY => ?_) (Metric.ball b ρ) Metric.isOpen_ball (Metric.nonempty_ball.2 hρ)
      (fun x hx => (hbW hx).1) ?_
    · have hψT : Cross.TestFn (S.C.Ω : Set (E n)) ψ := ⟨hψ, hψc, hψY.trans hY₀Ω⟩
      simp only [ite_true]
      exact ⟨e3_int_test_mul M₁.2.2.2.1 gT hψT hψY, e3_int_test_mul M₂.2.2.2.1 gT hψT hψY,
        by rw [M₁.2.2.2.2.1 ψ hψ hψc hψY, M₂.2.2.2.2.1 ψ hψ hψc hψY]⟩
    · refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (ae_of_all _ fun x hx => ?_)
      rw [e3_mom2_zero_ball S θ₀ m s₁ Cc₁ H₁ R₁ R₂c h₁ hsm₁ hB hmul u hnear x hx,
        e3_mom2_zero_ball S θ₀ m s₂ Cc₂ H₂ R₁' R₂c' h₂ hsm₂ hB hmul u hnear x hx]

theorem e3_affFam_smooth (k : Fin (n + 1)) : ContDiff ℝ ∞ (affFam k : E n → ℂ) := by
  refine Fin.cases ?_ (fun l => ?_) k
  · simp only [affFam, Fin.cons_zero]; exact contDiff_const
  · simp only [affFam, Fin.cons_succ]
    have h : ContDiff ℝ ∞ (fun x : E n => x l) := (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
    exact Complex.ofRealCLM.contDiff.comp h

/-- `B` is local on smooth functions. -/
theorem e3_B_local (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) {f g : E n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x : E n} (h : f =ᶠ[𝓝 x] g) :
    S.B f x = S.B g x := by
  rw [hB.1 f hf, hB.1 g hg]
  have h1 : ∀ i, d1 f i x = d1 g i x := fun i => by simp only [d1, h.fderiv_eq]
  have h2 : ∀ i k, d2 f i k x = d2 g i k x := fun i k => by
    simp only [d2]
    have he : (fun z => fderiv ℝ f z (axis k)) =ᶠ[𝓝 x] fun z => fderiv ℝ g z (axis k) :=
      (h.fderiv (𝕜 := ℝ)).mono fun z hz => by simp only [hz]
    rw [he.fderiv_eq]
  simp only [h1, h2, h.self_of_nhds]

/-- `χ = 1` near `Y₀`. -/
theorem e3_chi_near (S : Setting n) {x : E n} (hx : x ∈ S.C.Y₀) (u : E n → ℂ) :
    (fun y => (S.C.χ y : ℂ) * u y) =ᶠ[𝓝 x] u := by
  obtain ⟨N, hN, hYN, hχN⟩ := S.C.χ_one
  exact Filter.eventually_of_mem (hN.mem_nhds (hYN (subset_closure hx))) fun y hy => by
    simp [hχN y hy]

/-- **E3 (ii)**: affine functions have vanishing moments. -/
theorem moments_ii : MomentsIIStmt n := by
  intro hn K Kc θ₀ hθ
  obtain ⟨m₀, hm₀⟩ := e3_threshold hn K hθ
  refine ⟨m₀, fun m hm s hs S hS hA N H' Cc R₁ R₂c _ h hI => ?_⟩
  obtain ⟨hcut, hsm⟩ := hm₀ m hm s hs S.C hS.bounded
  obtain ⟨c2, c1, c0, hB⟩ := hS.bform
  have hΩo : IsOpen (S.C.Ω : Set (E n)) := S.C.Ω.isOpen
  have gA := Cross.goodOp_app S.adm₂ hΩo
  have gT := Cross.goodOp_appT S.adm₁ hΩo
  have hYΩ : interior S.C.Y ⊆ S.C.Ω := fun y hy => S.C.Y_sub_Ω (interior_subset hy)
  have hY₀Ω : S.C.Y₀ ⊆ S.C.Ω := fun y hy => hYΩ (S.C.Y₀_sub_int hy)
  have M : ∀ k, S.MassId θ₀ m s R₁ R₂c (affFam k) (affFam k) := fun k =>
    e3_massId hn S hθ m s Cc H' R₁ R₂c h hI hsm hcut hB (affFam k) (affFam k)
      (e3_affFam_smooth k).continuous.continuousOn (e3_affFam_smooth k).continuous.continuousOn
      (hA k).1 (hA k).2.1 (Or.inl (e3_affFam_smooth k).contDiffOn)
  have hzero : ∀ O : Set (E n), L2Loc O (fun _ : E n => (0 : ℂ)) := fun O K _ _ => MemLp.zero
  constructor
  · intro k
    obtain ⟨b, ρ, hρ, hbW, -⟩ := (M k).2.2.2.2.2
    exact e3_equal_of_common_source (⟨interior S.C.Y, isOpen_interior⟩ : Opens (E n))
      hS.cstd.Yconn hn S.L₂ (e3_admissible_mono S.adm₂ hYΩ) false _ _ (M k).1 (hzero _)
      (fun φ hφ hφc hφY => by
        have hφT : Cross.TestFn (S.C.Ω : Set (E n)) φ := ⟨hφ, hφc, hφY.trans hYΩ⟩
        simp only [Bool.false_eq_true, ite_false, Pi.zero_apply, zero_mul, integral_zero]
        exact ⟨e3_int_test_mul (M k).1 gA hφT hφY, by simp,
          by rw [(M k).2.1 φ hφ hφc hφY, (hA k).2.2.1 φ hφ hφc (hφY.trans hYΩ)]⟩)
      (Metric.ball b ρ) Metric.isOpen_ball (Metric.nonempty_ball.2 hρ)
      (fun x hx => S.C.Y₀_sub_int (hbW hx).1)
      ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (ae_of_all _ fun x hx =>
        (M k).2.2.1 x (hbW hx).2))
  · intro k
    obtain ⟨b, ρ, hρ, hbW, hbz⟩ := (M k).2.2.2.2.2
    exact e3_equal_of_common_source (⟨S.C.Y₀, S.C.Y₀_open⟩ : Opens (E n))
      S.C.Y₀_conn hn S.L₁ (e3_admissible_mono S.adm₁ hY₀Ω) true _ _ (M k).2.2.2.1 (hzero _)
      (fun ψ hψ hψc hψY => by
        have hψT : Cross.TestFn (S.C.Ω : Set (E n)) ψ := ⟨hψ, hψc, hψY.trans hY₀Ω⟩
        simp only [ite_true, Pi.zero_apply, zero_mul, integral_zero]
        refine ⟨e3_int_test_mul (M k).2.2.2.1 gT hψT hψY, by simp, ?_⟩
        rw [(M k).2.2.2.2.1 ψ hψ hψc hψY, neg_eq_zero]
        refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
        simp only [Pi.zero_apply]
        by_cases hx : x ∈ tsupport ψ
        · have hs : ContDiff ℝ ∞ (fun y => (S.C.χ y : ℂ) * affFam k y) :=
            (Complex.ofRealCLM.contDiff.comp S.C.χ_smooth).mul (e3_affFam_smooth k)
          rw [e3_B_local S hB hs (e3_affFam_smooth k) (e3_chi_near S (hψY hx) _),
            (hA k).2.2.2 x]
          simp
        · simp [image_eq_zero_of_notMem_tsupport hx])
      (Metric.ball b ρ) Metric.isOpen_ball (Metric.nonempty_ball.2 hρ)
      (fun x hx => (hbW hx).1)
      ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (ae_of_all _ fun x hx => hbz x hx))

end LocalCalderon.Thm21.Geom
