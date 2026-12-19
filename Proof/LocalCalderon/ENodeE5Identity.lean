module
public import Proof.LocalCalderon.ENodeE5R1Identity
public import Proof.LocalCalderon.ENodeE5R2Identity
import Proof.LocalCalderon.ENodeE3MassE
import Proof.LocalCalderon.ENodeGlue
import Proof.LocalCalderon.ENodeGlueMetric
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

private theorem local_derivatives {f g : E n → ℂ} {x : E n} (h : f =ᶠ[𝓝 x] g) :
    (∀ i, d1 f i x = d1 g i x) ∧ ∀ i k, d2 f i k x = d2 g i k x := by
  refine ⟨fun i => ?_, fun i k => ?_⟩
  · simp only [d1, h.fderiv_eq]
  · have he : (fun z => fderiv ℝ f z (axis k)) =ᶠ[𝓝 x] fun z => fderiv ℝ g z (axis k) :=
      (h.fderiv (𝕜 := ℝ)).mono fun z hz => congrArg (fun L : E n →L[ℝ] ℂ => L (axis k)) hz
    simp only [d2, he.fderiv_eq]

theorem tests_identity (hn : 2 ≤ n) (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (hE : S.Errors θ₀ m s Cc H R₁ R₂) (hI : S.Inner θ₀ m s H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0)
    {F φ : E n → ℂ} (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφY : tsupport φ ⊆ S.C.Y₀)
    {l : ℕ} (hl : l ≤ 1) {q : ℕ} {Cf : ℝ} {Vf Uf : Fin q → E n → ℂ}
    (hV : S.C.JetFamily l Cf Vf) (hU : S.C.JetFamily l Cf Uf)
    (hbr : (∀ k, ContDiffOn ℝ ∞ (Uf k) S.C.Ω) ∨ ∃ b0 : E n → ℂ, ∀ f y, S.B f y = b0 y * f y)
    (T Sop : (E n → ℂ) → E n → ℂ) (hT : LocOp l T) (hSop : LocOp l Sop)
    (hmom₁ : ∀ k, (fun y => mom1 R₁ (Vf k) y + Sop (Vf k) y)
      =ᵐ[volume.restrict (interior S.C.Y)] 0)
    (hmom₂ : ∀ k, (fun x => S.mom2 θ₀ m s R₂ (Uf k) x - T (Uf k) x) =ᵐ[volume.restrict S.C.Y₀] 0)
    (g : E n → ℂ) (hga : g =ᵐ[volume] S.L₁.appT φ) (hg0 : ∀ x ∉ tsupport φ, g x = 0)
    (hg : MemLp g 2 volume)
    (c : E n → Fin q → ℂ) (hc : ∀ k, MemLp (fun x => g x * c x k) 2 volume)
    (hv : ∀ x ∈ tsupport φ, ∑ k, c x k * Uf k x = F x)
    (hd : ∀ x ∈ tsupport φ, l = 1 → fderiv ℝ (fun z => ∑ k, c x k * Uf k z) x = fderiv ℝ F x)
    {Ba : ℝ} (hBa : ∀ᵐ y ∂volume, ‖S.L₂.app (fun z => (S.C.χ z : ℂ) * F z) y‖ ≤ Ba) :
    S.Epair T Sop F φ =
      (∫ y, (mom1 R₁ φ y + Sop φ y) * S.L₂.app (fun z => (S.C.χ z : ℂ) * F z) y) -
      (∫ p, R₂ p * remTest S.C g F Uf c p) + ∫ p, S.G p * tailTest S θ₀ m s g F Uf c p := by
  let f := fun y => (S.C.χ y : ℂ) * F y
  let a := S.L₂.app f
  let b := S.L₁.appT φ
  have hf : ContDiff ℝ ∞ f := e3_chiu_smooth S hF.contDiffOn
  obtain ⟨_, hfcomp, hfχ⟩ := e3_chiu S hF.continuous.continuousOn
  have hfY : tsupport f ⊆ interior S.C.Y := hfχ.trans S.C.χ_supp
  have hfΩ : tsupport f ⊆ S.C.Ω := fun x hx => S.C.Y_sub_Ω (interior_subset (hfY hx))
  have hφΩ : tsupport φ ⊆ S.C.Ω := fun x hx =>
    S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int (hφY hx)))
  have hfgood := Cross.goodOp_app S.adm₂ S.C.Ω.isOpen
  have hfTest : Cross.TestFn (S.C.Ω : Set (E n)) f := ⟨hf, hfcomp, hfΩ⟩
  have hR1 := (r1_identity S θ₀ m s Cc H R₁ R₂ hE hsmall hfcomp hfY (hfgood.meas f hfTest)
    hBa (hfgood.zero f hfTest) hl hV Sop hSop hmom₁ hφ).2
  have hR2 := r2_identity hn S θ₀ m s Cc H R₁ R₂ hE hsmall hcut hB hF hl hU hbr
    (tsupport φ) hφc.measurableSet hφY g hg0 hg c hc hv hd T hT hmom₂
  have hIto := e3_mom2_pair hn S θ₀ m s Cc H R₁ R₂ hE hsmall hcut hB F
    hF.continuous.continuousOn (.inl hF.contDiffOn) φ hφ hφc hφY
  have hIm := hI.1 φ f hφ hφc hφΩ hf hfcomp hfY
  simp only [Setting.R2pair, e3_inY_beta S hB θ₀ m s hcut hf hfY] at hIm
  rw [← hIto] at hIm
  have hRdata := integrable_mom2_pair hn S θ₀ m s Cc H R₁ R₂ hE hsmall hcut hB F
    hF.continuous.continuousOn (.inl hF.contDiffOn) (tsupport φ) hφY g hg.aestronglyMeasurable hg0 hg
  have hR2e := hR2.2
  simp_rw [mul_sub] at hR2e
  rw [integral_sub hRdata.2.2.1 hR2.1] at hR2e
  have hcongr₁ : (∫ x, g x * S.mom2 θ₀ m s R₂ F x) =
      ∫ x, S.mom2 θ₀ m s R₂ F x * S.L₁.appT φ x := by
    apply integral_congr_ae
    filter_upwards [hga] with x hx
    rw [hx, mul_comm]
  have hcongr₂ : (∫ x, g x * T F x) = ∫ x, T F x * S.L₁.appT φ x := by
    apply integral_congr_ae
    filter_upwards [hga] with x hx
    rw [hx, mul_comm]
  rw [hcongr₁, hcongr₂] at hR2e
  have hloc (x : E n) (hx : x ∈ tsupport φ) : f =ᶠ[𝓝 x] F := by
    have hxx : S.C.ed x x < ENNReal.ofReal (2 * S.C.R) := by
      rw [S.C.enode_ed_self (hφΩ hx)]; exact ENNReal.ofReal_pos.2 (by have := S.C.R_pos; positivity)
    filter_upwards [χ_eventually_one S.C (hφY hx) hxx] with y hy
    simp [f, hy]
  have hb' : (∫ x, φ x * S.B f x) = ∫ x, S.B F x * φ x := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · have he := hloc x hx
      obtain ⟨h1, h2⟩ := local_derivatives he
      rw [hB.1 _ hf, hB.1 _ hF, he.eq_of_nhds]
      simp_rw [h1, h2, mul_comm (φ x)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have ha' : (∫ x, Sop φ x * S.L₂.app f x) = ∫ x, S.L₂.app F x * Sop φ x := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · have he := hloc x hx
      obtain ⟨h1, h2⟩ := local_derivatives he
      have he1 := he.fderiv (𝕜 := ℝ)
      simp only [Op.app, Op.jet, he.eq_of_nhds, he1.eq_of_nhds, he1.fderiv_eq]
      rw [mul_comm]
    · simp [locOp_zero_off hSop hx]
  rw [hb'] at hIm
  rw [ha'] at hR1
  unfold Setting.Epair
  linear_combination hIm - hR1 - hR2e

end LocalCalderon.Thm21.Geom.E5
