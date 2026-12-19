module

public import Proof.LocalCalderon.CollarD4IdxCS
public import Proof.LocalCalderon.CollarD4IdxVar
public import Proof.LocalCalderon.CollarBGUFlow
import Proof.LocalCalderon.CollarBGURegularity
import Mathlib

/-! # D4 index bound: curve tools

Uniqueness of geodesics in the unit ball, a first-exit bound, slices of two-parameter maps,
constancy of inner products of parallel fields, and the second derivative of a function along
a curve whose two components start along geodesics. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology Metric LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
open scoped ContDiff NNReal
variable {n : ℕ}

/-- Two functions that agree on `[0,1]` and are differentiable at a point of `[0,1]` have the
same derivative there. -/
theorem deriv_eq_of_eqOn_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (heq : EqOn f g (Icc 0 1)) : deriv f t = deriv g t := by
  have h1 : HasDerivWithinAt g (deriv f t) (Icc 0 1) t :=
    hf.hasDerivAt.hasDerivWithinAt.congr_of_mem (fun s hs => (heq hs).symm) ht
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1 hg.hasDerivAt.hasDerivWithinAt

/-- The geodesic equation as a first-order system along a `C²` geodesic. -/
theorem geod_hasDerivAt (k : MetricField n) {c : ℝ → E n} {t : ℝ} (h2 : ContDiffAt ℝ 2 c t)
    (hg : deriv (deriv c) t + chr k (c t) (deriv c t) (deriv c t) = 0) :
    HasDerivAt (fun s => (c s, deriv c s)) (BG.scaledSpray k 1 (c t, deriv c t)) t := by
  have hd1 : HasDerivAt c (deriv c t) t := (h2.differentiableAt (by norm_num)).hasDerivAt
  have hd2 : DifferentiableAt ℝ (deriv c) t := by
    have := h2.fderiv_right (m := 1) (by norm_num)
    exact (this.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have := hd1.prodMk hd2.hasDerivAt
  convert this using 1
  simp only [BG.scaledSpray, one_smul]
  rw [eq_neg_of_add_eq_zero_left hg]

/-- **Uniqueness of geodesics** in the ball `‖x‖ ≤ 3/4` of a metric smooth on the unit ball. -/
theorem geod_unique (k : MetricField n)
    (hs : ∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1))
    (hn : ∀ x ∈ ball (0 : E n) 1, (k x).det ≠ 0) {c₁ c₂ : ℝ → E n}
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c₁ t ∧
      deriv (deriv c₁) t + chr k (c₁ t) (deriv c₁ t) (deriv c₁ t) = 0 ∧
      c₁ t ∈ closedBall 0 (3 / 4))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c₂ t ∧
      deriv (deriv c₂) t + chr k (c₂ t) (deriv c₂ t) (deriv c₂ t) = 0 ∧
      c₂ t ∈ closedBall 0 (3 / 4))
    (h0 : c₁ 0 = c₂ 0) (hd : deriv c₁ 0 = deriv c₂ 0) : EqOn c₁ c₂ (Icc 0 1) := by
  have hder : ∀ c : ℝ → E n, (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c t ∧
      deriv (deriv c) t + chr k (c t) (deriv c t) (deriv c t) = 0 ∧
      c t ∈ closedBall 0 (3 / 4)) → ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => (c s, deriv c s)) (BG.scaledSpray k 1 (c t, deriv c t)) t :=
    fun c hc t ht => geod_hasDerivAt k (hc t ht).1 (hc t ht).2.1
  have hbd : ∀ c : ℝ → E n, (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c t ∧
      deriv (deriv c) t + chr k (c t) (deriv c t) (deriv c t) = 0 ∧
      c t ∈ closedBall 0 (3 / 4)) → ∃ R, ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv c t‖ ≤ R := by
    intro c hc
    have hcont : ContinuousOn (deriv c) (Icc 0 1) := fun t ht =>
      (hder c hc t ht).continuousAt.snd.continuousWithinAt
    exact isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨R₁, hR₁⟩ := hbd c₁ h₁
  obtain ⟨R₂, hR₂⟩ := hbd c₂ h₂
  set K := closedBall (0 : E n) (3 / 4) ×ˢ closedBall (0 : E n) (max R₁ R₂) with hK
  have hKs : ContDiffOn ℝ ∞ (BG.scaledSpray k 1) K :=
    (BG.scaled_spray_contDiffOn k 1 hs hn).mono
      (fun z hz => ⟨closedBall_subset_ball (by norm_num) hz.1, trivial⟩)
  obtain ⟨L, hL⟩ := hKs.exists_lipschitzOnWith (by simp)
    ((convex_closedBall _ _).prod (convex_closedBall _ _))
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hmem₁ : ∀ t ∈ Icc (0 : ℝ) 1, (c₁ t, deriv c₁ t) ∈ K := fun t ht =>
    ⟨(h₁ t ht).2.2, mem_closedBall_zero_iff.mpr ((hR₁ t ht).trans (le_max_left _ _))⟩
  have hmem₂ : ∀ t ∈ Icc (0 : ℝ) 1, (c₂ t, deriv c₂ t) ∈ K := fun t ht =>
    ⟨(h₂ t ht).2.2, mem_closedBall_zero_iff.mpr ((hR₂ t ht).trans (le_max_right _ _))⟩
  have hU := ODE_solution_unique_of_mem_Icc_right (v := fun _ => BG.scaledSpray k 1)
    (s := fun _ => K) (K := L) (f := fun s => (c₁ s, deriv c₁ s))
    (g := fun s => (c₂ s, deriv c₂ s)) (a := 0) (b := 1)
    (fun _ _ => hL)
    (fun t ht => (hder c₁ h₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder c₁ h₁ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hmem₁ t (Ico_subset_Icc_self ht))
    (fun t ht => (hder c₂ h₂ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder c₂ h₂ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hmem₂ t (Ico_subset_Icc_self ht))
    (by simp only [h0, hd])
  exact fun t ht => congrArg Prod.fst (hU ht)

/-- **First exit.**  A curve from the origin whose speed is at most `M < 1` while it is in the
unit ball stays in the ball, with `‖c t‖ ≤ M t`. -/
theorem exit_bound {c : ℝ → E n} {M : ℝ} (hM0 : 0 ≤ M) (hM : M < 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ c t) (h0 : c 0 = 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ball (0 : E n) 1 → ‖deriv c t‖ ≤ M) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ ≤ M * t := by
  have hmvt : ∀ τ ∈ Icc (0 : ℝ) 1, (∀ u ∈ Ico (0 : ℝ) τ, c u ∈ ball (0 : E n) 1) →
      ∀ t ∈ Icc (0 : ℝ) τ, ‖c t‖ ≤ M * t := by
    intro τ hτ hin t ht
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := c) (f' := deriv c) (C := M)
      (a := 0) (b := τ)
      (fun x hx => (hd x ⟨hx.1, hx.2.trans hτ.2⟩).hasDerivAt.hasDerivWithinAt)
      (fun x hx => hb x ⟨hx.1, hx.2.le.trans hτ.2⟩ (hin x hx)) t ht
    simpa [h0] using this
  have hall : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ball (0 : E n) 1 := by
    by_contra hcon
    push Not at hcon
    set A := Icc (0 : ℝ) 1 ∩ c ⁻¹' (ball (0 : E n) 1)ᶜ with hA
    have hAne : A.Nonempty := by
      obtain ⟨t, ht, h⟩ := hcon
      exact ⟨t, ht, h⟩
    have hcont : ContinuousOn c (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
    have hAcl : IsClosed A :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_ball.isClosed_compl
    have hbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
    have hτA : sInf A ∈ A := hAcl.csInf_mem hAne hbdd
    have hin : ∀ u ∈ Ico (0 : ℝ) (sInf A), c u ∈ ball (0 : E n) 1 := by
      intro u hu
      by_contra h
      have hu' : u ∈ A := ⟨⟨hu.1, hu.2.le.trans hτA.1.2⟩, h⟩
      exact absurd (csInf_le hbdd hu') (not_le.mpr hu.2)
    have h1 := hmvt (sInf A) hτA.1 hin (sInf A) ⟨hτA.1.1, le_rfl⟩
    have h2 : 1 ≤ ‖c (sInf A)‖ := by
      have := hτA.2
      simp only [mem_compl_iff, mem_preimage, mem_ball_zero_iff, not_lt] at this
      exact this
    have h3 : M * sInf A ≤ M := mul_le_of_le_one_right hM0 hτA.1.2
    linarith
  exact hmvt 1 ⟨zero_le_one, le_rfl⟩ (fun u hu => hall u ⟨hu.1, hu.2.le⟩)

/-- The `t`-partial derivative of a two-parameter map is the derivative of its slice. -/
theorem pt_slice {F : ℝ × ℝ → E n} {e t : ℝ} (hF : DifferentiableAt ℝ F (e, t)) :
    pt F (e, t) = deriv (fun s => F (e, s)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((e, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t e).prodMk (hasDerivAt_id t)
  exact (hF.hasFDerivAt.comp_hasDerivAt t h1).deriv.symm

/-- The `e`-partial derivative of a two-parameter map is the derivative of its slice. -/
theorem pe_slice {F : ℝ × ℝ → E n} {e t : ℝ} (hF : DifferentiableAt ℝ F (e, t)) :
    pe F (e, t) = deriv (fun s => F (s, t)) e := by
  have h1 : HasDerivAt (fun s : ℝ => ((s, t) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) e :=
    (hasDerivAt_id e).prodMk (hasDerivAt_const e t)
  exact (hF.hasFDerivAt.comp_hasDerivAt e h1).deriv.symm

/-- The slice of `pt F` is the derivative of the slice of `F`. -/
theorem pt_slice_fun {F : ℝ × ℝ → E n} (hF : Differentiable ℝ F) (e : ℝ) :
    (fun s => pt F (e, s)) = deriv (fun s => F (e, s)) :=
  funext fun s => pt_slice (hF (e, s))

/-- The slice of `pe F` is the derivative of the slice of `F`. -/
theorem pe_slice_fun {F : ℝ × ℝ → E n} (hF : Differentiable ℝ F) (t : ℝ) :
    (fun s => pe F (s, t)) = deriv (fun s => F (s, t)) :=
  funext fun s => pe_slice (hF (s, t))

namespace CurveOK
variable {G : MetricField n} {c : ℝ → E n} (hc : CurveOK G c)
include hc

/-- Parallel fields have constant inner products. -/
theorem par_gIn_const {A W : ℝ → E n} (hA : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ A t)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ W t)
    (hA0 : ∀ t ∈ Icc (0 : ℝ) 1, cd G c A t = 0) (hW0 : ∀ t ∈ Icc (0 : ℝ) 1, cd G c W t = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    gIn G (c t) (A t) (W t) = gIn G (c 0) (A 0) (W 0) := by
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => gIn G (c r) (A r) (W r)) 0 s := by
    intro s hs
    have := hc.hasDerivAt_gIn hs (hA s hs) (hW s hs)
    rwa [hA0 s hs, hW0 s hs, show ∀ v : E n, gIn G (c s) (0 : E n) v = 0 from fun v => by
      simp [gIn, gInner], show ∀ v : E n, gIn G (c s) v (0 : E n) = 0 from fun v => by
      simp [gIn, gInner], add_zero] at this
  have hcont : ContinuousOn (fun r => gIn G (c r) (A r) (W r)) (Icc 0 1) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht

end CurveOK

/-- `prodHess` as the second derivative of `f` along a `C²` curve of pairs whose components
start along geodesics. -/
theorem deriv2_eq_prodHess (g₁ g₂ : MetricField n) {f : P n → ℝ} {p : P n}
    (hf : ContDiffAt ℝ 2 f p) {σ : ℝ → P n} (hσ : ContDiff ℝ 2 σ) (h0 : σ 0 = p) (U V : E n)
    (h1 : deriv σ 0 = (U, V)) (h2 : deriv (deriv σ) 0 = (-chr g₁ p.1 U U, -chr g₂ p.2 V V)) :
    deriv (deriv (fun e => f (σ e))) 0 = prodHess g₁ g₂ f p U V := by
  have hσt : Tendsto σ (𝓝 0) (𝓝 p) := h0 ▸ hσ.continuous.tendsto 0
  have hev : ∀ᶠ e in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (σ e) :=
    hσt.eventually (hf.eventually (by simp))
  have hσd : ∀ e, DifferentiableAt ℝ σ e := fun e => hσ.differentiable (by norm_num) e
  set ψ : ℝ → ℝ := fun e => fderiv ℝ f (σ e) (deriv σ e) with hψ
  have hd1 : deriv (fun e => f (σ e)) =ᶠ[𝓝 0] ψ := by
    filter_upwards [hev] with e he
    have hdf : DifferentiableAt ℝ f (σ e) := he.differentiableAt (by norm_num)
    rw [show (fun e => f (σ e)) = f ∘ σ from rfl]
    exact fderiv_comp_deriv e hdf (hσd e)
  rw [hd1.deriv_eq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd' : DifferentiableAt ℝ (fderiv ℝ f) (σ 0) := h0 ▸ hfd
  have hdσ : DifferentiableAt ℝ (deriv σ) 0 := by
    have := (hσ.fderiv_right (m := 1) (by norm_num)).contDiffAt (x := 0)
    exact (this.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hA : HasDerivAt (fun e => fderiv ℝ f (σ e))
      (fderiv ℝ (fderiv ℝ f) (σ 0) (deriv σ 0)) 0 :=
    hfd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hσd 0).hasDerivAt
  have hψd := hA.clm_apply hdσ.hasDerivAt
  rw [hψd.deriv]
  have e3 : fderiv ℝ (fun q => fderiv ℝ f q (U, V)) p (U, V) =
      fderiv ℝ (fderiv ℝ f) p (U, V) (U, V) := by
    have := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (U, V) p)).fderiv
    rw [this]
    simp
  rw [h0, h1, h2, prodHess, e3, ← Prod.neg_mk, map_neg]
  ring

end LocalCalderon.Thm21.Geom.Idx
