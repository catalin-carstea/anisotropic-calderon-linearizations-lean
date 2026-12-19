module

public import Proof.LocalCalderon.CollarD4IdxPar
public import Proof.LocalCalderon.CollarD4IdxAlg
import Mathlib

/-! # D4 index bound: covariant calculus along a curve and the Cauchy-Schwarz lemma -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology MeasureTheory LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
open scoped ContDiff
variable {n : ℕ}

/-- Covariant derivative along `c`. -/
def cd (G : MetricField n) (c V : ℝ → E n) (t : ℝ) : E n :=
  deriv V t + chr G (c t) (deriv c t) (V t)

/-- Regularity of a curve for the covariant calculus on `[0,1]`. -/
structure CurveOK (G : MetricField n) (c : ℝ → E n) : Prop where
  diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ c t
  metric : ∀ t ∈ Icc (0 : ℝ) 1, (∀ a b, ContDiffAt ℝ 2 (fun z => G z a b) (c t)) ∧
    (G (c t)).det ≠ 0 ∧ ∀ᶠ z in 𝓝 (c t), (G z).transpose = G z
  nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : E n, 0 ≤ gIn G (c t) v v
  cont : ∀ W : E n, ContinuousOn (fun t => chr G (c t) (deriv c t) W) (Icc 0 1)

namespace CurveOK
variable {G : MetricField n} {c : ℝ → E n} (hc : CurveOK G c)
include hc

theorem hasDerivAt_gIn {V W : ℝ → E n} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hV : DifferentiableAt ℝ V t) (hW : DifferentiableAt ℝ W t) :
    HasDerivAt (fun s => gIn G (c s) (V s) (W s))
      (gIn G (c t) (cd G c V t) (W t) + gIn G (c t) (V t) (cd G c W t)) t := by
  have hG : ∀ a b, DifferentiableAt ℝ (fun w => G w a b) (c t) := fun a b =>
    ((hc.metric t ht).1 a b).differentiableAt (by norm_num)
  have hd := differentiableAt_gIn_comp G hG (hc.diff t ht) hV hW
  have h1 := hd.hasDerivAt
  have h2 := fderiv_gIn_comp G hG (hc.diff t ht) hV hW 1
  rw [cc_fderiv_gIn G (c t) hG _ _ _,
    cc_metric_compat G (c t) (hc.metric t ht).2.1 (hc.metric t ht).2.2] at h2
  have hfd : ∀ f : ℝ → E n, fderiv ℝ f t 1 = deriv f t := fun f => rfl
  have hfd' : ∀ f : ℝ → ℝ, fderiv ℝ f t 1 = deriv f t := fun f => rfl
  simp only [hfd, hfd'] at h2
  convert h1 using 1
  rw [h2]
  unfold cd
  rw [cc_gIn_add_left, cc_gIn_add_right]
  ring

theorem continuousOn_gIn {U V : ℝ → E n} (hU : ContinuousOn U (Icc 0 1))
    (hV : ContinuousOn V (Icc 0 1)) :
    ContinuousOn (fun s => gIn G (c s) (U s) (V s)) (Icc 0 1) := by
  have hG : ∀ a b, ContinuousOn (fun s => G (c s) a b) (Icc 0 1) := fun a b t ht =>
    ((((hc.metric t ht).1 a b).continuousAt).comp (hc.diff t ht).continuousAt).continuousWithinAt
  have hU' : ∀ i, ContinuousOn (fun s => U s i) (Icc 0 1) := fun i =>
    (EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous.comp_continuousOn hU
  have hV' : ∀ i, ContinuousOn (fun s => V s i) (Icc 0 1) := fun i =>
    (EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous.comp_continuousOn hV
  simp only [gIn_eq_sum]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((hG i j).mul (hU' i)).mul (hV' j)


theorem norm_par {Z : ℝ → E n} (hZ : ContDiff ℝ 1 Z) (hZ0 : ∀ t ∈ Icc (0 : ℝ) 1, cd G c Z t = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    gIn G (c t) (Z t) (Z t) = gIn G (c 0) (Z 0) (Z 0) := by
  have hZd : ∀ s, DifferentiableAt ℝ Z s := fun s => hZ.differentiable (by simp) s
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => gIn G (c r) (Z r) (Z r)) 0 s := by
    intro s hs
    have := hc.hasDerivAt_gIn hs (hZd s) (hZd s)
    rwa [hZ0 s hs, show ∀ v : E n, gIn G (c s) (0 : E n) v = 0 from fun v => by
      simp [gIn, gInner], show ∀ v : E n, gIn G (c s) v (0 : E n) = 0 from fun v => by
      simp [gIn, gInner], add_zero] at this
  have hcont : ContinuousOn (fun r => gIn G (c r) (Z r) (Z r)) (Icc 0 1) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) t ht

theorem am_gm (hsym : ∀ t ∈ Icc (0 : ℝ) 1, (G (c t)).transpose = G (c t)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (u z : E n) {l : ℝ} (hl : 0 < l) :
    |gIn G (c t) u z| ≤ l / 2 * gIn G (c t) u u + gIn G (c t) z z / (2 * l) := by
  have h1 := hc.nonneg t ht (l • u - z)
  have h2 := hc.nonneg t ht (l • u + z)
  have hs := cc_gIn_symm G (c t) (hsym t ht)
  simp only [cc_gIn_sub_left, cc_gIn_sub_right, cc_gIn_add_left, cc_gIn_add_right,
    cc_gIn_smul_left, cc_gIn_smul_right] at h1 h2
  rw [hs z u] at h1 h2
  set a := gIn G (c t) u u
  set b := gIn G (c t) u z
  set d := gIn G (c t) z z
  have k1 : 0 ≤ l * l * a - 2 * l * b + d := by nlinarith [h1]
  have k2 : 0 ≤ l * l * a + 2 * l * b + d := by nlinarith [h2]
  have e : l / 2 * a + d / (2 * l) = (l * l * a + d) / (2 * l) := by field_simp
  rw [e, abs_le, neg_div', div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> nlinarith


theorem key_ineq (hsym : ∀ t ∈ Icc (0 : ℝ) 1, (G (c t)).transpose = G (c t))
    {U Z : ℝ → E n} (hE : ContDiff ℝ 1 U) (hDE : ContinuousOn (cd G c U) (Icc 0 1))
    (hZ : ContDiff ℝ 1 Z) (hZ0 : ∀ t ∈ Icc (0 : ℝ) 1, cd G c Z t = 0)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) {l : ℝ} (hl : 0 < l) :
    |gIn G (c b) (U b) (Z b) - gIn G (c a) (U a) (Z a)| ≤
      l / 2 * (∫ t in a..b, gIn G (c t) (cd G c U t) (cd G c U t)) +
        (b - a) * gIn G (c b) (Z b) (Z b) / (2 * l) := by
  have hEd : ∀ s, DifferentiableAt ℝ U s := fun s => hE.differentiable (by simp) s
  have hZd : ∀ s, DifferentiableAt ℝ Z s := fun s => hZ.differentiable (by simp) s
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  have hN : ∀ t ∈ Icc (0 : ℝ) 1, gIn G (c t) (Z t) (Z t) = gIn G (c b) (Z b) (Z b) := fun t ht =>
    (hc.norm_par hZ hZ0 ht).trans (hc.norm_par hZ hZ0 hb).symm
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s => gIn G (c s) (U s) (Z s))
      (gIn G (c t) (cd G c U t) (Z t)) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have := hc.hasDerivAt_gIn (hsub ht) (hEd t) (hZd t)
    rwa [hZ0 t (hsub ht), show gIn G (c t) (U t) (0 : E n) = 0 by simp [gIn, gInner], add_zero] at this
  have hZc : ContinuousOn Z (Icc 0 1) := hZ.continuous.continuousOn
  have hg'c : ContinuousOn (fun t => gIn G (c t) (cd G c U t) (Z t)) (Icc 0 1) :=
    hc.continuousOn_gIn hDE hZc
  have hIc : ContinuousOn (fun t => gIn G (c t) (cd G c U t) (cd G c U t)) (Icc 0 1) :=
    hc.continuousOn_gIn hDE hDE
  have hint1 : IntervalIntegrable (fun t => gIn G (c t) (cd G c U t) (Z t)) volume a b :=
    (hg'c.mono hsub).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun t => gIn G (c t) (cd G c U t) (cd G c U t)) volume a b :=
    (hIc.mono hsub).intervalIntegrable_of_Icc hab
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1
  set Nb := gIn G (c b) (Z b) (Z b)
  have hψ : (∫ t in a..b, (l / 2 * gIn G (c t) (cd G c U t) (cd G c U t) + Nb / (2 * l))) =
      l / 2 * (∫ t in a..b, gIn G (c t) (cd G c U t) (cd G c U t)) + (b - a) * Nb / (2 * l) := by
    have h3 := intervalIntegral.integral_const_mul (a := a) (b := b) (μ := volume) (l / 2)
      (fun t => gIn G (c t) (cd G c U t) (cd G c U t))
    have h4 := intervalIntegral.integral_add (hint2.const_mul (l / 2))
      (intervalIntegrable_const (c := Nb / (2 * l)) (μ := volume) (a := a) (b := b))
    rw [h4, h3, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hψi : IntervalIntegrable (fun t => l / 2 * gIn G (c t) (cd G c U t) (cd G c U t) + Nb / (2 * l))
      volume a b := (hint2.const_mul _).add intervalIntegrable_const
  have hpt : ∀ t ∈ Icc a b, |gIn G (c t) (cd G c U t) (Z t)| ≤
      l / 2 * gIn G (c t) (cd G c U t) (cd G c U t) + Nb / (2 * l) := by
    intro t ht
    have := hc.am_gm hsym (hsub ht) (cd G c U t) (Z t) hl
    rwa [hN t (hsub ht)] at this
  rw [← hψ, ← hFTC, abs_le]
  constructor
  · have := intervalIntegral.integral_mono_on hab (hint1.neg) hψi
      (fun t ht => by have := (abs_le.mp (hpt t ht)).1; show -_ ≤ _; linarith)
    simp only [Pi.neg_apply] at this
    rw [intervalIntegral.integral_neg] at this
    linarith
  · exact intervalIntegral.integral_mono_on hab hint1 hψi (fun t ht => (abs_le.mp (hpt t ht)).2)


theorem cs_left (hsym : ∀ t ∈ Icc (0 : ℝ) 1, (G (c t)).transpose = G (c t))
    {U : ℝ → E n} (hU : ContDiff ℝ 1 U) (hDU : ContinuousOn (cd G c U) (Icc 0 1))
    (hU0 : U 0 = 0) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    gIn G (c b) (U b) (U b) ≤ b * ∫ t in (0 : ℝ)..b, gIn G (c t) (cd G c U t) (cd G c U t) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases hb.1.eq_or_lt with hb0 | hbpos
  · subst hb0; simp [hU0, gIn, gInner]
  obtain ⟨Z, hZ, hZp, hZb⟩ := exists_parallel G c hb hc.cont (U b)
  have hZ0 : ∀ t ∈ Icc (0 : ℝ) 1, cd G c Z t = 0 := hZp
  have key := hc.key_ineq hsym hU hDU hZ hZ0 h0 hb hb.1 hbpos
  rw [hZb, hU0, show gIn G (c 0) (0 : E n) (Z 0) = 0 by simp [gIn, gInner]] at key
  set I := ∫ t in (0 : ℝ)..b, gIn G (c t) (cd G c U t) (cd G c U t)
  set N := gIn G (c b) (U b) (U b)
  have hN := (abs_le.mp key).2
  have : b / 2 * I + (b - 0) * N / (2 * b) = b / 2 * I + N / 2 := by field_simp; ring
  linarith

theorem cs_right (hsym : ∀ t ∈ Icc (0 : ℝ) 1, (G (c t)).transpose = G (c t))
    {U : ℝ → E n} (hU : ContDiff ℝ 1 U) (hDU : ContinuousOn (cd G c U) (Icc 0 1))
    (hU1 : U 1 = 0) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    gIn G (c a) (U a) (U a) ≤ (1 - a) * ∫ t in a..1, gIn G (c t) (cd G c U t) (cd G c U t) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases ha.2.eq_or_lt with ha1 | hapos
  · subst ha1; simp [hU1, gIn, gInner]
  obtain ⟨Z, hZ, hZp, hZa⟩ := exists_parallel G c ha hc.cont (U a)
  have hZ0 : ∀ t ∈ Icc (0 : ℝ) 1, cd G c Z t = 0 := hZp
  have hl : 0 < 1 - a := by linarith
  have key := hc.key_ineq hsym hU hDU hZ hZ0 ha h1 ha.2 hl
  have hN1 : gIn G (c 1) (Z 1) (Z 1) = gIn G (c a) (U a) (U a) := by
    rw [hc.norm_par hZ hZ0 h1, ← hc.norm_par hZ hZ0 ha, hZa]
  rw [hZa, hU1, hN1, show gIn G (c 1) (0 : E n) (Z 1) = 0 by simp [gIn, gInner]] at key
  set I := ∫ t in a..1, gIn G (c t) (cd G c U t) (cd G c U t)
  set N := gIn G (c a) (U a) (U a)
  have hN := (abs_le.mp key).1
  have : (1 - a) / 2 * I + (1 - a) * N / (2 * (1 - a)) = (1 - a) / 2 * I + N / 2 := by
    field_simp
  linarith

end CurveOK

end LocalCalderon.Thm21.Geom.Idx
