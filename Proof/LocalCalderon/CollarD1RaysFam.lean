module

public import Proof.LocalCalderon.CollarD1Rays
public import Proof.LocalCalderon.CollarD1Core
import Mathlib

/-! # D1 construction, group G3 for the dilated convexified family

For `g = e^{-2ε x_v} g₁(λx)` and `W = {ρ(λx) < 0}`, the function
`G = 1 - exp(-(M/λ) ρ(λx))` with `M = 2ε/a` has nonpositive `g`-Hessian on any fixed ball once `λ`
is small, because at `λ = 0` the relevant quadratic form is `-aε|v|²`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology Metric
open scoped ContDiff Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

/-- The convexified dilated metric `e^{-2ε x_v} g₁(λx)`. -/
def glam (g₁ : MetricField n) (vn : Fin n) (ε lam : ℝ) : MetricField n :=
  fun z => Real.exp (-2 * (ε * z vn)) • g₁ (lam • z)

theorem glam_apply (g₁ : MetricField n) (vn : Fin n) (ε lam : ℝ) (z : E n) (i j : Fin n) :
    glam g₁ vn ε lam z i j = Real.exp (-2 * (ε * z vn)) * g₁ (lam • z) i j := by
  simp [glam]

/-- Joint entries of the family, as functions of `(x, λ)`. -/
def gJ (g₁ : MetricField n) (vn : Fin n) (ε : ℝ) (i j : Fin n) : E n × ℝ → ℝ :=
  fun p => glam g₁ vn ε p.2 p.1 i j

/-- The domain `{(x, λ) | λx ∈ U}`. -/
def dilDom (U : Set (E n)) : Set (E n × ℝ) := {p | p.2 • p.1 ∈ U}

theorem isOpen_dilDom {U : Set (E n)} (hU : IsOpen U) : IsOpen (dilDom U) :=
  hU.preimage (continuous_snd.smul continuous_fst)

theorem contDiff_coord (vn : Fin n) : ContDiff ℝ ∞ (fun z : E n => z vn) :=
  (EuclideanSpace.proj vn : E n →L[ℝ] ℝ).contDiff

theorem contDiffOn_gJ {U : Set (E n)} {g₁ : MetricField n}
    (hg : ∀ i k, ContDiffOn ℝ ∞ (fun x => g₁ x i k) U) (vn : Fin n) (ε : ℝ) (i j : Fin n) :
    ContDiffOn ℝ ∞ (gJ g₁ vn ε i j) (dilDom U) := by
  have h1 : ContDiff ℝ ∞ (fun p : E n × ℝ => Real.exp (-2 * (ε * p.1 vn))) :=
    Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_const.mul ((contDiff_coord vn).comp contDiff_fst)))
  have h2 : ContDiffOn ℝ ∞ (fun p : E n × ℝ => g₁ (p.2 • p.1) i j) (dilDom U) :=
    (hg i j).comp (contDiff_snd.smul contDiff_fst).contDiffOn (fun p hp => hp)
  refine (h1.contDiffOn.mul h2).congr fun p _ => ?_
  simp [gJ, glam_apply]

theorem glam_det_ne {U : Set (E n)} {g₁ : MetricField n} (hP : ∀ x ∈ U, (g₁ x).PosDef)
    (vn : Fin n) (ε : ℝ) {p : E n × ℝ} (hp : p ∈ dilDom U) :
    (glam g₁ vn ε p.2 p.1).det ≠ 0 := by
  simp only [glam, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') (hP _ hp).det_pos.ne'

theorem continuousOn_christoffel_glam {U : Set (E n)} (hU : IsOpen U) {g₁ : MetricField n}
    (hg₁ : SmoothElliptic U g₁) (vn : Fin n) (ε : ℝ) (k i j : Fin n) :
    ContinuousOn (fun p : E n × ℝ => christoffel (glam g₁ vn ε p.2) p.1 k i j) (dilDom U) := by
  have hO := isOpen_dilDom hU
  have hs := contDiffOn_gJ hg₁.1 vn ε
  have hinv : ∀ k l, ContinuousOn (fun p : E n × ℝ => (glam g₁ vn ε p.2 p.1)⁻¹ k l)
      (dilDom U) := fun k l =>
    (contDiffOn_inv_entry (M := fun p : E n × ℝ => glam g₁ vn ε p.2 p.1) (k := ∞)
      (fun a b => hs a b) (fun p hp => glam_det_ne hg₁.2 vn ε hp) k l).continuousOn
  have hD : ∀ a b (w : E n), ContinuousOn
      (fun p : E n × ℝ => fderiv ℝ (gJ g₁ vn ε a b) p (w, 0)) (dilDom U) := fun a b w =>
    ((hs a b).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hd1 : ∀ a b c, ∀ p ∈ dilDom U,
      d1 (fun z => glam g₁ vn ε p.2 z a b) c p.1 = fderiv ℝ (gJ g₁ vn ε a b) p (axis c, 0) := by
    intro a b c p hp
    have hdiff : DifferentiableAt ℝ (gJ g₁ vn ε a b) (p.1, p.2) :=
      ((hs a b).contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
    exact fderiv_slice_apply (f := gJ g₁ vn ε a b) (x := p.1) (lam := p.2) hdiff (axis c)
  have : ContinuousOn (fun p : E n × ℝ => (1 / 2 : ℝ) * ∑ l, (glam g₁ vn ε p.2 p.1)⁻¹ k l *
      (fderiv ℝ (gJ g₁ vn ε j l) p (axis i, 0) + fderiv ℝ (gJ g₁ vn ε i l) p (axis j, 0) -
        fderiv ℝ (gJ g₁ vn ε i j) p (axis l, 0))) (dilDom U) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun l _ =>
      (hinv k l).mul (((hD _ _ _).add (hD _ _ _)).sub (hD _ _ _)))
  refine this.congr fun p hp => ?_
  simp only [christoffel, hd1 _ _ _ p hp]

/-- Christoffel symbols of the conformally flat metric `e^{-2ε x_v} I`. -/
theorem christoffel_conf (vn : Fin n) (ε : ℝ) (x : E n) (k i j : Fin n) :
    christoffel (fun z : E n => Real.exp (-2 * (ε * z vn)) • (1 : Matrix (Fin n) (Fin n) ℝ))
      x k i j =
      -ε * ((if j = k then 1 else 0) * (if i = vn then 1 else 0) +
        (if i = k then 1 else 0) * (if j = vn then 1 else 0) -
        (if i = j then 1 else 0) * (if k = vn then 1 else 0)) := by
  set φ : E n → ℝ := fun z => Real.exp (-2 * (ε * z vn)) with hφ
  have hL : HasFDerivAt (fun z : E n => -2 * (ε * z vn))
      ((-2 * ε) • (EuclideanSpace.proj vn : E n →L[ℝ] ℝ)) x := by
    have := ((EuclideanSpace.proj vn : E n →L[ℝ] ℝ).hasFDerivAt (x := x)).const_smul (-2 * ε)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp; ring
  have hφd : ∀ c, d1 φ c x = φ x * (-2 * ε * (if c = vn then 1 else 0)) := by
    intro c
    unfold d1
    rw [(hL.exp).fderiv]
    rcases eq_or_ne c vn with rfl | hc
    · simp [axis, hφ]
    · simp [axis, hφ, hc, Ne.symm hc]
  have hentry : ∀ a b c, d1 (fun z => (φ z • (1 : Matrix (Fin n) (Fin n) ℝ)) a b) c x =
      (if a = b then 1 else 0) * (φ x * (-2 * ε * (if c = vn then 1 else 0))) := by
    intro a b c
    have h : (fun z => (φ z • (1 : Matrix (Fin n) (Fin n) ℝ)) a b) =
        fun z => (if a = b then (1 : ℝ) else 0) * φ z := by
      funext z; simp [Matrix.one_apply, mul_comm]
    rw [h, ← hφd]
    unfold d1
    have hd : DifferentiableAt ℝ φ x := hL.exp.differentiableAt
    rw [fderiv_const_mul hd]
    split_ifs <;> simp
  have hφpos : 0 < φ x := Real.exp_pos _
  have hinv : (φ x • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (φ x)⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hφpos.ne', one_smul]
  show (1 / 2) * ∑ l, (φ x • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ k l *
    (d1 (fun z => (φ z • (1 : Matrix (Fin n) (Fin n) ℝ)) j l) i x +
      d1 (fun z => (φ z • (1 : Matrix (Fin n) (Fin n) ℝ)) i l) j x -
      d1 (fun z => (φ z • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) l x) = _
  simp only [hentry]
  simp only [hinv, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  have hne : φ x ≠ 0 := hφpos.ne'
  split_ifs <;> field_simp <;> ring

/-! ## The quadratic form controlling the Hessian -/

theorem contDiff_d1 {ρ : E n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (k : Fin n) :
    ContDiff ℝ ∞ (fun y => d1 ρ k y) :=
  (hρ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem continuous_d1 {ρ : E n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (k : Fin n) :
    Continuous (fun y => d1 ρ k y) :=
  (contDiff_d1 hρ k).continuous

theorem continuous_d2 {ρ : E n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (i j : Fin n) :
    Continuous (fun y => d2 ρ i j y) :=
  ((contDiff_d1 hρ j).continuous_fderiv (by simp)).clm_apply continuous_const

/-- `λ∂ᵢⱼρ(λx) - Γᵏᵢⱼ ∂ₖρ(λx) - M ∂ᵢρ(λx) ∂ⱼρ(λx)`, as a function of `p = (x, λ)`. -/
def qF (ρ : E n → ℝ) (g₁ : MetricField n) (vn : Fin n) (ε M : ℝ) (p : E n × ℝ) (i j : Fin n) :
    ℝ :=
  p.2 * d2 ρ i j (p.2 • p.1) -
    ∑ k, christoffel (glam g₁ vn ε p.2) p.1 k i j * d1 ρ k (p.2 • p.1) -
    M * (d1 ρ i (p.2 • p.1) * d1 ρ j (p.2 • p.1))

theorem continuousOn_qF {U : Set (E n)} (hU : IsOpen U) {g₁ : MetricField n}
    (hg₁ : SmoothElliptic U g₁) {ρ : E n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (vn : Fin n) (ε M : ℝ)
    (i j : Fin n) : ContinuousOn (fun p => qF ρ g₁ vn ε M p i j) (dilDom U) := by
  have hm : Continuous (fun p : E n × ℝ => p.2 • p.1) := continuous_snd.smul continuous_fst
  unfold qF
  refine ((continuous_snd.mul ((continuous_d2 hρ i j).comp hm)).continuousOn.sub
    (continuousOn_finsetSum _ fun k _ => (continuousOn_christoffel_glam hU hg₁ vn ε k i j).mul
      ((continuous_d1 hρ k).comp hm).continuousOn)).sub ?_
  exact (continuous_const.mul (((continuous_d1 hρ i).comp hm).mul
    ((continuous_d1 hρ j).comp hm))).continuousOn

theorem glam_zero {g₁ : MetricField n} (h0 : g₁ 0 = 1) (vn : Fin n) (ε : ℝ) :
    glam g₁ vn ε 0 = fun z => Real.exp (-2 * (ε * z vn)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  funext z; simp [glam, h0]

theorem qF_zero {g₁ : MetricField n} (h0 : g₁ 0 = 1) {ρ : E n → ℝ} (vn : Fin n) {ε a : ℝ}
    (ha : a ≠ 0) (hd1 : ∀ k, d1 ρ k 0 = a * (if k = vn then 1 else 0)) (x : E n) (i j : Fin n) :
    qF ρ g₁ vn ε (2 * ε / a) (x, 0) i j = -(a * ε) * (if i = j then 1 else 0) := by
  simp only [qF, zero_smul, zero_mul, zero_sub, glam_zero h0, christoffel_conf, hd1]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> field_simp <;> ring

theorem qF_neg_eventually {U : Set (E n)} (hU : IsOpen U) (h0U : (0 : E n) ∈ U)
    {g₁ : MetricField n} (hg₁ : SmoothElliptic U g₁) (h0 : g₁ 0 = 1) {ρ : E n → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (vn : Fin n) {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hd1 : ∀ k, d1 ρ k 0 = a * (if k = vn then 1 else 0)) (ρ₀ : ℝ) :
    ∃ lam₂ > (0 : ℝ), ∀ lam ∈ Ioo (0 : ℝ) lam₂, ∀ x ∈ closedBall (0 : E n) ρ₀,
      ∀ v : Fin n → ℝ, ∑ i, ∑ j, qF ρ g₁ vn ε (2 * ε / a) (x, lam) i j * v i * v j ≤ 0 := by
  have hO := isOpen_dilDom hU
  have hcont : ∀ x : E n, ∀ i j,
      ContinuousAt (fun z : ℝ × E n => qF ρ g₁ vn ε (2 * ε / a) (z.2, z.1) i j) ((0 : ℝ), x) := by
    intro x i j
    have hmem : ((x, (0 : ℝ)) : E n × ℝ) ∈ dilDom U := by simpa [dilDom] using h0U
    have h1 : ContinuousAt (fun p => qF ρ g₁ vn ε (2 * ε / a) p i j) (x, 0) :=
      (continuousOn_qF hU hg₁ hρ vn ε (2 * ε / a) i j).continuousAt (hO.mem_nhds hmem)
    exact ContinuousAt.comp (f := fun z : ℝ × E n => (z.2, z.1)) (x := ((0 : ℝ), x)) h1
      (continuous_snd.prodMk continuous_fst).continuousAt
  have hc : 0 < a * ε := mul_pos ha hε
  have hloc : ∀ x ∈ closedBall (0 : E n) ρ₀, ∀ᶠ z in 𝓝 ((0 : ℝ), x),
      ∀ v : Fin n → ℝ, ∑ i, ∑ j, qF ρ g₁ vn ε (2 * ε / a) (z.2, z.1) i j * v i * v j ≤
        -(a * ε / 2) * ∑ i, v i ^ 2 := by
    intro x _
    refine quad_eventually (X := ℝ × E n) (n := n)
      (Q := fun z i j => qF ρ g₁ vn ε (2 * ε / a) (z.2, z.1) i j) (x₀ := ((0 : ℝ), x))
      (fun i j => hcont x i j) hc ?_
    intro v
    simp only [qF_zero h0 vn ha.ne' hd1]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)
  have hev := (isCompact_closedBall (0 : E n) ρ₀).eventually_forall_of_forall_eventually
    (P := fun lam x => ∀ v : Fin n → ℝ, ∑ i, ∑ j, qF ρ g₁ vn ε (2 * ε / a) (x, lam) i j * v i * v j ≤
        -(a * ε / 2) * ∑ i, v i ^ 2) hloc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun lam hlam x hx v => ?_⟩
  have hd : dist lam 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam.1]; exact hlam.2
  have h := hball hd x hx v
  have : 0 ≤ ∑ i, v i ^ 2 := by positivity
  nlinarith

/-! ## The Hessian of `G = 1 - exp(-(M/λ) ρ(λx))` -/

theorem d1_smul_comp {φ : E n → ℝ} (hφ : Differentiable ℝ φ) (lam : ℝ) (k : Fin n) (x : E n) :
    d1 (fun z => φ (lam • z)) k x = lam * d1 φ k (lam • x) := by
  unfold d1
  have h : HasFDerivAt (fun z : E n => φ (lam • z))
      ((fderiv ℝ φ (lam • x)).comp (lam • ContinuousLinearMap.id ℝ (E n))) x :=
    (hφ (lam • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul lam)
  rw [h.fderiv]
  simp

theorem d2_smul_comp {ρ : E n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (lam : ℝ) (i j : Fin n) (x : E n) :
    d2 (fun z => ρ (lam • z)) i j x = lam ^ 2 * d2 ρ i j (lam • x) := by
  have h1 : (fun z => fderiv ℝ (fun z => ρ (lam • z)) z (axis j)) =
      fun z => lam * d1 ρ j (lam • z) := by
    funext z; exact d1_smul_comp (hρ.differentiable (by simp)) lam j z
  have hdd : Differentiable ℝ (fun y => d1 ρ j y) := (contDiff_d1 hρ j).differentiable (by simp)
  have h2 := d1_smul_comp hdd lam i x
  have hdc : DifferentiableAt ℝ (fun z : E n => d1 ρ j (lam • z)) x :=
    (hdd (lam • x)).comp x ((differentiableAt_id).const_smul lam)
  unfold d2
  rw [h1, fderiv_const_mul hdc]
  simp only [_root_.smul_apply, smul_eq_mul]
  have h3 : fderiv ℝ (fun z : E n => d1 ρ j (lam • z)) x (axis i) = lam * d2 ρ i j (lam • x) :=
    h2
  rw [h3]; unfold d2; ring

theorem deriv_fexp (β : ℝ) :
    deriv (fun s : ℝ => 1 - Real.exp (-β * s)) = fun s => β * Real.exp (-β * s) := by
  funext s
  have := (((hasDerivAt_id s).const_mul (-β)).exp).const_sub 1
  refine this.deriv.trans ?_
  simp; ring

theorem deriv2_fexp (β : ℝ) :
    deriv (deriv (fun s : ℝ => 1 - Real.exp (-β * s))) = fun s => -β ^ 2 * Real.exp (-β * s) := by
  rw [deriv_fexp]
  funext s
  have := (((hasDerivAt_id s).const_mul (-β)).exp).const_mul β
  refine this.deriv.trans ?_
  simp; ring

theorem contDiff_fexp (β : ℝ) : ContDiff ℝ ∞ (fun s : ℝ => 1 - Real.exp (-β * s)) :=
  contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

theorem quad_sub_sq (A : Fin n → Fin n → ℝ) (b v : Fin n → ℝ) (M : ℝ) :
    ∑ i, ∑ j, (A i j - M * (b i * b j)) * v i * v j =
      ∑ i, ∑ j, A i j * v i * v j - M * (∑ i, b i * v i) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- The `g_λ`-Hessian of `G` is `M e^{-(M/λ)ρ(λx)} Σ qF vᵢvⱼ`. -/
theorem covHess_G {g₁ : MetricField n} {ρ : E n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (vn : Fin n)
    (ε M : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (x : E n) (v : Fin n → ℝ) :
    covHess (glam g₁ vn ε lam) (fun z => 1 - Real.exp (-(M / lam) * ρ (lam • z))) x v v =
      M * Real.exp (-(M / lam) * ρ (lam • x)) *
        ∑ i, ∑ j, qF ρ g₁ vn ε M (x, lam) i j * v i * v j := by
  have hu : ContDiffAt ℝ 2 (fun z : E n => ρ (lam • z)) x :=
    (hρ.comp (contDiff_const_smul lam)).contDiffAt.of_le (by simp)
  have hc := D1.covHess_comp (g := glam g₁ vn ε lam) (f := fun s => 1 - Real.exp (-(M / lam) * s))
    hu ((contDiff_fexp (M / lam)).of_le (by simp)) v
  rw [deriv2_fexp, deriv_fexp] at hc
  rw [hc]
  have hdiff : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hcov : covHess (glam g₁ vn ε lam) (fun z => ρ (lam • z)) x v v =
      lam * ∑ i, ∑ j, (lam * d2 ρ i j (lam • x) -
        ∑ k, christoffel (glam g₁ vn ε lam) x k i j * d1 ρ k (lam • x)) * v i * v j := by
    unfold covHess
    simp only [d2_smul_comp hρ, d1_smul_comp hdiff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : ∑ k, christoffel (glam g₁ vn ε lam) x k i j * (lam * d1 ρ k (lam • x)) =
        lam * ∑ k, christoffel (glam g₁ vn ε lam) x k i j * d1 ρ k (lam • x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]; ring
  have hsq : (∑ i, d1 (fun z => ρ (lam • z)) i x * v i) ^ 2 =
      lam ^ 2 * (∑ i, d1 ρ i (lam • x) * v i) ^ 2 := by
    simp only [d1_smul_comp hdiff]
    rw [← mul_pow, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hq : ∑ i, ∑ j, qF ρ g₁ vn ε M (x, lam) i j * v i * v j =
      ∑ i, ∑ j, (lam * d2 ρ i j (lam • x) -
        ∑ k, christoffel (glam g₁ vn ε lam) x k i j * d1 ρ k (lam • x)) * v i * v j -
        M * (∑ i, d1 ρ i (lam • x) * v i) ^ 2 := by
    rw [← quad_sub_sq]
    rfl
  rw [hcov, hsq, hq]
  field_simp
  ring

/-! ## Local dependence of the Hessian on the metric -/

theorem christoffel_congr {g g' : MetricField n} {x : E n} (h : g =ᶠ[𝓝 x] g') (k i j : Fin n) :
    christoffel g x k i j = christoffel g' x k i j := by
  have hx : g x = g' x := h.eq_of_nhds
  have hd : ∀ a b c, d1 (fun z => g z a b) c x = d1 (fun z => g' z a b) c x := by
    intro a b c
    unfold d1
    have : (fun z => g z a b) =ᶠ[𝓝 x] fun z => g' z a b := h.mono fun z hz => by
      show g z a b = g' z a b
      rw [hz]
    rw [this.fderiv_eq]
  simp only [christoffel, hx, hd]

theorem covHess_congr {g g' : MetricField n} {x : E n} (h : g =ᶠ[𝓝 x] g') (ψ : E n → ℝ)
    (v w : Fin n → ℝ) : covHess g ψ x v w = covHess g' ψ x v w := by
  simp only [covHess, christoffel_congr h]

/-! ## G3 for the family -/

/-- **G3** (TeX 1036–1041): for all small dilations, rays of normal balls from non-exterior
centers that enter `W` stay in `W`.  No smallness of `R` is needed: `W^c` is geodesically convex
in the whole chart `ball 0 ρ₀`, since `G = 1 - exp(-(M/λ) ρ(λx))` has nonpositive Hessian there. -/
theorem rays_geodesic_fam (hn : 2 ≤ n) (I : Interface n) (g₁ : MetricField n)
    (hg₁ : SmoothElliptic I.U g₁) (h01 : g₁ 0 = 1)
    (htan : ∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩)
    (g₂ : MetricField n) (ρ₀ ε : ℝ) :
    ∃ lam₂ > (0 : ℝ), ∀ lam ∈ Ioo (0 : ℝ) lam₂, ∀ c : Core n,
      c.Of I g₁ g₂ ρ₀ lam → c.vert = ⟨n - 1, by omega⟩ → c.ε = ε →
      ∀ R : ℝ, 0 < R → ∀ y ∈ c.Y, y ∉ c.W → ∀ ex : E n → E n,
        NormalBall c.g c.Ω y ex (2 * R) → ∀ v : E n, gIn c.g y v v = 1 →
          ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₂ → τ₂ < 2 * R → ex (τ₁ • v) ∈ c.W →
            ex (τ₂ • v) ∈ c.W := by
  obtain ⟨a, ha, htan'⟩ := htan
  set vn : Fin n := ⟨n - 1, by omega⟩ with hvn
  by_cases hε : 0 < ε
  swap
  · refine ⟨1, one_pos, fun lam _ c _ _ hcε => ?_⟩
    exact absurd (hcε ▸ c.ε_pos) hε
  have hd1 : ∀ k, d1 I.ρ k 0 = a * (if k = vn then 1 else 0) := by
    intro k
    unfold d1
    rw [htan']
    rcases eq_or_ne k vn with rfl | hk
    · simp [axis]
    · simp [axis, hk, Ne.symm hk]
  obtain ⟨lam₂, hlam₂, hq⟩ := qF_neg_eventually I.U.isOpen I.zero_mem hg₁ h01 I.smooth vn hε ha
    hd1 ρ₀
  refine ⟨lam₂, hlam₂, ?_⟩
  intro lam hlam c hOf hvert hcε R hR y hy hyW ex hN v hv τ₁ τ₂ h1 h12 h2 hin
  have hlam0 : lam ≠ 0 := hlam.1.ne'
  set M := 2 * ε / a with hM
  set G : E n → ℝ := fun z => 1 - Real.exp (-(M / lam) * I.ρ (lam • z)) with hG
  have hGs : ContDiff ℝ ∞ G :=
    (contDiff_fexp (M / lam)).comp (I.smooth.comp (contDiff_const_smul lam))
  obtain ⟨hΩ, hgm, hWdef⟩ := hOf
  have hloc : ∀ x ∈ (c.Ω : Set (E n)), c.g =ᶠ[𝓝 x] glam g₁ vn ε lam := by
    intro x hx
    filter_upwards [c.Ω.isOpen.mem_nhds hx] with z hz
    simp only [Core.g, glam, hcε, hvert, (hgm z hz).2.1]
  refine rays_of_hess_nonpos (g := c.g) (Ω := c.Ω) (W := c.W) c.Ω.isOpen (G := G)
    (hGs.contDiffOn.of_le (by simp)) ?_ ?_ hN ?_ hyW hv h1 h12 h2 hin
  · intro x hx w
    rw [covHess_congr (hloc x hx), hG, covHess_G I.smooth vn ε M hlam0]
    have hxb : x ∈ closedBall (0 : E n) ρ₀ := by
      rw [hΩ] at hx; exact ball_subset_closedBall hx
    have hMpos : 0 ≤ M := by positivity
    have := hq lam hlam x hxb (fun i => w i)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
  · intro x hx
    rw [hWdef]
    simp only [mem_ofPred_eq, Interface.W, side, hG]
    have hU := (hgm x hx).1
    have hMpos : 0 < M / lam := div_pos (by positivity) hlam.1
    constructor
    · rintro ⟨-, -, hneg⟩
      have : 0 < -(M / lam) * I.ρ (lam • x) := by nlinarith
      have := Real.one_lt_exp_iff.mpr this
      linarith
    · intro hlt
      refine ⟨hx, hU, ?_⟩
      have h1' : 1 < Real.exp (-(M / lam) * I.ρ (lam • x)) := by linarith
      have := Real.one_lt_exp_iff.mp h1'
      by_contra hcon
      replace hcon := not_lt.mp hcon
      nlinarith
  · have hyc := hy
    rw [c.Y_def] at hyc
    exact c.Ωc_sub hyc.1

end LocalCalderon.Thm21.Geom.Construct
