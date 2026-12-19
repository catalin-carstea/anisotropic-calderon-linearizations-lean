module

public import Proof.LocalCalderon.DirichletDefs
public import Proof.LocalCalderon.Frames
public import Proof.LocalCalderon.Volume
import Mathlib

/-! # Finite atlases and pointwise frame estimates

A finite atlas of closed coordinate balls on a compact `M`, a measurable selection
`idx x` of one of its charts at every point, and the pointwise comparison between the
intrinsic dual norm `formNormSq` and the components of a form in the selected chart frame. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter Matrix
open scoped ContDiff Manifold Topology ENNReal ComplexConjugate

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)

/-! ### Pointwise linear algebra for the metric -/

/-- The pointwise dual norm of a real-linear complex functional in the preferred basis. -/
def fns (g : Metric n M) (x : M) (α : T x →L[ℝ] ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * (α (axis i) * conj (α (axis j))).re

theorem formNormSq_eq_fns (g : Metric n M) (Du : Form n M) (x : M) :
    formNormSq g Du x = fns g x (Du x) := rfl

theorem inner_self_nonneg (g : Metric n M) (x : M) (v : T x) : 0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (g.pos x v hv).le

/-- Cauchy–Schwarz for the metric. -/
theorem inner_sq_le (g : Metric n M) (x : M) (v w : T x) :
    g.inner x v w ^ 2 ≤ g.inner x v v * g.inner x w w := by
  have h : ∀ t : ℝ, 0 ≤ g.inner x w w * (t * t) + 2 * g.inner x v w * t + g.inner x v v := by
    intro t
    have h0 := inner_self_nonneg g x (v + t • w)
    have hs : g.inner x w v = g.inner x v w := g.symm x w v
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h0
    rw [hs] at h0
    have e : g.inner x w w * (t * t) + 2 * g.inner x v w * t + g.inner x v v =
        g.inner x v v + t * g.inner x v w + t * (g.inner x v w + t * g.inner x w w) := by ring
    rw [e]; exact h0
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith [hd]

/-- The metric dual of a real functional `β`: `g (sharp β) w = β w`. -/
def sharp (g : Metric n M) (x : M) (β : T x →L[ℝ] ℝ) : TangentSpace J x :=
  ∑ i : Fin n, ((gram g x)⁻¹ *ᵥ (fun k => β (axis k))) i • basisAt x i

theorem sharp_inner (g : Metric n M) (x : M) (β : T x →L[ℝ] ℝ) (w : T x) :
    g.inner x (sharp g x β) w = β w := by
  set G := gram g x with hG
  set bv : Fin n → ℝ := fun k => β (axis k) with hbv
  set b := G⁻¹ *ᵥ bv with hb
  have hw : w = ∑ k, (toE w) k • basisAt x k := eq_sum_basisAt x w
  have h1 : g.inner x (sharp g x β) w = ∑ i, ∑ k, b i * (toE w) k * G i k := by
    conv_lhs => rw [hw]
    exact inner_sum_basisAt g x b (fun k => (toE w) k)
  have h2 : β w = ∑ k, (toE w) k * bv k := by
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  have hGb : G *ᵥ b = bv := by
    rw [hb, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_gram g x),
      Matrix.one_mulVec]
  have hsym : ∀ i k, G i k = G k i := fun i k => by
    have := congrFun (congrFun (gram_symm g x) k) i
    simpa [Matrix.transpose_apply] using this
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : bv k = ∑ i, G k i * b i := by
    rw [← hGb]; rfl
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsym i k]; ring

theorem sharp_self (g : Metric n M) (x : M) (β : T x →L[ℝ] ℝ) :
    g.inner x (sharp g x β) (sharp g x β) =
      ∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * β (axis i) * β (axis j) := by
  rw [sharp_inner]
  unfold sharp
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ * β (axis i) = _
  ring

/-- Real Cauchy–Schwarz against the dual norm. -/
theorem sq_apply_le_real (g : Metric n M) (x : M) (β : T x →L[ℝ] ℝ) (w : T x) :
    β w ^ 2 ≤ (∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * β (axis i) * β (axis j)) *
      g.inner x w w := by
  rw [← sharp_self, ← sharp_inner g x β w]
  exact inner_sq_le g x _ _

theorem qform_nonneg (g : Metric n M) (x : M) (β : T x →L[ℝ] ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * β (axis i) * β (axis j) := by
  rw [← sharp_self]; exact inner_self_nonneg g x _

theorem fns_eq_re_im (g : Metric n M) (x : M) (α : T x →L[ℝ] ℂ) :
    fns g x α =
      (∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * (Complex.reCLM.comp α) (axis i) *
        (Complex.reCLM.comp α) (axis j)) +
      (∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * (Complex.imCLM.comp α) (axis i) *
        (Complex.imCLM.comp α) (axis j)) := by
  unfold fns
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ = (gram g x)⁻¹ i j * (α (axis i)).re * (α (axis j)).re +
    (gram g x)⁻¹ i j * (α (axis i)).im * (α (axis j)).im
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem fns_nonneg (g : Metric n M) (x : M) (α : T x →L[ℝ] ℂ) : 0 ≤ fns g x α := by
  rw [fns_eq_re_im]; exact add_nonneg (qform_nonneg g x _) (qform_nonneg g x _)

/-- Complex Cauchy–Schwarz: `|α w|² ≤ |α|²_{g*} g(w,w)`. -/
theorem norm_sq_apply_le (g : Metric n M) (x : M) (α : T x →L[ℝ] ℂ) (w : T x) :
    ‖α w‖ ^ 2 ≤ fns g x α * g.inner x w w := by
  have h1 := sq_apply_le_real g x (Complex.reCLM.comp α) w
  have h2 := sq_apply_le_real g x (Complex.imCLM.comp α) w
  rw [fns_eq_re_im, add_mul]
  have : ‖α w‖ ^ 2 = (Complex.reCLM.comp α w) ^ 2 + (Complex.imCLM.comp α w) ^ 2 := by
    show _ = (α w).re ^ 2 + (α w).im ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [this]
  exact add_le_add h1 h2

/-! ### Continuity of the chart metric -/

theorem coeff_continuousOn (g : Metric n M) (p : M) :
    ContinuousOn (fun y => coeff g p y) (extChartAt J p).target :=
  continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (coeff_contDiffOn g p i j).continuousOn

theorem coeff_inv_continuousOn (g : Metric n M) (p : M) (i j : Fin n) :
    ContinuousOn (fun y => (coeff g p y)⁻¹ i j) (extChartAt J p).target := by
  have hinv : ContinuousOn (fun y => (coeff g p y)⁻¹) (extChartAt J p).target := fun y hy =>
    (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (coeff_det_pos g p hy).ne')).comp_continuousWithinAt
      (coeff_continuousOn g p y hy)
  exact ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hinv

/-! ### The chart frame at a point of the chart source -/

/-- The chart frame of `extChartAt J p` at a point `x` of `M`. -/
def fr (p x : M) (j : Fin n) : T x := frame p (extChartAt J p x) j

/-- The derivative of the chart at `x`, as a map `T x → E n`. -/
def dch (p x : M) : T x →L[ℝ] E n := mfderiv J 𝓘(ℝ, E n) (extChartAt J p) x

theorem dch_fr (p : M) {x : M} (hx : x ∈ (extChartAt J p).source) (j : Fin n) :
    dch p x (fr p x j) = axis j := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := J) (x := p) hx
  have := congrArg (fun L => L (axis j : E n)) h
  exact this

theorem eq_sum_fr (p : M) {x : M} (hx : x ∈ (extChartAt J p).source) (w : T x) :
    w = ∑ j : Fin n, (dch p x w) j • fr p x j := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := J) (x := p) hx
  have h1 : mfderivWithin 𝓘(ℝ, E n) J (extChartAt J p).symm (range J) (extChartAt J p x)
      (dch p x w) = w := congrArg (fun L => L w) h
  conv_lhs => rw [← h1]
  have key : ∀ (L : E n →L[ℝ] E n) (v : E n), L v = ∑ j : Fin n, v j • L (axis j) := by
    intro L v
    conv_lhs => rw [show v = ∑ j : Fin n, v j • (axis j : E n) from eq_sum_basisAt (M := M) x v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  exact key (mfderivWithin 𝓘(ℝ, E n) J (extChartAt J p).symm (range J) (extChartAt J p x))
    (dch p x w)

/-- The real-linear complex functional with prescribed values `c` on the chart frame. -/
def recon (p x : M) (c : Fin n → ℂ) : T x →L[ℝ] ℂ :=
  ∑ j : Fin n, ((EuclideanSpace.proj j : E n →L[ℝ] ℝ).comp (dch p x)).smulRight (c j)

theorem recon_apply (p x : M) (c : Fin n → ℂ) (w : T x) :
    recon p x c w = ∑ j : Fin n, ((dch p x w) j : ℂ) * c j := by
  unfold recon
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.smulRight_apply]
  simp [Complex.real_smul]

theorem recon_fr (p : M) {x : M} (hx : x ∈ (extChartAt J p).source) (c : Fin n → ℂ)
    (i : Fin n) : recon p x c (fr p x i) = c i := by
  rw [recon_apply, dch_fr p hx]
  rw [Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ hj; simp [axis, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem recon_self (p : M) {x : M} (hx : x ∈ (extChartAt J p).source) (α : T x →L[ℝ] ℂ) :
    recon p x (fun j => α (fr p x j)) = α := by
  ext w
  rw [recon_apply]
  conv_rhs => rw [eq_sum_fr p hx w, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Complex.real_smul]

theorem recon_add (p x : M) (c d : Fin n → ℂ) :
    recon p x (c + d) = recon p x c + recon p x d := by
  ext w; rw [_root_.add_apply]; simp only [recon_apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem recon_smul (p x : M) (a : ℂ) (c : Fin n → ℂ) (w : T x) :
    recon p x (a • c) w = a * recon p x c w := by
  simp only [recon_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_; ring

theorem recon_sub (p x : M) (c d : Fin n → ℂ) :
    recon p x (c - d) = recon p x c - recon p x d := by
  ext w; rw [_root_.sub_apply]; simp only [recon_apply, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

theorem inner_fr (g : Metric n M) (p : M) {x : M} (hx : x ∈ (extChartAt J p).source)
    (i j : Fin n) : g.inner x (fr p x i) (fr p x j) = coeff g p (extChartAt J p x) i j := by
  unfold coeff fr
  rw [(extChartAt J p).left_inv hx]

/-- The pointwise dual norm in the chart frame. -/
theorem fns_eq_coeff (g : Metric n M) (p : M) {x : M} (hx : x ∈ (extChartAt J p).source)
    (α : T x →L[ℝ] ℂ) :
    fns g x α = ∑ i : Fin n, ∑ j : Fin n, (coeff g p (extChartAt J p x))⁻¹ i j *
      (α (fr p x i) * conj (α (fr p x j))).re := by
  have hy := (extChartAt J p).map_source hx
  have h := gram_contraction_eq_coeff g p hy α
    ((Complex.conjCLE.toContinuousLinearMap).comp α)
  rw [(extChartAt J p).left_inv hx] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.re_sum, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at h2
  unfold fns
  convert h2 using 3 with i _ j _ <;>
  · rw [mul_assoc, Complex.re_ofReal_mul]; rfl

theorem fns_le (g : Metric n M) (p : M) {x : M} (hx : x ∈ (extChartAt J p).source) {Λ : ℝ}
    (hΛ : ∀ i j, |(coeff g p (extChartAt J p x))⁻¹ i j| ≤ Λ) (α : T x →L[ℝ] ℂ) :
    fns g x α ≤ n * Λ * ∑ j : Fin n, ‖α (fr p x j)‖ ^ 2 := by
  rw [fns_eq_coeff g p hx]
  have h1 : ∀ i j, (coeff g p (extChartAt J p x))⁻¹ i j *
      (α (fr p x i) * conj (α (fr p x j))).re ≤ Λ * (‖α (fr p x i)‖ * ‖α (fr p x j)‖) := by
    intro i j
    calc _ ≤ |(coeff g p (extChartAt J p x))⁻¹ i j *
          (α (fr p x i) * conj (α (fr p x j))).re| := le_abs_self _
      _ = |(coeff g p (extChartAt J p x))⁻¹ i j| *
          |(α (fr p x i) * conj (α (fr p x j))).re| := abs_mul _ _
      _ ≤ Λ * (‖α (fr p x i)‖ * ‖α (fr p x j)‖) := by
          refine mul_le_mul (hΛ i j) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hΛ i j))
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, Complex.norm_conj]
  calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, Λ * (‖α (fr p x i)‖ * ‖α (fr p x j)‖) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = Λ * (∑ i : Fin n, ‖α (fr p x i)‖) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ Λ * (n * ∑ j : Fin n, ‖α (fr p x j)‖ ^ 2) := by
        have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ 0 0)
        refine mul_le_mul_of_nonneg_left ?_ hΛ0
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖α (fr p x i)‖)
        simpa using this
    _ = n * Λ * ∑ j : Fin n, ‖α (fr p x j)‖ ^ 2 := by ring

theorem sum_sq_le_fns (g : Metric n M) (p : M) {x : M} (hx : x ∈ (extChartAt J p).source)
    {Λ : ℝ} (hΛ : ∀ i, coeff g p (extChartAt J p x) i i ≤ Λ) (α : T x →L[ℝ] ℂ) :
    ∑ j : Fin n, ‖α (fr p x j)‖ ^ 2 ≤ n * Λ * fns g x α := by
  have h : ∀ j, ‖α (fr p x j)‖ ^ 2 ≤ Λ * fns g x α := fun j => by
    calc _ ≤ fns g x α * g.inner x (fr p x j) (fr p x j) := norm_sq_apply_le g x α _
      _ ≤ fns g x α * Λ := by
          rw [inner_fr g p hx]; exact mul_le_mul_of_nonneg_left (hΛ j) (fns_nonneg g x α)
      _ = Λ * fns g x α := mul_comm _ _
  calc _ ≤ ∑ _j : Fin n, Λ * fns g x α := Finset.sum_le_sum fun j _ => h j
    _ = n * Λ * fns g x α := by simp; ring

/-! ### Uniform bounds on compact subsets of a chart target -/

theorem exists_pos_le_of_continuousOn {K : Set (E n)} (hK : IsCompact K) {f : E n → ℝ}
    (hf : ContinuousOn f K) (hpos : ∀ y ∈ K, 0 < f y) : ∃ m > 0, ∀ y ∈ K, m ≤ f y := by
  rcases K.eq_empty_or_nonempty with hE | hne
  · exact ⟨1, one_pos, by simp [hE]⟩
  · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hf
    exact ⟨f y₀, hpos y₀ hy₀, fun y hy => hmin hy⟩

theorem exists_abs_le_of_continuousOn {K : Set (E n)} (hK : IsCompact K) {f : E n → ℝ}
    (hf : ContinuousOn f K) : ∃ C, ∀ y ∈ K, |f y| ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨C, fun y hy => by simpa [Real.norm_eq_abs] using hC y hy⟩

/-- Bounds for the chart metric, its inverse and its volume density on a compact subset of the
chart target. -/
theorem exists_chart_bounds (g : Metric n M) (p : M) {K : Set (E n)} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt J p).target) :
    ∃ Λ ≥ 1, ∃ m > 0, ∀ y ∈ K, (∀ i j, |coeff g p y i j| ≤ Λ ∧ |(coeff g p y)⁻¹ i j| ≤ Λ) ∧
      m ≤ Real.sqrt (coeff g p y).det ∧ Real.sqrt (coeff g p y).det ≤ Λ := by
  have hc : ∀ i j, ∃ C, ∀ y ∈ K, |coeff g p y i j| ≤ C := fun i j =>
    exists_abs_le_of_continuousOn hK ((coeff_contDiffOn g p i j).continuousOn.mono hKT)
  have hci : ∀ i j, ∃ C, ∀ y ∈ K, |(coeff g p y)⁻¹ i j| ≤ C := fun i j =>
    exists_abs_le_of_continuousOn hK ((coeff_inv_continuousOn g p i j).mono hKT)
  have hdc : ContinuousOn (fun y => Real.sqrt (coeff g p y).det) K :=
    (coeff_det_continuousOn g p).mono hKT
  obtain ⟨Cd, hCd⟩ := exists_abs_le_of_continuousOn hK hdc
  obtain ⟨m, hm, hmK⟩ := exists_pos_le_of_continuousOn hK hdc
    (fun y hy => Real.sqrt_pos.2 (coeff_det_pos g p (hKT hy)))
  choose C hC using hc
  choose C' hC' using hci
  refine ⟨1 + |Cd| + ∑ i, ∑ j, (|C i j| + |C' i j|), ?_, m, hm, fun y hy => ⟨fun i j => ⟨?_, ?_⟩,
    hmK y hy, ?_⟩⟩
  · have : 0 ≤ ∑ i, ∑ j, (|C i j| + |C' i j|) := by positivity
    linarith [abs_nonneg Cd]
  · have h1 : |C i j| ≤ ∑ i, ∑ j, (|C i j| + |C' i j|) :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans
        ((Finset.single_le_sum (f := fun j => |C i j| + |C' i j|) (fun _ _ => by positivity)
          (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, (|C i j| + |C' i j|))
            (fun _ _ => by positivity) (Finset.mem_univ i)))
    linarith [hC i j y hy, le_abs_self (C i j), abs_nonneg Cd]
  · have h1 : |C' i j| ≤ ∑ i, ∑ j, (|C i j| + |C' i j|) :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans
        ((Finset.single_le_sum (f := fun j => |C i j| + |C' i j|) (fun _ _ => by positivity)
          (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, (|C i j| + |C' i j|))
            (fun _ _ => by positivity) (Finset.mem_univ i)))
    linarith [hC' i j y hy, le_abs_self (C' i j), abs_nonneg Cd]
  · have : 0 ≤ ∑ i, ∑ j, (|C i j| + |C' i j|) := by positivity
    linarith [hCd y hy, le_abs_self (Real.sqrt (coeff g p y).det), le_abs_self Cd]

/-! ### Finite atlases -/

/-- A finite atlas of closed coordinate balls covering `M`; the open balls already cover. -/
structure FinAtlas (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] where
  N : ℕ
  pt : Fin N → M
  r : Fin N → ℝ
  r_pos : ∀ a, 0 < r a
  sub : ∀ a, Metric.closedBall (extChartAt (𝓡∂ n) (pt a) (pt a)) (r a) ∩ range (𝓡∂ n) ⊆
    (extChartAt (𝓡∂ n) (pt a)).target
  cover : ∀ x : M, ∃ a, x ∈ (extChartAt (𝓡∂ n) (pt a)).source ∧
    extChartAt (𝓡∂ n) (pt a) x ∈ Metric.ball (extChartAt (𝓡∂ n) (pt a) (pt a)) (r a)

theorem exists_finAtlas [CompactSpace M] : Nonempty (FinAtlas n M) := by
  have hr : ∀ p : M, ∃ r > 0, Metric.closedBall (extChartAt J p p) r ∩ range J ⊆
      (extChartAt J p).target := by
    intro p
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := J) p)
    refine ⟨ε / 2, by positivity, fun y hy => hsub ⟨?_, hy.2⟩⟩
    exact Metric.closedBall_subset_ball (by linarith) hy.1
  choose r hr0 hrs using hr
  let U : M → Set M := fun p =>
    (extChartAt J p).source ∩ (extChartAt J p) ⁻¹' Metric.ball (extChartAt J p p) (r p)
  have hU : ∀ p ∈ (univ : Set M), U p ∈ 𝓝 p := fun p _ =>
    ((continuousOn_extChartAt (I := J) p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      Metric.isOpen_ball).mem_nhds ⟨mem_extChartAt_source p, Metric.mem_ball_self (hr0 p)⟩
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U hU
  let pts : Fin t.card → M := fun a => (t.equivFin.symm a : M)
  refine ⟨FinAtlas.mk t.card pts (fun a => r (pts a)) (fun a => hr0 (pts a))
    (fun a => hrs (pts a)) ?_⟩
  intro x
  have hx := ht (mem_univ x)
  simp only [mem_iUnion] at hx
  obtain ⟨p, hp, hxp⟩ := hx
  refine ⟨t.equivFin ⟨p, hp⟩, ?_⟩
  have e : pts (t.equivFin ⟨p, hp⟩) = p := by simp [pts]
  rw [e]
  exact hxp

namespace FinAtlas
variable (𝒜 : FinAtlas n M)

/-- The closed coordinate ball of chart `a`, in the chart target. -/
def K (a : Fin 𝒜.N) : Set (E n) :=
  Metric.closedBall (extChartAt J (𝒜.pt a) (𝒜.pt a)) (𝒜.r a) ∩ range J

/-- The closed coordinate ball of chart `a`, on `M`. -/
def S (a : Fin 𝒜.N) : Set M :=
  (extChartAt J (𝒜.pt a)).source ∩ extChartAt J (𝒜.pt a) ⁻¹' 𝒜.K a

theorem K_sub (a : Fin 𝒜.N) : 𝒜.K a ⊆ (extChartAt J (𝒜.pt a)).target := 𝒜.sub a

theorem isCompact_K (a : Fin 𝒜.N) : IsCompact (𝒜.K a) :=
  (isCompact_closedBall _ _).inter_right (J).isClosed_range

theorem S_eq_image (a : Fin 𝒜.N) : 𝒜.S a = (extChartAt J (𝒜.pt a)).symm '' 𝒜.K a := by
  ext x
  constructor
  · rintro ⟨hx, hK⟩
    exact ⟨_, hK, (extChartAt J (𝒜.pt a)).left_inv hx⟩
  · rintro ⟨y, hy, rfl⟩
    have ht := 𝒜.K_sub a hy
    exact ⟨(extChartAt J (𝒜.pt a)).map_target ht, by
      simp only [mem_preimage, (extChartAt J (𝒜.pt a)).right_inv ht]; exact hy⟩

theorem isCompact_S (a : Fin 𝒜.N) : IsCompact (𝒜.S a) := by
  rw [S_eq_image]
  exact (𝒜.isCompact_K a).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := J) _).mono (𝒜.K_sub a))

theorem S_sub_source {a : Fin 𝒜.N} {x : M} (hx : x ∈ 𝒜.S a) :
    x ∈ (extChartAt J (𝒜.pt a)).source := hx.1

theorem chart_mem_K {a : Fin 𝒜.N} {x : M} (hx : x ∈ 𝒜.S a) :
    extChartAt J (𝒜.pt a) x ∈ 𝒜.K a := hx.2

theorem exists_mem_S (x : M) : ∃ a, x ∈ 𝒜.S a := by
  obtain ⟨a, hx, hb⟩ := 𝒜.cover x
  exact ⟨a, hx, Metric.ball_subset_closedBall hb,
    extChartAt_target_subset_range (I := J) _ ((extChartAt J (𝒜.pt a)).map_source hx)⟩

open scoped Classical in
/-- The first chart whose closed ball contains `x`. -/
def idx (x : M) : Fin 𝒜.N :=
  (Finset.univ.filter (fun a => x ∈ 𝒜.S a)).min'
    (by obtain ⟨a, ha⟩ := 𝒜.exists_mem_S x; exact ⟨a, by simpa using ha⟩)

theorem idx_mem (x : M) : x ∈ 𝒜.S (𝒜.idx x) := by
  classical
  have := Finset.min'_mem (Finset.univ.filter (fun a => x ∈ 𝒜.S a))
    (by obtain ⟨a, ha⟩ := 𝒜.exists_mem_S x; exact ⟨a, by simpa using ha⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

theorem idx_le {x : M} {a : Fin 𝒜.N} (h : x ∈ 𝒜.S a) : 𝒜.idx x ≤ a := by
  classical
  unfold idx
  convert Finset.min'_le (Finset.univ.filter (fun a => x ∈ 𝒜.S a)) a (by simpa using h)

theorem idx_source (x : M) : x ∈ (extChartAt J (𝒜.pt (𝒜.idx x))).source :=
  (𝒜.idx_mem x).1

/-- The points whose selected chart is `a`. -/
def P (a : Fin 𝒜.N) : Set M := {x | 𝒜.idx x = a}

theorem P_sub_S (a : Fin 𝒜.N) : 𝒜.P a ⊆ 𝒜.S a := fun x hx => by
  rw [← (show 𝒜.idx x = a from hx)]; exact 𝒜.idx_mem x

theorem P_eq (a : Fin 𝒜.N) : 𝒜.P a = 𝒜.S a ∩ ⋂ b ∈ {b : Fin 𝒜.N | b < a}, (𝒜.S b)ᶜ := by
  ext x
  simp only [P, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
  constructor
  · intro h
    refine ⟨h ▸ 𝒜.idx_mem x, fun b hb hxb => ?_⟩
    have := 𝒜.idx_le hxb
    rw [h] at this
    exact absurd hb (not_lt.2 this)
  · rintro ⟨hx, hb⟩
    refine le_antisymm (𝒜.idx_le hx) ?_
    by_contra hlt
    exact hb _ (not_le.1 hlt) (𝒜.idx_mem x)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

theorem measurableSet_S (a : Fin 𝒜.N) : MeasurableSet (𝒜.S a) :=
  (𝒜.isCompact_S a).isClosed.measurableSet

theorem measurableSet_P (a : Fin 𝒜.N) : MeasurableSet (𝒜.P a) := by
  rw [P_eq]
  exact (𝒜.measurableSet_S a).inter
    (MeasurableSet.biInter (to_countable _) fun b _ => (𝒜.measurableSet_S b).compl)

theorem sum_indicator_P {F : Type*} [AddCommMonoid F] (f : Fin 𝒜.N → M → F) (x : M) :
    ∑ a, (𝒜.P a).indicator (f a) x = f (𝒜.idx x) x := by
  rw [Finset.sum_eq_single (𝒜.idx x)]
  · exact indicator_of_mem (show 𝒜.idx x = 𝒜.idx x from rfl) _
  · intro b _ hb
    exact indicator_of_notMem (fun h : 𝒜.idx x = b => hb h.symm) _
  · intro h; exact absurd (Finset.mem_univ _) h

theorem aestronglyMeasurable_sel {F : Type*} [NormedAddCommGroup F] {μ : Measure M}
    (f : Fin 𝒜.N → M → F) (hf : ∀ a, AEStronglyMeasurable (f a) (μ.restrict (𝒜.S a))) :
    AEStronglyMeasurable (fun x => f (𝒜.idx x) x) μ := by
  have : (fun x => f (𝒜.idx x) x) = fun x => ∑ a, (𝒜.P a).indicator (f a) x :=
    funext fun x => (𝒜.sum_indicator_P f x).symm
  rw [this]
  refine Finset.aestronglyMeasurable_fun_sum _ fun a _ => ?_
  exact (aestronglyMeasurable_indicator_iff (𝒜.measurableSet_P a)).2
    ((hf a).mono_measure (Measure.restrict_mono (𝒜.P_sub_S a) le_rfl))

end FinAtlas

end LocalCalderon
