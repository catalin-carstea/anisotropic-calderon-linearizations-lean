module

public import Proof.LocalCalderon.CollarF1SmoothMetrics
public import Proof.LocalCalderon.CollarF1Exponential
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Proof.LocalCalderon.CollarD1Radius
import Proof.LocalCalderon.CollarD1Elem
import Proof.LocalCalderon.CollarCurv
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set Filter TauCeti
open scoped ContDiff Topology
variable {n : ℕ}

theorem Jg_ccConf (g : MetricField n) (b : E n → ℝ) (x : E n) :
    Jg (D1.ccConf g b) x = Real.exp (-(n : ℝ) * b x) * Jg g x := by
  unfold Jg D1.ccConf
  rw [Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity),
    ← Real.exp_natCast_mul, show (n : ℝ) * (-2 * b x) =
      (-(n : ℝ) * b x) + (-(n : ℝ) * b x) by ring,
    Real.exp_add, ← pow_two, Real.sqrt_sq (Real.exp_pos _).le]

def conjugateTest (a : ℝ) (b : E n → ℝ) (u : P n → ℂ) (p : P n) : ℂ :=
  expWeight a b p.1 * expWeight a b p.2 * u p

theorem tsupport_conjugateTest (a : ℝ) (b : E n → ℝ) (u : P n → ℂ) :
    tsupport (conjugateTest a b u) = tsupport u := by
  unfold tsupport
  congr 1
  ext p
  simp [Function.mem_support, conjugateTest, expWeight]

theorem contDiff_conjugateTest {a : ℝ} {b : E n → ℝ} {u : P n → ℂ}
    (hu : ContDiff ℝ ∞ u)
    (hb : ∀ p ∈ tsupport u, ContDiffAt ℝ ∞ b p.1 ∧ ContDiffAt ℝ ∞ b p.2) :
    ContDiff ℝ ∞ (conjugateTest a b u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ tsupport u
  · obtain ⟨hx, hy⟩ := hb p hp
    have hw {x : E n} (h : ContDiffAt ℝ ∞ b x) : ContDiffAt ℝ ∞ (expWeight a b) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x ((contDiffAt_const (c := a)).mul h).exp
    exact (((hw hx).comp p contDiff_fst.contDiffAt).mul
      ((hw hy).comp p contDiff_snd.contDiffAt)).mul hu.contDiffAt
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(show IsOpen (tsupport u)ᶜ from isClosed_closure.isOpen_compl).mem_nhds hp] with q hq
    have hzero : u q = 0 := Function.notMem_support.mp (fun h => hq (subset_tsupport _ h))
    simp [conjugateTest, hzero]

theorem exists_conjugateTest {a : ℝ} {b : E n → ℝ} {u : P n → ℂ}
    {A U : Set (P n)} (hU : IsOpen U) (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hsub : tsupport u ∩ closure A ⊆ U)
    (hb : ∀ p ∈ U, ContDiffAt ℝ ∞ b p.1 ∧ ContDiffAt ℝ ∞ b p.2) :
    ∃ v : P n → ℂ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ tsupport u ∧
      ∀ p ∈ A, v =ᶠ[𝓝 p] conjugateTest a b u := by
  have hQ : IsCompact (tsupport u ∩ closure A) := huc.inter_right isClosed_closure
  obtain ⟨φ, hφ, -, hφQ, _, hφU⟩ := hQ.exists_contDiff_cutoff_eventuallyEq_one hU hsub
  let w : P n → ℂ := fun p => (φ p : ℂ) * u p
  have hφw : tsupport w ⊆ tsupport φ := by
    apply closure_mono
    intro p hp hv
    exact hp (by simp [w, hv])
  have hwu : tsupport w ⊆ tsupport u := tsupport_mul_subset_right
  let v := conjugateTest a b w
  have hvs : tsupport v ⊆ tsupport u := by
    rw [show tsupport v = tsupport w from tsupport_conjugateTest ..]
    exact hwu
  refine ⟨v, contDiff_conjugateTest (Complex.ofRealCLM.contDiff.comp hφ |>.mul hu)
    (fun p hp => hb p (hφU (hφw hp))), huc.of_isClosed_subset (isClosed_tsupport _) hvs, hvs, ?_⟩
  intro p hp
  by_cases hpu : p ∈ tsupport u
  · filter_upwards [hφQ p ⟨hpu, subset_closure hp⟩] with q hq
    simp [v, w, conjugateTest, hq]
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hpu] with q hq
    simp [v, w, conjugateTest, hq]

/-- The conformal volume and the squared conjugation factor combine at the first endpoint. -/
theorem conjugate_volume_first (x y : ℝ) :
    Real.exp (-(n : ℝ) * x) * Real.exp (-(n : ℝ) * y) *
      (Real.exp (((n : ℝ) - 2) / 2 * (x + y) + 2 * x)) ^ 2 =
        Real.exp (2 * (x - y)) := by
  rw [pow_two, mul_assoc, ← mul_assoc (Real.exp (-(n : ℝ) * y)),
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The corresponding identity at the second endpoint. -/
theorem conjugate_volume_second (x y : ℝ) :
    Real.exp (-(n : ℝ) * x) * Real.exp (-(n : ℝ) * y) *
      (Real.exp (((n : ℝ) - 2) / 2 * (x + y) + 2 * y)) ^ 2 =
        Real.exp (2 * (y - x)) := by
  convert conjugate_volume_first (n := n) y x using 1
  ring_nf

/-- The mass term retains one inverse square of the radius at each endpoint. -/
theorem conjugate_volume_mass (x y : ℝ) :
    Real.exp (-(n : ℝ) * x) * Real.exp (-(n : ℝ) * y) *
      (Real.exp (((n : ℝ) - 2) / 2 * (x + y))) ^ 2 =
        Real.exp (-2 * (x + y)) := by
  rw [pow_two, mul_assoc, ← mul_assoc (Real.exp (-(n : ℝ) * y)),
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem exp_two_collarLogScale (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (x : E n) :
    Real.exp (2 * collarLogScale C m s x) = Real.exp (2 * (C.ε * x C.vert)) * C.r m s x ^ 2 := by
  rw [collarLogScale, mul_add, Real.exp_add]
  congr 1
  rw [two_mul, Real.exp_add, Collar.vr, Real.exp_log (D1.cc_r_pos C m hs x), pow_two]

theorem exp_collarLogScale_endpoint_bounds (K : ℕ → ℝ) (C : Collar n)
    (hC : C.Bounded K) (m : ℕ) {s : ℝ} (hs : 0 < s) {p : P n}
    (hx : p.1 ∈ C.Ω) (hy : p.2 ∈ C.Ω)
    (hxy : C.r m s p.1 ≤ Real.exp 2 * C.r m s p.2)
    (hyx : C.r m s p.2 ≤ Real.exp 2 * C.r m s p.1) :
    let P₀ := Real.exp (2 * K 0 ^ 2 + 4)
    let r := C.r m s p.2
    let b := collarLogScale C m s
    (r ^ 2 ≤ P₀ * Real.exp (2 * b p.1) ∧ Real.exp (2 * b p.1) ≤ P₀ * r ^ 2) ∧
    (r ^ 2 ≤ P₀ * Real.exp (2 * b p.2) ∧ Real.exp (2 * b p.2) ≤ P₀ * r ^ 2) := by
  dsimp only
  have hεK := hC.2.2.2.2.2.2.1
  have hK := C.ε_pos.trans_le hεK
  have hE (x : E n) (hx : x ∈ C.Ω) :
      Real.exp (-(2 * K 0 ^ 2)) ≤ Real.exp (2 * (C.ε * x C.vert)) ∧
      Real.exp (2 * (C.ε * x C.vert)) ≤ Real.exp (2 * K 0 ^ 2) := by
    have h := Construct.abs_apply_le_of_mem_ball (hC.2.2.2.2.2.1 hx) C.vert
    have h' : |C.ε * x C.vert| ≤ K 0 ^ 2 := by
      rw [abs_mul, abs_of_pos C.ε_pos, pow_two]
      exact mul_le_mul hεK h (abs_nonneg _) hK.le
    exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp h').1]),
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp h').2])⟩
  have hr (x : E n) := D1.cc_r_pos C m hs x
  have hP : Real.exp (2 * K 0 ^ 2 + 4) = Real.exp (2 * K 0 ^ 2) * (Real.exp 2) ^ 2 := by
    rw [Real.exp_add, pow_two (Real.exp 2), ← Real.exp_add (2 : ℝ) 2]
    norm_num
  have hlow (x : E n) (hx : x ∈ C.Ω) :
      C.r m s x ^ 2 ≤ Real.exp (2 * K 0 ^ 2) * Real.exp (2 * collarLogScale C m s x) := by
    rw [exp_two_collarLogScale C m hs, ← mul_assoc]
    have hh := mul_le_mul_of_nonneg_left (hE x hx).1 (Real.exp_pos (2 * K 0 ^ 2)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
    simpa using mul_le_mul_of_nonneg_right hh (sq_nonneg (C.r m s x))
  have hup (x : E n) (hx : x ∈ C.Ω) :
      Real.exp (2 * collarLogScale C m s x) ≤ Real.exp (2 * K 0 ^ 2) * C.r m s x ^ 2 := by
    rw [exp_two_collarLogScale C m hs]
    exact mul_le_mul_of_nonneg_right (hE x hx).2 (sq_nonneg _)
  constructor
  · constructor
    · calc
        C.r m s p.2 ^ 2 ≤ (Real.exp 2 * C.r m s p.1) ^ 2 := pow_le_pow_left₀ (hr _).le hyx 2
        _ ≤ Real.exp (2 * K 0 ^ 2 + 4) * Real.exp (2 * collarLogScale C m s p.1) := by
          rw [hP, mul_pow]
          rw [mul_comm (Real.exp (2 * K 0 ^ 2)) ((Real.exp 2) ^ 2), mul_assoc]
          exact mul_le_mul_of_nonneg_left (hlow _ hx) (sq_nonneg _)
    · calc
        Real.exp (2 * collarLogScale C m s p.1) ≤ Real.exp (2 * K 0 ^ 2) * C.r m s p.1 ^ 2 := hup _ hx
        _ ≤ Real.exp (2 * K 0 ^ 2 + 4) * C.r m s p.2 ^ 2 := by
          rw [hP, mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr _).le hxy 2) (Real.exp_pos _).le
  · have hP' : Real.exp (2 * K 0 ^ 2) ≤ Real.exp (2 * K 0 ^ 2 + 4) := by
      apply Real.exp_le_exp.mpr
      linarith
    exact ⟨(hlow _ hy).trans (mul_le_mul_of_nonneg_right hP' (Real.exp_pos _).le),
      (hup _ hy).trans (mul_le_mul_of_nonneg_right hP' (sq_nonneg _))⟩

end LocalCalderon.Thm21.Geom.Energy
