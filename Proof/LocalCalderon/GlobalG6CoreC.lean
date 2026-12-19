module

public import Proof.LocalCalderon.GlobalG6Core
public import Proof.LocalCalderon.WeakGreenHalf
public import Proof.LocalCalderon.TransportGlue
import Mathlib

/-! **Complex Euclidean core of G6.** The real core applied to real and imaginary parts: a
complex weak solution of `-∂ᵢ(aᵢⱼ ∂ⱼ u) = G` with real smooth positive-definite coefficients and
zero face trace has weak second partials on a relatively open subset of the half-space. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G6
open Set MeasureTheory Filter TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

local notation "J" => 𝓡∂ n

theorem integrable_of_memLp_compact {F : Type*} [NormedAddCommGroup F] {K : Set (E n)}
    (hK : IsCompact K) {f : E n → F} (hf : MemLp f 2 (volume.restrict K))
    (hz : ∀ y ∉ K, f y = 0) : Integrable f := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have : IntegrableOn f K := hf.integrable one_le_two
  exact this.integrable_of_forall_notMem_eq_zero hz

theorem localL2_clm {T : Set (E n)} {u : E n → ℂ} (hu : LocalL2 T u) (L : ℂ →L[ℝ] ℝ) :
    LocalL2 T (fun y => L (u y)) := fun K hK hKc => L.comp_memLp' (hu K hK hKc)

theorem weakPartial_clm {T : Set (E n)} {i : Fin n} {u v : E n → ℂ} (h : WeakPartial T i u v)
    (L : ℂ →L[ℝ] ℝ) : WeakPartial T i (fun y => L (u y)) (fun y => L (v y)) :=
  ⟨localL2_clm h.1 L, h.2.clm_comp L⟩

theorem byParts_clm {T : Set (E n)} (hT : RelOpen T) {i : Fin n} {u v : E n → ℂ}
    (hu : LocalL2 T u) (hv : LocalL2 T v) (h : ByParts T i u v) (L : ℂ →L[ℝ] ℝ) :
    ByParts T i (fun y => L (u y)) (fun y => L (v y)) := by
  intro φ hφ hc hs
  have h1 : IntegrableOn (fun y => partialD i φ y • u y) T :=
    integrableOn_smul_of_localL2 hT (ZeroExtData.continuous_fderiv_apply hφ (axis i))
      (hc.fderiv_apply (𝕜 := ℝ) (axis i)) (((inter_subset_inter_left _
        (tsupport_fderiv_apply_subset ℝ (axis i)))).trans hs) hu
  have h2 : IntegrableOn (fun y => φ y • v y) T :=
    integrableOn_smul_of_localL2 hT hφ.continuous hc hs hv
  have e := h φ hφ hc hs
  calc ∫ y in T, partialD i φ y • L (u y) = ∫ y in T, L (partialD i φ y • u y) := by
        simp only [map_smul]
    _ = L (∫ y in T, partialD i φ y • u y) := L.integral_comp_comm h1
    _ = L (-(∫ y in T, φ y • v y)) := by rw [e]
    _ = -(∫ y in T, φ y • L (v y)) := by
        rw [map_neg, ← L.integral_comp_comm h2]
        simp only [map_smul]

/-- The real equation for `L ∘ u` from the complex one. -/
theorem heq_clm {O : Set (E n)} {d : Fin n → E n → ℂ} (hd : ∀ i, LocalL2 (O ∩ range J) (d i))
    {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, ContinuousOn (fun y => a y i j) (O ∩ range J)) {G : E n → ℂ}
    (hG : LocalL2 (O ∩ range J) G) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ O ∩ {y | 0 < y 0})
    (heq : ∫ y, ∑ i, ∑ j, ((a y i j : ℝ) : ℂ) * ((fderiv ℝ φ y (axis i) : ℝ) * d j y) =
      ∫ y, G y * (φ y : ℂ)) (L : ℂ →L[ℝ] ℝ) :
    ∫ y, ∑ i, ∑ j, a y i j * (fderiv ℝ φ y (axis i) * L (d j y)) = ∫ y, L (G y) * φ y := by
  set K := tsupport φ with hK
  have hKc : IsCompact K := hc.isCompact
  have hKT : K ⊆ O ∩ range J := fun y hy =>
    ⟨(hs hy).1, mem_range_iff.2 (le_of_lt (hs hy).2)⟩
  have hint1 : Integrable (fun y => ∑ i, ∑ j, ((a y i j : ℝ) : ℂ) *
      ((fderiv ℝ φ y (axis i) : ℝ) * d j y)) := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    refine integrable_of_memLp_compact hKc ?_ ?_
    · have hcont : ContinuousOn (fun y => a y i j * fderiv ℝ φ y (axis i)) (O ∩ range J) :=
        (ha i j).mul (ZeroExtData.continuous_fderiv_apply hφ (axis i)).continuousOn
      have := LocalL2.smul_continuousOn hcont (hd j) K hKT hKc
      convert this using 2 with y
      rw [Complex.real_smul]
      push_cast
      ring
    · intro y hy
      simp [fderiv_of_notMem_tsupport ℝ hy]
  have hint2 : Integrable (fun y => G y * (φ y : ℂ)) := by
    refine integrable_of_memLp_compact hKc ?_ ?_
    · have := LocalL2.smul_continuousOn hφ.continuous.continuousOn hG K hKT hKc
      convert this using 2 with y
      rw [Complex.real_smul, mul_comm]
    · intro y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have e1 := congrArg L heq
  rw [← L.integral_comp_comm hint1, ← L.integral_comp_comm hint2] at e1
  have p1 : ∀ y, L (∑ i, ∑ j, ((a y i j : ℝ) : ℂ) * ((fderiv ℝ φ y (axis i) : ℝ) * d j y)) =
      ∑ i, ∑ j, a y i j * (fderiv ℝ φ y (axis i) * L (d j y)) := by
    intro y
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.real_smul, map_smul,
      smul_eq_mul, mul_assoc]
  have p2 : ∀ y, L (G y * (φ y : ℂ)) = L (G y) * φ y := by
    intro y
    rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  simp only [p1, p2] at e1
  exact e1

/-- Hypotheses of the complex core at a point. -/
theorem core_complex_local {O : Set (E n)} (hO : IsOpen O) {u : E n → ℂ} {d : Fin n → E n → ℂ}
    (hu : LocalL2 (O ∩ range J) u) (hd : ∀ i, WeakPartial (O ∩ range J) i u (d i))
    (hb : ByParts (O ∩ range J) 0 u (d 0)) {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => a y i j) (O ∩ range J))
    (hpos : ∀ y ∈ O ∩ range J, (a y).PosDef) {G : E n → ℂ} (hG : LocalL2 (O ∩ range J) G)
    (heq : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O ∩ {y | 0 < y 0} →
      ∫ y, ∑ i, ∑ j, ((a y i j : ℝ) : ℂ) * ((fderiv ℝ φ y (axis i) : ℝ) * d j y) =
        ∫ y, G y * (φ y : ℂ))
    {y₀ : E n} (hy₀ : y₀ ∈ O ∩ range J) :
    ∃ r : ℝ, 0 < r ∧ ball y₀ r ∩ range J ⊆ O ∩ range J ∧ ∀ i j, ∃ z : E n → ℂ,
      MemLp z 2 (volume.restrict (ball y₀ r ∩ range J)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨ball y₀ r ∩ {y | 0 < y 0}, isOpen_ball.inter isOpen_pos⟩
        (d i) z (axis j) := by
  have hT : RelOpen (O ∩ range J) := ⟨O, hO, rfl⟩
  have hreal : ∀ L : ℂ →L[ℝ] ℝ, ∃ r : ℝ, 0 < r ∧ ball y₀ r ∩ range J ⊆ O ∩ range J ∧
      ∀ i j, ∃ z : E n → ℝ, MemLp z 2 (volume.restrict (ball y₀ r ∩ range J)) ∧
        TauCeti.HasWeakLineDerivOn volume
          ⟨ball y₀ r ∩ {y | 0 < y 0}, isOpen_ball.inter isOpen_pos⟩
          (fun y => L (d i y)) z (axis j) := fun L =>
    core_real hO (localL2_clm hu L) (fun i => weakPartial_clm (hd i) L)
      (byParts_clm hT hu (hd 0).1 hb L) ha hpos (localL2_clm hG L)
      (fun φ hφ hc hs => heq_clm (fun i => (hd i).1) (fun i j => (ha i j).continuousOn) hG hφ hc
        hs (heq φ hφ hc hs) L) hy₀
  obtain ⟨r1, hr1, hs1, h1⟩ := hreal Complex.reCLM
  obtain ⟨r2, hr2, hs2, h2⟩ := hreal Complex.imCLM
  have hb1 : ball y₀ (min r1 r2) ⊆ ball y₀ r1 := ball_subset_ball (min_le_left _ _)
  have hb2 : ball y₀ (min r1 r2) ⊆ ball y₀ r2 := ball_subset_ball (min_le_right _ _)
  refine ⟨min r1 r2, lt_min hr1 hr2, (inter_subset_inter_left _ hb1).trans hs1,
    fun i j => ?_⟩
  obtain ⟨z1, hm1, hw1⟩ := h1 i j
  obtain ⟨z2, hm2, hw2⟩ := h2 i j
  have hle1 : (⟨ball y₀ (min r1 r2) ∩ {y | 0 < y 0}, isOpen_ball.inter isOpen_pos⟩ : Opens (E n))
      ≤ ⟨ball y₀ r1 ∩ {y | 0 < y 0}, isOpen_ball.inter isOpen_pos⟩ :=
    inter_subset_inter_left _ hb1
  have hle2 : (⟨ball y₀ (min r1 r2) ∩ {y | 0 < y 0}, isOpen_ball.inter isOpen_pos⟩ : Opens (E n))
      ≤ ⟨ball y₀ r2 ∩ {y | 0 < y 0}, isOpen_ball.inter isOpen_pos⟩ :=
    inter_subset_inter_left _ hb2
  refine ⟨(fun y => (z1 y : ℂ)) + Complex.I • (fun y => (z2 y : ℂ)), ?_, ?_⟩
  · exact (Complex.ofRealCLM.comp_memLp' (hm1.mono_measure
      (Measure.restrict_mono (inter_subset_inter_left _ hb1) le_rfl))).add
      ((Complex.ofRealCLM.comp_memLp' (hm2.mono_measure
        (Measure.restrict_mono (inter_subset_inter_left _ hb2) le_rfl))).const_smul Complex.I)
  · have g1 := (hw1.mono hle1).clm_comp Complex.ofRealCLM
    have g2 := ((hw2.mono hle2).clm_comp Complex.ofRealCLM).const_smul Complex.I
    refine ((g1.add g2).congr_ae (Eventually.of_forall fun y => ?_)).congr_ae_deriv
      (Eventually.of_forall fun y => ?_)
    · simp only [Pi.add_apply, Pi.smul_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, smul_eq_mul]
      rw [mul_comm]; exact Complex.re_add_im (d i y)
    · rfl

/-- **Complex Euclidean core.** Weak second partials on `O ∩ range J`. -/
theorem core_complex {O : Set (E n)} (hO : IsOpen O) {u : E n → ℂ} {d : Fin n → E n → ℂ}
    (hu : LocalL2 (O ∩ range J) u) (hd : ∀ i, WeakPartial (O ∩ range J) i u (d i))
    (hb : ByParts (O ∩ range J) 0 u (d 0)) {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => a y i j) (O ∩ range J))
    (hpos : ∀ y ∈ O ∩ range J, (a y).PosDef) {G : E n → ℂ} (hG : LocalL2 (O ∩ range J) G)
    (heq : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O ∩ {y | 0 < y 0} →
      ∫ y, ∑ i, ∑ j, ((a y i j : ℝ) : ℂ) * ((fderiv ℝ φ y (axis i) : ℝ) * d j y) =
        ∫ y, G y * (φ y : ℂ)) (i j : Fin n) :
    ∃ w, WeakPartial (O ∩ range J) j (d i) w :=
  weakPartial_of_local ⟨O, hO, rfl⟩ fun y hy => by
    obtain ⟨r, hr, hs, h⟩ := core_complex_local hO hu hd hb ha hpos hG heq hy
    obtain ⟨z, hz1, hz2⟩ := h i j
    exact ⟨r, hr, hs, z, hz1, hz2⟩

end LocalCalderon.G6
