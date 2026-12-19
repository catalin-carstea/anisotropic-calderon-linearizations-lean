module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ENodeE6II
public import Proof.LocalCalderon.InteriorH2Setup
import Mathlib

/-! # E6 (iii), calculus layer: Leibniz rule for the transposed operator, monomials, and
integrability of products of `L²_loc` coefficients with test functions. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace ENodeE6

theorem d1_mul {n : ℕ} {F u : E n → ℂ} {x : E n} (hF : DifferentiableAt ℝ F x)
    (hu : DifferentiableAt ℝ u x) (i : Fin n) :
    d1 (fun z => F z * u z) i x = d1 F i x * u x + F x * d1 u i x := by
  unfold d1
  have h : fderiv ℝ (fun z => F z * u z) x = _ := (hF.hasFDerivAt.mul hu.hasFDerivAt).fderiv
  rw [h]
  simp
  ring

theorem d1_mul_fun {n : ℕ} {F u : E n → ℂ} (hF : Differentiable ℝ F)
    (hu : Differentiable ℝ u) (i : Fin n) :
    (fun x => d1 (fun z => F z * u z) i x) = fun x => d1 F i x * u x + F x * d1 u i x := by
  funext x; exact d1_mul (hF x) (hu x) i

theorem contDiff_d1 {n : ℕ} {F : E n → ℂ} {k : ℕ} (hF : ContDiff ℝ (k + 1 : ℕ) F) (i : Fin n) :
    ContDiff ℝ k (fun x => d1 F i x) := by
  unfold d1
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem d2_mul {n : ℕ} {F u : E n → ℂ} (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 2 u) (x : E n)
    (i k : Fin n) :
    d2 (fun z => F z * u z) i k x = d2 F i k x * u x + d1 F k x * d1 u i x +
      d1 F i x * d1 u k x + F x * d2 u i k x := by
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have e : d2 (fun z => F z * u z) i k x = d1 (fun z => d1 (fun z => F z * u z) k z) i x := rfl
  rw [e, d1_mul_fun hF1 hu1 k]
  have hdF : Differentiable ℝ (fun z => d1 F k z) :=
    (contDiff_d1 (k := 1) (by simpa using hF) k).differentiable (by norm_num)
  have hdu : Differentiable ℝ (fun z => d1 u k z) :=
    (contDiff_d1 (k := 1) (by simpa using hu) k).differentiable (by norm_num)
  have := d1_mul (F := fun z => d1 F k z) (u := u) (x := x) (hdF x) (hu1 x) i
  have h2 := d1_mul (F := F) (u := fun z => d1 u k z) (x := x) (hF1 x) (hdu x) i
  have hs : d1 (fun z => d1 F k z * u z + F z * d1 u k z) i x =
      d1 (fun z => d1 F k z * u z) i x + d1 (fun z => F z * d1 u k z) i x := by
    show (fderiv ℝ (fun z => d1 F k z * u z + F z * d1 u k z) x) (axis i) =
      (fderiv ℝ (fun z => d1 F k z * u z) x) (axis i) +
        (fderiv ℝ (fun z => F z * d1 u k z) x) (axis i)
    have h : fderiv ℝ (fun z => d1 F k z * u z + F z * d1 u k z) x = _ :=
      (((hdF x).mul (hu1 x)).hasFDerivAt.add ((hF1 x).mul (hdu x)).hasFDerivAt).fderiv
    have h1 : fderiv ℝ (fun z => d1 F k z * u z) x = _ := ((hdF x).mul (hu1 x)).hasFDerivAt.fderiv
    have h2 : fderiv ℝ (fun z => F z * d1 u k z) x = _ := ((hF1 x).mul (hdu x)).hasFDerivAt.fderiv
    rw [h, h1, h2]
    rfl
  rw [hs, this, h2]
  simp only [d2, d1]
  ring

theorem appT_mul {n : ℕ} (L : Op n) {F φ : E n → ℂ} (hF : ContDiff ℝ 2 F)
    (hu : ∀ i k, ContDiff ℝ 2 (fun z => L.a z i k * φ z))
    (hw : ∀ i, ContDiff ℝ 2 (fun z => L.b z i * φ z)) (x : E n) :
    L.appT (fun z => F z * φ z) x = F x * L.appT φ x -
      (∑ i, ∑ k, (d2 F i k x * (L.a x i k * φ x) +
        d1 F k x * d1 (fun z => L.a z i k * φ z) i x +
        d1 F i x * d1 (fun z => L.a z i k * φ z) k x)) -
      ∑ i, d1 F i x * (L.b x i * φ x) := by
  have e1 : ∀ i k, d2 (fun z => L.a z i k * (F z * φ z)) i k x =
      d2 F i k x * (L.a x i k * φ x) + d1 F k x * d1 (fun z => L.a z i k * φ z) i x +
        d1 F i x * d1 (fun z => L.a z i k * φ z) k x +
        F x * d2 (fun z => L.a z i k * φ z) i k x := by
    intro i k
    have : (fun z => L.a z i k * (F z * φ z)) = fun z => F z * (L.a z i k * φ z) := by
      funext z; ring
    rw [this]
    exact d2_mul hF (hu i k) x i k
  have e2 : ∀ i, d1 (fun z => L.b z i * (F z * φ z)) i x =
      d1 F i x * (L.b x i * φ x) + F x * d1 (fun z => L.b z i * φ z) i x := by
    intro i
    have : (fun z => L.b z i * (F z * φ z)) = fun z => F z * (L.b z i * φ z) := by
      funext z; ring
    rw [this]
    have := d1_mul (F := F) (u := fun z => L.b z i * φ z) (x := x)
      (hF.differentiable (by norm_num) x) ((hw i).differentiable (by norm_num) x) i
    rw [this]
  have h1 : ∑ i, ∑ k, F x * d2 (fun z => L.a z i k * φ z) i k x =
      F x * ∑ i, ∑ k, d2 (fun z => L.a z i k * φ z) i k x := by simp [Finset.mul_sum]
  have h2 : ∑ i, F x * d1 (fun z => L.b z i * φ z) i x =
      F x * ∑ i, d1 (fun z => L.b z i * φ z) i x := by simp [Finset.mul_sum]
  simp only [Op.appT, e1, e2, Finset.sum_add_distrib, h1, h2]
  ring


theorem d1_lin {n : ℕ} (a k : Fin n) (x : E n) :
    d1 (fun z => lin a z) k x = if a = k then 1 else 0 := by
  unfold d1
  rw [(lin a).fderiv, lin_axis]

theorem d2_lin {n : ℕ} (a i k : Fin n) (x : E n) : d2 (fun z => lin a z) i k x = 0 := by
  unfold d2
  have : (fun z => fderiv ℝ (fun z => lin a z) z (axis k)) = fun _ => (if a = k then (1:ℂ) else 0) := by
    funext z; rw [(lin a).fderiv, lin_axis]
  rw [this]; simp

theorem d1_one {n : ℕ} (k : Fin n) (x : E n) : d1 (fun _ : E n => (1 : ℂ)) k x = 0 := by
  simp [d1]

theorem d2_one {n : ℕ} (i k : Fin n) (x : E n) : d2 (fun _ : E n => (1 : ℂ)) i k x = 0 := by
  simp [d2]

theorem d1_quad {n : ℕ} (a b k : Fin n) (x : E n) :
    d1 (quad a b) k x = (if a = k then 1 else 0) * lin b x + lin a x * (if b = k then 1 else 0) := by
  have h1 : HasFDerivAt (quad a b) (lin a x • lin b + lin b x • lin a) x :=
    (lin a).hasFDerivAt.mul (lin b).hasFDerivAt
  unfold d1
  rw [h1.fderiv]
  simp [lin_axis]
  ring

theorem contDiff_lin {n : ℕ} (a : Fin n) : ContDiff ℝ ∞ (fun z : E n => lin a z) :=
  (lin a).contDiff

theorem contDiff_quad {n : ℕ} (a b : Fin n) : ContDiff ℝ ∞ (quad a b) :=
  (lin a).contDiff.mul (lin b).contDiff

theorem mono_lin {n : ℕ} (a : Fin n) : mono (Pi.single a 1 : Fin n → ℕ) = fun z => lin a z := by
  funext x
  simp [mono, lin, Pi.single_apply, pow_ite]

theorem mono_zero {n : ℕ} : mono (0 : Fin n → ℕ) = fun _ => (1 : ℂ) := by
  funext x; simp [mono]


theorem fderiv_fderiv_axis {n : ℕ} {F : E n → ℂ} (hF : ContDiff ℝ 2 F) (x : E n) (i k : Fin n) :
    fderiv ℝ (fderiv ℝ F) x (axis i) (axis k) = d2 F i k x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (axis k) x)
  unfold d2
  have h2 : fderiv ℝ (fun z => fderiv ℝ F z (axis k)) x = _ := this.fderiv
  rw [h2]
  simp

theorem app_eq {n : ℕ} (L : Op n) {F : E n → ℂ} (hF : ContDiff ℝ 2 F) (x : E n) :
    L.app F x = -(∑ i, ∑ k, L.a x i k * d2 F i k x) + ∑ i, L.b x i * d1 F i x + L.c x * F x := by
  unfold Op.app Op.jet
  simp only [fderiv_fderiv_axis hF x]
  rfl


theorem contDiff_ts_mul {O : Set (E n)} (hO : IsOpen O) {a φ : E n → ℂ}
    (ha : ContDiffOn ℝ ∞ a O) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ O) :
    ContDiff ℝ ∞ (fun z => a z * φ z) := by
  refine LocalCalderon.Thm21.IH.contDiff_of_ts hO (ha.mul hφ.contDiffOn) ?_
  exact (tsupport_mul_subset_right (f := a) (g := φ)).trans hs

theorem fderiv_eq_zero_off {u : E n → ℂ} {S : Set (E n)} (hS : IsClosed S)
    (hu : ∀ z ∉ S, u z = 0) {x : E n} (hx : x ∉ S) : fderiv ℝ u x = 0 := by
  have : u =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    filter_upwards [hS.isOpen_compl.mem_nhds hx] with z hz using hu z hz
  rw [this.fderiv_eq]; simp

theorem d1_eq_zero_off {u : E n → ℂ} {S : Set (E n)} (hS : IsClosed S)
    (hu : ∀ z ∉ S, u z = 0) {x : E n} (hx : x ∉ S) (i : Fin n) : d1 u i x = 0 := by
  simp [d1, fderiv_eq_zero_off hS hu hx]

theorem d2_eq_zero_off {u : E n → ℂ} {S : Set (E n)} (hS : IsClosed S)
    (hu : ∀ z ∉ S, u z = 0) {x : E n} (hx : x ∉ S) (i k : Fin n) : d2 u i k x = 0 := by
  have : (fun z => fderiv ℝ u z (axis k)) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    filter_upwards [hS.isOpen_compl.mem_nhds hx] with z hz
    simp [fderiv_eq_zero_off hS hu hz]
  unfold d2
  rw [this.fderiv_eq]; simp

theorem continuous_d1 {u : E n → ℂ} (hu : ContDiff ℝ 1 u) (i : Fin n) : Continuous (d1 u i) := by
  have := contDiff_d1 (k := 0) (by simpa using hu) i
  exact this.continuous

theorem continuous_d2 {u : E n → ℂ} (hu : ContDiff ℝ 2 u) (i k : Fin n) :
    Continuous (d2 u i k) := by
  have h1 : ContDiff ℝ 1 (fun z => d1 u k z) := contDiff_d1 (k := 1) (by simpa using hu) k
  exact continuous_d1 h1 i

/-- Finite-measure helper -/
theorem isFiniteMeasure_restrict_of_isCompact {K : Set (E n)} (hK : IsCompact K) :
    IsFiniteMeasure (volume.restrict K) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩

theorem memLp_top_of_continuousOn {K : Set (E n)} (hKc : IsCompact K) {G : E n → ℂ}
    (hG : ContinuousOn G K) : MemLp G ⊤ (volume.restrict K) := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hG
  have := isFiniteMeasure_restrict_of_isCompact hKc
  exact MemLp.of_bound (hG.aestronglyMeasurable hKm) C
    ((ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx => hC x hx))

theorem memLp_top_cmul {K : Set (E n)} (hKc : IsCompact K) {c φ : E n → ℂ}
    (hc : MemLp c ⊤ (volume.restrict K)) (hφ : ContinuousOn φ K) :
    MemLp (fun p => φ p * c p) ⊤ (volume.restrict K) := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hφ
  have h1 : MemLp (fun x => ((|C| : ℝ) : ℂ) * c x) ⊤ (volume.restrict K) := hc.const_mul _
  refine h1.of_le ((hφ.aestronglyMeasurable hKm).mul hc.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (((hC x hx).trans (le_abs_self C)).trans_eq (abs_abs C).symm)
    (norm_nonneg _)

/-- `L²` times bounded, supported in a compact set: integrable. -/
theorem integrable_L2_mul {K : Set (E n)} (hK : IsCompact K) {b w : E n → ℂ}
    (hb : MemLp b 2 (volume.restrict K)) (hw : MemLp w ⊤ (volume.restrict K))
    (h0 : ∀ x ∉ K, b x * w x = 0) : Integrable (fun x => b x * w x) := by
  have := isFiniteMeasure_restrict_of_isCompact hK
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict K), ‖w x‖ ≤ C := by
    have hfin : eLpNormEssSup w (volume.restrict K) ≠ ⊤ := by
      have := hw.eLpNorm_lt_top
      rw [eLpNorm_exponent_top hw.aestronglyMeasurable] at this
      exact this.ne
    refine ⟨(eLpNormEssSup w (volume.restrict K)).toReal, ?_⟩
    filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := volume.restrict K)] with x hx
    have := ENNReal.toReal_mono hfin hx
    simpa using this
  have hbi : Integrable b (volume.restrict K) := hb.integrable one_le_two
  have h1 : Integrable (fun x => w x * b x) (volume.restrict K) :=
    hbi.bdd_mul hw.aestronglyMeasurable hC
  have h2 : Integrable (fun x => b x * w x) (volume.restrict K) := by
    simpa [mul_comm] using h1
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h2
  intro p hp
  by_contra hpK
  exact hp (h0 p hpK)

theorem appT_eq_cont_add (L : Op n) (φ : E n → ℂ) :
    L.appT φ = fun x => (-(∑ i, ∑ k, d2 (fun z => L.a z i k * φ z) i k x) -
      ∑ i, d1 (fun z => L.b z i * φ z) i x) + φ x * L.c x := by
  funext x; simp only [Op.appT]; ring

theorem continuous_appT_part (L : Op n) {φ : E n → ℂ}
    (hu : ∀ i k, ContDiff ℝ 2 (fun z => L.a z i k * φ z))
    (hw : ∀ i, ContDiff ℝ 1 (fun z => L.b z i * φ z)) :
    Continuous (fun x => -(∑ i, ∑ k, d2 (fun z => L.a z i k * φ z) i k x) -
      ∑ i, d1 (fun z => L.b z i * φ z) i x) := by
  refine Continuous.sub (Continuous.neg ?_) ?_
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      continuous_d2 (hu i k) i k
  · exact continuous_finsetSum _ fun i _ => continuous_d1 (hw i) i

theorem contDiff_coeffs (L : Op n) {Ω : Opens (E n)} (hL : L.Admissible (Ω : Set (E n)))
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    (∀ i k, ContDiff ℝ ∞ (fun z => L.a z i k * φ z)) ∧
      ∀ i, ContDiff ℝ ∞ (fun z => L.b z i * φ z) :=
  ⟨fun i k => contDiff_ts_mul Ω.isOpen (hL.1 i k) hφ hs,
   fun i => contDiff_ts_mul Ω.isOpen (hL.2.1 i) hφ hs⟩

theorem memLp_top_appT (L : Op n) {Ω : Opens (E n)} (hL : L.Admissible (Ω : Set (E n)))
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    MemLp (L.appT φ) ⊤ (volume.restrict (tsupport φ)) := by
  obtain ⟨hu, hw⟩ := contDiff_coeffs L hL hφ hs
  have hK : IsCompact (tsupport φ) := hc
  rw [appT_eq_cont_add]
  refine MemLp.add (memLp_top_of_continuousOn hK
    (continuous_appT_part L (fun i k => (hu i k).of_le (by simp))
      (fun i => (hw i).of_le (by simp))).continuousOn) ?_
  exact memLp_top_cmul hK (hL.2.2.1 (tsupport φ) hs hK) hφ.continuous.continuousOn

theorem memLp_top_app (L : Op n) {Ω : Opens (E n)} (hL : L.Admissible (Ω : Set (E n)))
    {K : Set (E n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {F : E n → ℂ} (hF : ContDiff ℝ ∞ F) :
    MemLp (L.app F) ⊤ (volume.restrict K) := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by simp)
  have e : L.app F = fun x => (-(∑ i, ∑ k, L.a x i k * d2 F i k x) + ∑ i, L.b x i * d1 F i x) +
      F x * L.c x := by
    funext x; rw [app_eq L hF2 x]; ring
  rw [e]
  have hac : ∀ i k, ContinuousOn (fun x => L.a x i k) K := fun i k =>
    (hL.1 i k).continuousOn.mono hKΩ
  have hbc : ∀ i, ContinuousOn (fun x => L.b x i) K := fun i =>
    (hL.2.1 i).continuousOn.mono hKΩ
  have hmain : ContinuousOn (fun x => -(∑ i, ∑ k, L.a x i k * d2 F i k x) +
      ∑ i, L.b x i * d1 F i x) K := by
    refine ContinuousOn.add (ContinuousOn.neg ?_) ?_
    · exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ =>
        (hac i k).mul (continuous_d2 hF2 i k).continuousOn
    · exact continuousOn_finsetSum _ fun i _ =>
        (hbc i).mul (continuous_d1 (hF.of_le (by simp)) i).continuousOn
  exact (memLp_top_of_continuousOn hK hmain).add
    (memLp_top_cmul hK (hL.2.2.1 K hKΩ hK) hF.continuous.continuousOn)

/-- The first-order commutator term in `L.appT (F φ) = F · L.appT φ - Nf L F φ`. -/
def Nf (L : Op n) (F φ : E n → ℂ) (x : E n) : ℂ :=
  (∑ i, ∑ k, (d2 F i k x * (L.a x i k * φ x) +
    d1 F k x * d1 (fun z => L.a z i k * φ z) i x +
    d1 F i x * d1 (fun z => L.a z i k * φ z) k x)) +
  ∑ i, d1 F i x * (L.b x i * φ x)

theorem appT_mul' (L : Op n) {F φ : E n → ℂ} (hF : ContDiff ℝ 2 F)
    (hu : ∀ i k, ContDiff ℝ 2 (fun z => L.a z i k * φ z))
    (hw : ∀ i, ContDiff ℝ 2 (fun z => L.b z i * φ z)) (x : E n) :
    L.appT (fun z => F z * φ z) x = F x * L.appT φ x - Nf L F φ x := by
  rw [appT_mul L hF hu hw x]; unfold Nf; ring

theorem Nf_lin (L : Op n) (j : Fin n) (φ : E n → ℂ) (x : E n) :
    Nf L (fun z => lin j z) φ x = (∑ i, d1 (fun z => L.a z i j * φ z) i x) +
      (∑ k, d1 (fun z => L.a z j k * φ z) k x) + L.b x j * φ x := by
  simp only [Nf, d2_lin, d1_lin]
  simp [Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq]

theorem Nf_quad (L : Op n) (a b : Fin n) (φ : E n → ℂ) (x : E n) :
    Nf L (quad a b) φ x = (L.a x a b + L.a x b a) * φ x + lin b x * Nf L (fun z => lin a z) φ x +
      lin a x * Nf L (fun z => lin b z) φ x := by
  simp only [Nf, d2_quad, d1_quad, d2_lin, d1_lin]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
    one_mul, mul_one, Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, zero_mul]
  ring

theorem appT_eq_zero_off (L : Op n) {Ω : Opens (E n)} (hL : L.Admissible (Ω : Set (E n)))
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) {x : E n}
    (hx : x ∉ tsupport φ) : L.appT φ x = 0 := by
  obtain ⟨hu, hw⟩ := contDiff_coeffs L hL hφ hs
  have hz : ∀ z ∉ tsupport φ, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have h1 : ∀ i k, d2 (fun z => L.a z i k * φ z) i k x = 0 := fun i k =>
    d2_eq_zero_off (isClosed_tsupport φ) (fun z hzz => by simp [hz z hzz]) hx i k
  have h2 : ∀ i, d1 (fun z => L.b z i * φ z) i x = 0 := fun i =>
    d1_eq_zero_off (isClosed_tsupport φ) (fun z hzz => by simp [hz z hzz]) hx i
  simp [Op.appT, h1, h2, hz x hx]

/-- Test functions supported in `V`. -/
def Tst (V : Set (E n)) (φ : E n → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ V

theorem Tst.mul_smooth {V : Set (E n)} {φ F : E n → ℂ} (hφ : Tst V φ) (hF : ContDiff ℝ ∞ F) :
    Tst V (fun z => F z * φ z) :=
  ⟨hF.mul hφ.1, hφ.2.1.mul_left, (tsupport_mul_subset_right (f := F) (g := φ)).trans hφ.2.2⟩

/-- The integrand of `ℰ F φ`. -/
def Gint (L₁ L₂ : Op n) (Jf b₀ a₀ F φ : E n → ℂ) (x : E n) : ℂ :=
  Jf x * F x * φ x + b₀ x * F x * L₁.appT φ x + L₂.app F x * (-(a₀ x * φ x))

/-- Standing hypotheses of the core computation. -/
structure Core (L₁ L₂ : Op n) (Ω : Opens (E n)) (V : Set (E n)) (Jf b₀ a₀ : E n → ℂ) : Prop where
  hL₁ : L₁.Admissible (Ω : Set (E n))
  hL₂ : L₂.Admissible (Ω : Set (E n))
  hVΩ : V ⊆ Ω
  hJf : ∀ K ⊆ V, IsCompact K → MemLp Jf 2 (volume.restrict K)
  hb : ∀ K ⊆ V, IsCompact K → MemLp b₀ 2 (volume.restrict K)
  ha : ∀ K ⊆ V, IsCompact K → MemLp a₀ 2 (volume.restrict K)

namespace Core
variable {L₁ L₂ : Op n} {Ω : Opens (E n)} {V : Set (E n)} {Jf b₀ a₀ : E n → ℂ}

theorem integrable1 (h : Core L₁ L₂ Ω V Jf b₀ a₀) {F φ : E n → ℂ} (hF : ContDiff ℝ ∞ F)
    (hφ : Tst V φ) : Integrable (fun x => Jf x * F x * φ x) := by
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have := integrable_L2_mul hK (h.hJf _ hφ.2.2 hK)
    (memLp_top_of_continuousOn hK (hF.continuous.mul hφ.1.continuous).continuousOn)
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  simpa [mul_assoc] using this

theorem integrable2 (h : Core L₁ L₂ Ω V Jf b₀ a₀) {F φ : E n → ℂ} (hF : ContDiff ℝ ∞ F)
    (hφ : Tst V φ) : Integrable (fun x => b₀ x * F x * L₁.appT φ x) := by
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have hs : tsupport φ ⊆ Ω := hφ.2.2.trans h.hVΩ
  have := integrable_L2_mul hK (h.hb _ hφ.2.2 hK)
    (memLp_top_cmul hK (memLp_top_appT L₁ h.hL₁ hφ.1 hφ.2.1 hs) hF.continuous.continuousOn)
    (fun x hx => by simp [appT_eq_zero_off L₁ h.hL₁ hφ.1 hs hx])
  simpa [mul_assoc] using this

theorem integrable3 (h : Core L₁ L₂ Ω V Jf b₀ a₀) {F φ : E n → ℂ} (hF : ContDiff ℝ ∞ F)
    (hφ : Tst V φ) : Integrable (fun x => L₂.app F x * (-(a₀ x * φ x))) := by
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have hs : tsupport φ ⊆ Ω := hφ.2.2.trans h.hVΩ
  have := integrable_L2_mul hK (h.ha _ hφ.2.2 hK)
    (memLp_top_cmul hK (memLp_top_app L₂ h.hL₂ hK hs hF) hφ.1.continuous.continuousOn).neg
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.neg_apply]; ring

theorem integrable_G (h : Core L₁ L₂ Ω V Jf b₀ a₀) {F φ : E n → ℂ} (hF : ContDiff ℝ ∞ F)
    (hφ : Tst V φ) : Integrable (Gint L₁ L₂ Jf b₀ a₀ F φ) :=
  ((h.integrable1 hF hφ).add (h.integrable2 hF hφ)).add (h.integrable3 hF hφ)

theorem integral_G (h : Core L₁ L₂ Ω V Jf b₀ a₀) {F φ : E n → ℂ} (hF : ContDiff ℝ ∞ F)
    (hφ : Tst V φ) : ∫ x, Gint L₁ L₂ Jf b₀ a₀ F φ x =
      (∫ x, Jf x * F x * φ x) + (∫ x, b₀ x * F x * L₁.appT φ x) +
        ∫ x, L₂.app F x * (-(a₀ x * φ x)) := by
  unfold Gint
  have h12 : Integrable (fun x => Jf x * F x * φ x + b₀ x * F x * L₁.appT φ x) :=
    (h.integrable1 hF hφ).add (h.integrable2 hF hφ)
  rw [integral_add h12 (h.integrable3 hF hφ), integral_add (h.integrable1 hF hφ) (h.integrable2 hF hφ)]

end Core

theorem app_quad (L : Op n) (a b : Fin n) (x : E n) :
    L.app (quad a b) x = -(L.a x a b + L.a x b a) + L.b x a * lin b x + L.b x b * lin a x +
      L.c x * quad a b x := by
  rw [app_eq L ((contDiff_quad a b).of_le (by simp)) x]
  simp only [d2_quad, d1_quad]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
    one_mul, mul_one, Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const_zero]
  ring

theorem app_lin (L : Op n) (a : Fin n) (x : E n) :
    L.app (fun z => lin a z) x = L.b x a + L.c x * lin a x := by
  rw [app_eq L ((contDiff_lin a).of_le (by simp)) x]
  simp only [d2_lin, d1_lin]
  simp [ite_mul, Finset.sum_ite_eq]

theorem app_one (L : Op n) (x : E n) : L.app (fun _ => (1 : ℂ)) x = L.c x := by
  rw [app_eq L (contDiff_const) x]
  simp [d2_one, d1_one]

/-- Pointwise second difference. -/
theorem Gint_second {L₁ L₂ : Op n} (hLa : ∀ x i k, L₁.a x i k = L₂.a x i k)
    {Jf b₀ a₀ φ : E n → ℂ}
    (hu : ∀ i k, ContDiff ℝ 2 (fun z => L₁.a z i k * φ z))
    (hw : ∀ i, ContDiff ℝ 2 (fun z => L₁.b z i * φ z)) (a b : Fin n) (x : E n) :
    Gint L₁ L₂ Jf b₀ a₀ (quad a b) φ x -
        Gint L₁ L₂ Jf b₀ a₀ (fun z => lin a z) (fun z => lin b z * φ z) x -
        Gint L₁ L₂ Jf b₀ a₀ (fun z => lin b z) (fun z => lin a z * φ z) x +
        Gint L₁ L₂ Jf b₀ a₀ (fun _ => (1 : ℂ)) (fun z => quad a b z * φ z) x =
      (a₀ x - b₀ x) * (L₁.a x a b + L₁.a x b a) * φ x := by
  have hc : ∀ j : Fin n, ContDiff ℝ 2 (fun z : E n => lin j z) := fun j =>
    (contDiff_lin j).of_le (by simp)
  have e1 := appT_mul' L₁ (hc b) hu hw x
  have e2 := appT_mul' L₁ (hc a) hu hw x
  have e3 := appT_mul' L₁ ((contDiff_quad a b).of_le (by simp)) hu hw x
  simp only [Gint, e1, e2, e3, app_quad, app_lin, app_one, Nf_quad, Nf_lin, ← hLa x]
  simp only [quad]
  ring

theorem Gint_first {L₁ L₂ : Op n} {Jf b₀ a₀ φ : E n → ℂ}
    (hu : ∀ i k, ContDiff ℝ 2 (fun z => L₁.a z i k * φ z))
    (hw : ∀ i, ContDiff ℝ 2 (fun z => L₁.b z i * φ z)) (j : Fin n) (x : E n) :
    Gint L₁ L₂ Jf b₀ a₀ (fun z => lin j z) φ x -
        Gint L₁ L₂ Jf b₀ a₀ (fun _ => (1 : ℂ)) (fun z => lin j z * φ z) x =
      b₀ x * Nf L₁ (fun z => lin j z) φ x - a₀ x * φ x * L₂.b x j := by
  have hc : ContDiff ℝ 2 (fun z : E n => lin j z) := (contDiff_lin j).of_le (by simp)
  have e1 := appT_mul' L₁ hc hu hw x
  simp only [Gint, e1, app_lin, app_one]
  ring

theorem integrable_mul_cont {K : Set (E n)} (hK : IsCompact K) {b w : E n → ℂ}
    (hb : MemLp b 2 (volume.restrict K)) (hw : ContinuousOn w K)
    (h0 : ∀ x ∉ K, w x = 0) : Integrable (fun x => b x * w x) :=
  integrable_L2_mul hK hb (memLp_top_of_continuousOn hK hw) (fun x hx => by simp [h0 x hx])

namespace Core
variable {L₁ L₂ : Op n} {Ω : Opens (E n)} {V : Set (E n)} {Jf b₀ a₀ : E n → ℂ}

/-- Second differences of the three families give `(a₀ - b₀) (D_ab + D_ba) = 0`. -/
theorem second_diff (h : Core L₁ L₂ Ω V Jf b₀ a₀) (hLa : ∀ x i k, L₁.a x i k = L₂.a x i k)
    (hE0 : ∀ φ, Tst V φ → ∫ x, Gint L₁ L₂ Jf b₀ a₀ (fun _ => (1 : ℂ)) φ x = 0)
    (hE1 : ∀ j φ, Tst V φ → ∫ x, Gint L₁ L₂ Jf b₀ a₀ (fun z => lin j z) φ x = 0)
    (hE2 : ∀ a b φ, Tst V φ → ∫ x, Gint L₁ L₂ Jf b₀ a₀ (quad a b) φ x = 0)
    (a b : Fin n) {φ : E n → ℂ} (hφ : Tst V φ) :
    ∫ x, (a₀ x - b₀ x) * (L₁.a x a b + L₁.a x b a) * φ x = 0 := by
  have hlin : ∀ j : Fin n, ContDiff ℝ ∞ (fun z : E n => lin j z) := contDiff_lin
  have hφa : Tst V (fun z => lin a z * φ z) := hφ.mul_smooth (hlin a)
  have hφb : Tst V (fun z => lin b z * φ z) := hφ.mul_smooth (hlin b)
  have hφab : Tst V (fun z => quad a b z * φ z) := hφ.mul_smooth (contDiff_quad a b)
  have hone : ContDiff ℝ ∞ (fun _ : E n => (1 : ℂ)) := contDiff_const
  have i2 := h.integrable_G (contDiff_quad a b) hφ
  have i1a := h.integrable_G (hlin a) hφb
  have i1b := h.integrable_G (hlin b) hφa
  have i0 := h.integrable_G hone hφab
  obtain ⟨hu, hw⟩ := contDiff_coeffs L₁ h.hL₁ hφ.1 (hφ.2.2.trans h.hVΩ)
  have key : ∀ x, (a₀ x - b₀ x) * (L₁.a x a b + L₁.a x b a) * φ x =
      Gint L₁ L₂ Jf b₀ a₀ (quad a b) φ x -
        Gint L₁ L₂ Jf b₀ a₀ (fun z => lin a z) (fun z => lin b z * φ z) x -
        Gint L₁ L₂ Jf b₀ a₀ (fun z => lin b z) (fun z => lin a z * φ z) x +
        Gint L₁ L₂ Jf b₀ a₀ (fun _ => (1 : ℂ)) (fun z => quad a b z * φ z) x := fun x =>
    (Gint_second hLa (fun i k => (hu i k).of_le (by simp)) (fun i => (hw i).of_le (by simp))
      a b x).symm
  simp_rw [key]
  set G2 := Gint L₁ L₂ Jf b₀ a₀ (quad a b) φ
  set G1a := Gint L₁ L₂ Jf b₀ a₀ (fun z => lin a z) (fun z => lin b z * φ z)
  set G1b := Gint L₁ L₂ Jf b₀ a₀ (fun z => lin b z) (fun z => lin a z * φ z)
  set G0 := Gint L₁ L₂ Jf b₀ a₀ (fun _ => (1 : ℂ)) (fun z => quad a b z * φ z)
  have s1 : Integrable (fun x => G2 x - G1a x) := i2.sub i1a
  have s2 : Integrable (fun x => G2 x - G1a x - G1b x) := s1.sub i1b
  have e0 : ∫ x, G0 x = 0 := hE0 _ hφab
  have e2 : ∫ x, G2 x = 0 := hE2 a b φ hφ
  have e1a : ∫ x, G1a x = 0 := hE1 a _ hφb
  have e1b : ∫ x, G1b x = 0 := hE1 b _ hφa
  rw [integral_add s2 i0, integral_sub s1 i1b, integral_sub i2 i1a, e0, e2, e1a, e1b]
  simp

/-- First differences: `∫ b₀ Nf_j φ - a₀ φ b₂_j = 0`. -/
theorem first_diff (h : Core L₁ L₂ Ω V Jf b₀ a₀)
    (hE0 : ∀ φ, Tst V φ → ∫ x, Gint L₁ L₂ Jf b₀ a₀ (fun _ => (1 : ℂ)) φ x = 0)
    (hE1 : ∀ j φ, Tst V φ → ∫ x, Gint L₁ L₂ Jf b₀ a₀ (fun z => lin j z) φ x = 0)
    (j : Fin n) {φ : E n → ℂ} (hφ : Tst V φ) :
    ∫ x, (b₀ x * Nf L₁ (fun z => lin j z) φ x - a₀ x * φ x * L₂.b x j) = 0 := by
  have hφj : Tst V (fun z => lin j z * φ z) := hφ.mul_smooth (contDiff_lin j)
  have i1 := h.integrable_G (contDiff_lin j) hφ
  have i0 := h.integrable_G (contDiff_const (c := (1 : ℂ))) hφj
  obtain ⟨hu, hw⟩ := contDiff_coeffs L₁ h.hL₁ hφ.1 (hφ.2.2.trans h.hVΩ)
  have key : ∀ x, b₀ x * Nf L₁ (fun z => lin j z) φ x - a₀ x * φ x * L₂.b x j =
      Gint L₁ L₂ Jf b₀ a₀ (fun z => lin j z) φ x -
        Gint L₁ L₂ Jf b₀ a₀ (fun _ => (1 : ℂ)) (fun z => lin j z * φ z) x := fun x =>
    (Gint_first (L₂ := L₂) (Jf := Jf) (a₀ := a₀) (b₀ := b₀)
      (fun i k => (hu i k).of_le (by simp)) (fun i => (hw i).of_le (by simp)) j x).symm
  simp_rw [key]
  rw [integral_sub i1 i0, hE1 j φ hφ, hE0 _ hφj]
  simp

end Core

theorem d1_finsetSum {ι : Type*} (s : Finset ι) {u : ι → E n → ℂ} (hu : ∀ j, Differentiable ℝ (u j))
    (k : Fin n) (x : E n) :
    d1 (fun z => ∑ j ∈ s, u j z) k x = ∑ j ∈ s, d1 (u j) k x := by
  unfold d1
  have h : HasFDerivAt (fun z => ∑ j ∈ s, u j z) (∑ j ∈ s, fderiv ℝ (u j) x) x :=
    HasFDerivAt.fun_sum (fun j _ => (hu j x).hasFDerivAt)
  rw [h.fderiv]
  simp

theorem Nf_lin_symm (L : Op n) {Ω : Set (E n)} (hsym : ∀ x ∈ Ω, ∀ i j, L.a x i j = L.a x j i)
    {φ : E n → ℂ} (hts : tsupport φ ⊆ Ω) (j : Fin n) (x : E n) :
    Nf L (fun z => lin j z) φ x =
      2 * (∑ k, d1 (fun z => L.a z j k * φ z) k x) + L.b x j * φ x := by
  rw [Nf_lin]
  have : ∀ i, (fun z => L.a z i j * φ z) = fun z => L.a z j i * φ z := by
    intro i; funext z
    by_cases hz : z ∈ tsupport φ
    · rw [hsym z (hts hz) i j]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  simp_rw [this]
  ring

theorem ae_zero_of_Tst {V : Set (E n)} (hV : IsOpen V) {g : E n → ℂ}
    (hg : LocallyIntegrableOn g V) (h : ∀ φ, Tst V φ → ∫ x, g x * φ x = 0) :
    ∀ᵐ x ∂(volume : Measure (E n)), x ∈ V → g x = 0 := by
  refine hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg ?_ |>.mono
    (fun x hx hxV => by simpa using hx hxV)
  intro u hu huc hus
  have hφ : ContDiff ℝ ∞ (fun x => ((u x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hu
  have hφc : HasCompactSupport (fun x => ((u x : ℝ) : ℂ)) :=
    huc.comp_left (g := Complex.ofReal) (by simp)
  have hφs : tsupport (fun x => ((u x : ℝ) : ℂ)) ⊆ V := by
    refine (closure_mono ?_).trans hus
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro h0; exact hx (by simp [h0])
  have := h _ ⟨hφ, hφc, hφs⟩
  have e : ∀ x, u x • g x = g x * ((u x : ℝ) : ℂ) := fun x => by
    simp [Complex.real_smul, mul_comm]
  simp_rw [e]; exact this

theorem integrableOn_mul_cont {K : Set (E n)} (hK : IsCompact K) {b w : E n → ℂ}
    (hb : MemLp b 2 (volume.restrict K)) (hw : ContinuousOn w K) :
    IntegrableOn (fun x => b x * w x) K := by
  have := isFiniteMeasure_restrict_of_isCompact hK
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hw
  have hbi : Integrable b (volume.restrict K) := hb.integrable one_le_two
  have h1 : Integrable (fun x => w x * b x) (volume.restrict K) :=
    hbi.bdd_mul (hw.aestronglyMeasurable hKm) ((ae_restrict_iff' hKm).2
      (Eventually.of_forall fun x hx => hC x hx))
  have h2 : Integrable (fun x => b x * w x) (volume.restrict K) := by simpa [mul_comm] using h1
  exact h2

theorem Nf_lin_eq_zero_off (L : Op n) {Ω : Opens (E n)} (hL : L.Admissible (Ω : Set (E n)))
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (j : Fin n) {x : E n}
    (hx : x ∉ tsupport φ) : Nf L (fun z => lin j z) φ x = 0 := by
  have hz : ∀ z ∉ tsupport φ, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have h1 : ∀ i k, d1 (fun z => L.a z i k * φ z) k x = 0 := fun i k =>
    d1_eq_zero_off (isClosed_tsupport φ) (fun z hzz => by simp [hz z hzz]) hx k
  have h2 : ∀ i k, d1 (fun z => L.a z i k * φ z) i x = 0 := fun i k =>
    d1_eq_zero_off (isClosed_tsupport φ) (fun z hzz => by simp [hz z hzz]) hx i
  rw [Nf_lin]
  simp [h1, h2, hz x hx]

namespace Core
variable {L₁ L₂ : Op n} {Ω : Opens (E n)} {V : Set (E n)} {Jf b₀ a₀ : E n → ℂ}

theorem b_eq_a (h : Core L₁ L₂ Ω V Jf b₀ a₀) (hV : IsOpen V) (hn : 0 < n)
    (hLa : ∀ x i k, L₁.a x i k = L₂.a x i k)
    (hE0 : ∀ φ, Tst V φ → ∫ x, Gint L₁ L₂ Jf b₀ a₀ (fun _ => (1 : ℂ)) φ x = 0)
    (hE1 : ∀ j φ, Tst V φ → ∫ x, Gint L₁ L₂ Jf b₀ a₀ (fun z => lin j z) φ x = 0)
    (hE2 : ∀ a b φ, Tst V φ → ∫ x, Gint L₁ L₂ Jf b₀ a₀ (quad a b) φ x = 0)
    (hDiag : ∀ x ∈ V, ∀ a, L₁.a x a a ≠ 0) :
    ∀ᵐ x ∂(volume : Measure (E n)), x ∈ V → b₀ x = a₀ x := by
  set a : Fin n := ⟨0, hn⟩
  have hloc : LocallyIntegrableOn (fun x => (a₀ x - b₀ x) * (L₁.a x a a + L₁.a x a a)) V := by
    rw [locallyIntegrableOn_iff hV.isLocallyClosed]
    intro K hKV hK
    refine integrableOn_mul_cont hK ((h.ha K hKV hK).sub (h.hb K hKV hK)) ?_
    exact (((h.hL₁.1 a a).continuousOn.mono (hKV.trans h.hVΩ)).add
      ((h.hL₁.1 a a).continuousOn.mono (hKV.trans h.hVΩ)))
  have := ae_zero_of_Tst hV hloc (fun φ hφ => by
    have := h.second_diff hLa hE0 hE1 hE2 a a hφ
    simpa [mul_assoc] using this)
  filter_upwards [this] with x hx hxV
  have h1 := hx hxV
  have h2 : L₁.a x a a + L₁.a x a a ≠ 0 := by
    intro h0
    have : (2 : ℂ) * L₁.a x a a = 0 := by linear_combination h0
    exact hDiag x hxV a (by simpa using this)
  have := (mul_eq_zero.1 h1).resolve_right h2
  linear_combination -this

end Core

end ENodeE6

end LocalCalderon.Thm21.Geom
