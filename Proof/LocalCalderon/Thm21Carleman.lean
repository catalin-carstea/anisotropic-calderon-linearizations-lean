module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.Thm21CarlemanGeom
public import Proof.LocalCalderon.Thm21CarlemanComplex
public import Proof.LocalCalderon.UCPSetup
public import TauCeti.Analysis.Sobolev.CompactSupport
import Mathlib

/-! C1 `carleman_strict` for `Thm21`: assembly of the smooth Carleman estimate with the `H²`
extension, the complex-valued gain and the pointwise bounds for the lower-order terms. -/

@[expose] public section

open scoped ContDiff ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix Finset Filter Topology Metric MeasureTheory TopologicalSpace
open Set (indicator_of_mem indicator_of_notMem)
namespace LocalCalderon.Carleman
variable {d : ℕ}

theorem ind_ae {U : Opens (E d)} {K : Set (E d)} (hKU : K ⊆ (U : Set (E d)))
    {F : E d → ℂ} (hF : ∀ᵐ x ∂volume.restrict (U : Set (E d)), x ∉ K → F x = 0) :
    (U : Set (E d)).indicator F =ᵐ[volume] K.indicator F := by
  filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1 hF] with x hx
  by_cases hxK : x ∈ K
  · simp [indicator_of_mem hxK, indicator_of_mem (hKU hxK)]
  · by_cases hxU : x ∈ (U : Set (E d))
    · simp [indicator_of_mem hxU, indicator_of_notMem hxK, hx hxU hxK]
    · simp [indicator_of_notMem hxU, indicator_of_notMem hxK]

theorem h2_extend {U : Opens (E d)} {K : Set (E d)} (hK : IsCompact K) (hKU : K ⊆ (U : Set (E d)))
    {w : E d → ℂ} {Dw : E d → E d →L[ℝ] ℂ} {D2w : E d → E d →L[ℝ] E d →L[ℝ] ℂ}
    (hw : H2Loc U w Dw D2w) (hs : tsupport w ⊆ K) :
    (∀ x, x ∉ K → w x = 0) ∧
    (∀ᵐ x ∂volume.restrict (U : Set (E d)), x ∉ K → ∀ i, Dw x (axis i) = 0) ∧
    (∀ᵐ x ∂volume.restrict (U : Set (E d)), x ∉ K → ∀ i k, D2w x (axis i) (axis k) = 0) ∧
    H2DataC w (fun k => K.indicator (fun x => Dw x (axis k)))
      (fun i k => K.indicator (fun x => D2w x (axis i) (axis k))) := by
  have hw' := hw
  obtain ⟨⟨hL2w, hL2Dw, hwd⟩, hL2D2w, hDwd⟩ := hw
  have hw0 : ∀ x, x ∉ K → w x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hDw0 : ∀ᵐ x ∂volume.restrict (U : Set (E d)), x ∉ K → Dw x = 0 := by
    filter_upwards [hwd.ae_eq_zero_of_notMem_tsupport] with x hx hxK using
      hx (fun h => hxK (hs h))
  have hD2w0 : ∀ᵐ x ∂volume.restrict (U : Set (E d)), x ∉ K → D2w x = 0 := by
    let b := Module.finBasis ℝ (E d)
    have : ∀ i, ∀ᵐ x ∂volume.restrict (U : Set (E d)), x ∈ Kᶜ → D2w x (b i) = 0 := fun i =>
      (TauCeti.hasWeakFDerivOn_iff.1 hDwd (b i)).ae_eq_zero_of_isOpen hK.isClosed.isOpen_compl
        (by filter_upwards [hDw0] with x hx hxK using hx hxK)
    filter_upwards [ae_all_iff.2 this] with x hx hxK
    exact ContinuousLinearMap.coe_injective (b.ext fun i => by simp [hx i hxK])
  refine ⟨hw0, ?_, ?_, ?_⟩
  · filter_upwards [hDw0] with x hx hxK i
    simp [hx hxK]
  · filter_upwards [hD2w0] with x hx hxK i k
    simp [hx hxK]
  have e1 := hwd.indicator_of_isCompact hK hKU
    (by filter_upwards with x hx using hw0 x hx) hDw0
  have e2 := hDwd.indicator_of_isCompact hK hKU hDw0 hD2w0
  have hUw : (U : Set (E d)).indicator w = w := by
    funext x
    by_cases hx : x ∈ (U : Set (E d))
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, hw0 x (fun h => hx (hKU h))]
  have hLH : ∀ k, (fun x => (U : Set (E d)).indicator Dw x (axis k)) =ᵐ[volume]
      K.indicator (fun x => Dw x (axis k)) := by
    intro k
    have := ind_ae hKU (F := fun x => Dw x (axis k)) (by
      filter_upwards [hDw0] with x hx hxK using by simp [hx hxK])
    filter_upwards [this] with x hx
    by_cases hxU : x ∈ (U : Set (E d))
    · simpa [indicator_of_mem hxU] using hx
    · simpa [indicator_of_notMem hxU] using hx
  have hLG : ∀ i k, (fun x => (U : Set (E d)).indicator D2w x (axis i) (axis k)) =ᵐ[volume]
      K.indicator (fun x => D2w x (axis i) (axis k)) := by
    intro i k
    have := ind_ae hKU (F := fun x => D2w x (axis i) (axis k)) (by
      filter_upwards [hD2w0] with x hx hxK using by simp [hx hxK])
    filter_upwards [this] with x hx
    by_cases hxU : x ∈ (U : Set (E d))
    · simpa [indicator_of_mem hxU] using hx
    · simpa [indicator_of_notMem hxU] using hx
  have hmemK : ∀ {F : E d → ℂ}, MemLp F 2 (volume.restrict K) →
      MemLp (K.indicator F) 2 volume := fun h =>
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 h
  have hvol : volume.restrict (((⊤ : Opens (E d)) : Set (E d))) = volume := by simp
  have hwK : K.indicator w = w := Set.indicator_eq_self.2
    (Function.support_subset_iff'.2 hw0)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have h := e1.hasWeakLineDerivOn (axis k)
    rw [hUw] at h
    refine h.congr_ae_deriv ?_
    rw [hvol]; exact hLH k
  · intro i k
    have h := (e2.hasWeakLineDerivOn (axis i)).clm_comp (ContinuousLinearMap.apply ℝ ℂ (axis k))
    simp only [ContinuousLinearMap.apply_apply] at h
    refine (h.congr_ae ?_).congr_ae_deriv ?_
    · rw [hvol]; exact hLH k
    · rw [hvol]; exact hLG i k
  · exact memLp_global_of_restrict hK (h2loc_memLp_u hw' hKU hK) hw0
  · intro k
    exact hmemK (h2loc_memLp_h hw' hKU hK k)
  · intro i k
    exact hmemK (h2loc_memLp_g hw' hKU hK i k)

theorem real_bound (P Φ w B Cc : ℝ) (h : Fin d → ℝ) (hP : 0 ≤ P) (hΦ0 : 0 ≤ Φ)
    (hh : ∀ k, 0 ≤ h k) (hw : 0 ≤ w) (hB : 0 ≤ B) (hCc : 0 ≤ Cc)
    (hPb : P ≤ Φ + (B * ∑ k, h k + Cc * w)) :
    P ^ 2 ≤ 2 * Φ ^ 2 + 2 * (2 * max (B ^ 2 * d) (Cc ^ 2)) * (w ^ 2 + ∑ k, h k ^ 2) := by
  have hS : (∑ k, h k) ^ 2 ≤ d * ∑ k, h k ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := h)
    simpa using this
  have hS0 : 0 ≤ ∑ k, h k := Finset.sum_nonneg fun k _ => hh k
  have hQ0 : 0 ≤ ∑ k, h k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  set S := ∑ k, h k
  set Q := ∑ k, h k ^ 2
  set t := B * S + Cc * w with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 : P ^ 2 ≤ (Φ + t) ^ 2 := pow_le_pow_left₀ hP hPb 2
  have h2 : t ^ 2 ≤ 2 * (B ^ 2 * S ^ 2) + 2 * (Cc ^ 2 * w ^ 2) := by
    rw [ht]; nlinarith [sq_nonneg (B * S - Cc * w)]
  have h3 : B ^ 2 * S ^ 2 ≤ B ^ 2 * (d * Q) := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
  set mx := max (B ^ 2 * d) (Cc ^ 2) with hmx
  have hm1 : B ^ 2 * d ≤ mx := le_max_left _ _
  have hm2 : Cc ^ 2 ≤ mx := le_max_right _ _
  have h4 : B ^ 2 * (d * Q) ≤ mx * Q := by
    calc B ^ 2 * (d * Q) = (B ^ 2 * d) * Q := by ring
      _ ≤ mx * Q := mul_le_mul_of_nonneg_right hm1 hQ0
  have h5 : Cc ^ 2 * w ^ 2 ≤ mx * w ^ 2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
  nlinarith [sq_nonneg (Φ - t)]

theorem ae_norm_le_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f ⊤ μ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  refine ⟨(eLpNormEssSup f μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hfin : eLpNormEssSup f μ ≠ ⊤ := by
    have h1 := hf.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at h1
    exact h1.ne
  filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with x hx
  have := ENNReal.toReal_mono hfin hx
  simpa using this

theorem memLp_coef_mul {S : Set (E d)} {f F : E d → ℂ} (hF : MemLp F 2 (volume.restrict S))
    (hf : AEStronglyMeasurable f (volume.restrict S)) {C : ℝ}
    (hC : ∀ᵐ x ∂volume.restrict S, ‖f x‖ ≤ C) :
    MemLp (fun x => f x * F x) 2 (volume.restrict S) := by
  refine hF.of_le_mul (c := C) (hf.mul hF.aestronglyMeasurable) ?_
  filter_upwards [hC] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

end LocalCalderon.Carleman

namespace LocalCalderon.Thm21
open Matrix Finset Filter Topology Metric MeasureTheory TopologicalSpace LocalCalderon.Carleman
variable {n : ℕ}

theorem jet_eq_of_mem {L : Op n} {K : Set (E n)} {a : Fin n → Fin n → E n → ℝ}
    (hLa : ∀ x ∈ K, ∀ i k, L.a x i k = ((a i k x : ℝ) : ℂ))
    (w : E n → ℂ) (Dw : E n → E n →L[ℝ] ℂ) (D2w : E n → E n →L[ℝ] E n →L[ℝ] ℂ) {x : E n}
    (hx : x ∈ K) :
    L.jet w Dw D2w x = -(∑ i, ∑ k, ((a i k x : ℝ) : ℂ) * D2w x (axis i) (axis k)) +
      ∑ i, L.b x i * Dw x (axis i) + L.c x * w x := by
  simp only [Op.jet, hLa x hx]

/-- Transfer a smooth real Carleman inequality to weak complex jets,
retaining the given principal, lower-order and weight bounds. -/
theorem carleman_strict_with_bounds {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U)
    {a : Fin n → Fin n → E n → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    {δ τ₀ C₀ : ℝ} (hδ : 0 < δ) (hC₀ : 0 < C₀)
    (hLa : ∀ x ∈ K, ∀ i k, L.a x i k = ((a i k x : ℝ) : ℂ))
    (hmain : ∀ τ ≥ τ₀, ∀ w : E n → ℝ, ContDiff ℝ ∞ w → tsupport w ⊆ cthickening δ K →
      τ ^ 3 * (∫ x, Real.exp (2 * τ * ψ x) * w x ^ 2) +
        τ * (∫ x, Real.exp (2 * τ * ψ x) * nsq (grad w x)) ≤
      C₀ * ∫ x, Real.exp (2 * τ * ψ x) * Lop a w x ^ 2)
    {B₀ Cc G₀ : ℝ} (hB₀ : ∀ x ∈ K,
      ∑ k, ‖L.b x k + ((∑ i, pd i (a i k) x : ℝ) : ℂ)‖ ≤ B₀)
    (hCc0 : 0 ≤ Cc) (hCc : ∀ᵐ x ∂volume.restrict K, ‖L.c x‖ ≤ Cc)
    (hG₀ : ∀ x ∈ K, |∑ i, (pd i ψ x) ^ 2| ≤ G₀) :
    let C := 4 * C₀ * (3 + 2 * |G₀|)
    let τ₁ := max (max τ₀ 1) (4 * C₀ * (2 * max ((max B₀ 0)^2 * n) (Cc^2)))
    ∀ τ ≥ τ₁, ∀ w Dw D2w, H2Loc U w Dw D2w → tsupport w ⊆ K →
      τ ^ 3 * (∫ x in (U : Set (E n)), Real.exp (2 * τ * ψ x) * ‖w x‖ ^ 2) +
        τ * (∫ x in (U : Set (E n)), Real.exp (2 * τ * ψ x) *
          ∑ i, ‖Dw x (axis i) + (τ * d1 ψ i x : ℝ) * w x‖ ^ 2) ≤
      C * ∫ x in (U : Set (E n)), Real.exp (2 * τ * ψ x) * ‖L.jet w Dw D2w x‖ ^ 2 := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  set B := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  set M := 2 * max (B ^ 2 * n) (Cc ^ 2) with hMdef
  have hM0 : 0 ≤ M := by positivity
  set G := |G₀| with hGdef
  have hG0 : 0 ≤ G := abs_nonneg _
  dsimp only []
  intro τ hτ w Dw D2w hw hs
  have hτ1 : max τ₀ 1 ≤ τ := (le_max_left _ _).trans hτ
  have hτ2 : 4 * C₀ * M ≤ τ := (le_max_right _ _).trans hτ
  obtain ⟨hw0, hDw0, hD2w0, hd⟩ := h2_extend hK hKU hw hs
  set H : Fin n → E n → ℂ := fun k => K.indicator (fun x => Dw x (axis k)) with hH
  set Gm : Fin n → Fin n → E n → ℂ := fun i k =>
    K.indicator (fun x => D2w x (axis i) (axis k)) with hGm
  have hvan : ∀ x, x ∉ K → w x = 0 ∧ (∀ k, H k x = 0) ∧ ∀ i k, Gm i k x = 0 := fun x hx =>
    ⟨hw0 x hx, fun k => by simp [hH, Set.indicator_of_notMem hx],
      fun i k => by simp [hGm, Set.indicator_of_notMem hx]⟩
  set Φ : E n → ℝ := K.indicator (fun x => ‖L.jet w Dw D2w x‖) with hΦdef
  have hcoef : ∀ f : E n → ℂ, ContinuousOn f K → ∀ F : E n → ℂ,
      MemLp F 2 (volume.restrict K) → MemLp (fun x => f x * F x) 2 (volume.restrict K) := by
    intro f hf F hF
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
    exact memLp_coef_mul hF (hf.aestronglyMeasurable hKm)
      (by filter_upwards [ae_restrict_mem hKm] with x hx using hC x hx)
  have hjet : MemLp (fun x => L.jet w Dw D2w x) 2 (volume.restrict K) := by
    have hu := h2loc_memLp_u hw hKU hK
    have hh := fun k => h2loc_memLp_h hw hKU hK k
    have hg2 := fun i k => h2loc_memLp_g hw hKU hK i k
    have e : (fun x => L.jet w Dw D2w x) =ᵐ[volume.restrict K] fun x =>
        -(∑ i, ∑ k, ((a i k x : ℝ) : ℂ) * jg D2w i k x) + ∑ i, L.b x i * jh Dw i x +
          L.c x * w x := by
      filter_upwards [ae_restrict_mem hKm] with x hx using jet_eq_of_mem hLa w Dw D2w hx
    refine MemLp.ae_eq e.symm ?_
    refine (((memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun k _ => ?_).neg).add
      (memLp_finsetSum _ fun i _ => ?_)).add ?_
    · exact hcoef (fun x => ((a i k x : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (ha i k).continuous).continuousOn _ (hg2 i k)
    · exact hcoef (fun x => L.b x i) ((hL.2.1 i).continuousOn.mono hKU) _ (hh i)
    · exact memLp_coef_mul hu (hL.2.2.1 K hKU hK).aestronglyMeasurable hCc
  have hΦ : MemLp Φ 2 volume :=
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 hjet.norm
  have hΦK : ∀ x, x ∉ K → Φ x = 0 := fun x hx => by simp [hΦdef, Set.indicator_of_notMem hx]
  have hbd : ∀ᵐ x ∂volume, ‖PjetC a H Gm x‖ ^ 2 ≤
      2 * Φ x ^ 2 + 2 * M * (‖w x‖ ^ 2 + ∑ k, ‖H k x‖ ^ 2) := by
    have h1 := (ae_restrict_iff' hKm).1 hCc
    filter_upwards [h1] with x hx1
    by_cases hxK : x ∈ K
    · have hc := hx1 hxK
      have hjx := jet_eq_of_mem hLa w Dw D2w hxK
      have e : PjetC a H Gm x = -(L.jet w Dw D2w x) +
          ∑ k, (L.b x k + ((∑ i, pd i (a i k) x : ℝ) : ℂ)) * H k x + L.c x * w x := by
        rw [hjx]
        simp only [PjetC, hH, hGm, Set.indicator_of_mem hxK, add_mul, Finset.sum_add_distrib]
        ring
      have hΦx : Φ x = ‖L.jet w Dw D2w x‖ := by simp [hΦdef, Set.indicator_of_mem hxK]
      have hγ : ∀ k, ‖L.b x k + ((∑ i, pd i (a i k) x : ℝ) : ℂ)‖ ≤ B := fun k =>
        ((Finset.single_le_sum (f := fun k => ‖L.b x k + ((∑ i, pd i (a i k) x : ℝ) : ℂ)‖)
          (fun j _ => norm_nonneg _) (Finset.mem_univ k)).trans (hB₀ x hxK)).trans
          (le_max_left _ _)
      have hsum : ‖∑ k, (L.b x k + ((∑ i, pd i (a i k) x : ℝ) : ℂ)) * H k x‖ ≤ B * ∑ k, ‖H k x‖ := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hγ k) (norm_nonneg _)
      have hPb : ‖PjetC a H Gm x‖ ≤ Φ x + (B * ∑ k, ‖H k x‖ + Cc * ‖w x‖) := by
        rw [e, hΦx]
        calc _ ≤ ‖-(L.jet w Dw D2w x)‖ +
              ‖∑ k, (L.b x k + ((∑ i, pd i (a i k) x : ℝ) : ℂ)) * H k x‖ + ‖L.c x * w x‖ :=
              norm_add₃_le
          _ ≤ ‖L.jet w Dw D2w x‖ + B * ∑ k, ‖H k x‖ + Cc * ‖w x‖ := by
              rw [norm_neg, norm_mul]
              gcongr
          _ = _ := by ring
      have := real_bound ‖PjetC a H Gm x‖ (Φ x) ‖w x‖ B Cc (fun k => ‖H k x‖) (norm_nonneg _)
        (by rw [hΦx]; exact norm_nonneg _) (fun k => norm_nonneg _) (norm_nonneg _) hB0 hCc0 hPb
      simpa [hMdef] using this
    · obtain ⟨h0, h1', h2'⟩ := hvan x hxK
      simp [PjetC, h0, h1', h2', hΦK x hxK]
  have key := tw_carleman_complex ha hψ hK hδ τ₀ C₀ hC₀ hmain τ hτ1 M hM0 hτ2 w H Gm hd hvan
    Φ hΦ hΦK hbd
  have hjet0 : ∀ᵐ x ∂volume.restrict (U : Set (E n)), x ∉ K → L.jet w Dw D2w x = 0 := by
    filter_upwards [hDw0, hD2w0] with x h1 h2 hx
    simp [Op.jet, hw0 x hx, h1 hx, h2 hx]
  have ind_eq : ∀ f : E n → ℝ, (∀ᵐ x ∂volume.restrict (U : Set (E n)), x ∉ K → f x = 0) →
      ∫ x in (U : Set (E n)), f x = ∫ x, K.indicator f x := by
    intro f hf
    have h1 : ∫ x in (U : Set (E n)), f x = ∫ x in (U : Set (E n)), K.indicator f x := by
      refine integral_congr_ae ?_
      filter_upwards [hf] with x hx
      by_cases hxK : x ∈ K
      · simp [Set.indicator_of_mem hxK]
      · simp [Set.indicator_of_notMem hxK, hx hxK]
    rw [h1]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      Set.indicator_of_notMem (fun h => hx (hKU h)) _
  set ew : E n → ℝ := fun x => Real.exp (2 * τ * ψ x) with hew
  have hew0 : ∀ x, 0 ≤ ew x := fun x => (Real.exp_pos _).le
  have hτpos : 0 < τ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hτ1)
  -- integrals over U of w and J
  have iA : Integrable (fun x => ew x * ‖w x‖ ^ 2) := by
    have h1 := tw_integrable_exp_sq hK hψ τ (hd.re.memLp_f) (fun x hx => by simp [hw0 x hx])
    have h2 := tw_integrable_exp_sq hK hψ τ (hd.im.memLp_f) (fun x hx => by simp [hw0 x hx])
    refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, hew, Complex.sq_norm, Complex.normSq_apply]; ring
  have iH : Integrable (fun x => ew x * ∑ k, ‖H k x‖ ^ 2) := by
    have h1 := fun k => tw_integrable_exp_sq hK hψ τ (hd.re.memLp_h k)
      (fun x hx => by simp [(hvan x hx).2.1 k])
    have h2 := fun k => tw_integrable_exp_sq hK hψ τ (hd.im.memLp_h k)
      (fun x hx => by simp [(hvan x hx).2.1 k])
    have := integrable_finsetSum Finset.univ fun k _ => (h1 k).add (h2 k)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_apply, Pi.add_apply, hew, Complex.sq_norm, Complex.normSq_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have eA : ∫ x in (U : Set (E n)), ew x * ‖w x‖ ^ 2 = ∫ x, ew x * ‖w x‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [hw0 x (fun h => hx (hKU h))]
  have eP : ∫ x, ew x * Φ x ^ 2 = ∫ x in (U : Set (E n)), ew x * ‖L.jet w Dw D2w x‖ ^ 2 := by
    rw [ind_eq _ (by filter_upwards [hjet0] with x hx hxK; simp [hx hxK])]
    congr 1; funext x
    by_cases hxK : x ∈ K
    · simp [hΦdef, Set.indicator_of_mem hxK]
    · simp [hΦdef, Set.indicator_of_notMem hxK]
  have hP0 : 0 ≤ ∫ x, ew x * Φ x ^ 2 :=
    integral_nonneg fun x => mul_nonneg (hew0 x) (sq_nonneg _)
  -- gradient term
  set Q : E n → ℝ := fun x => ew x * ∑ i, ‖Dw x (axis i) + ((τ * d1 ψ i x : ℝ) : ℂ) * w x‖ ^ 2 with hQ
  have hQU : ∫ x in (U : Set (E n)), Q x = ∫ x, K.indicator Q x := by
    refine ind_eq Q ?_
    filter_upwards [hDw0] with x h1 hx
    simp [hQ, h1 hx, hw0 x hx]
  have hQle : ∀ x, K.indicator Q x ≤ 2 * (ew x * ∑ k, ‖H k x‖ ^ 2) +
      (2 * τ ^ 2 * G) * (ew x * ‖w x‖ ^ 2) := by
    intro x
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
      have hHk : ∀ k, H k x = Dw x (axis k) := fun k => by simp [hH, Set.indicator_of_mem hxK]
      have hS : ∑ i, (pd i ψ x) ^ 2 ≤ G := (le_abs_self _).trans ((hG₀ x hxK).trans (le_abs_self _))
      have hterm : ∀ i, ‖Dw x (axis i) + ((τ * d1 ψ i x : ℝ) : ℂ) * w x‖ ^ 2 ≤
          2 * ‖H i x‖ ^ 2 + 2 * (τ ^ 2 * (pd i ψ x) ^ 2) * ‖w x‖ ^ 2 := by
        intro i
        rw [hHk i]
        have h1 := norm_add_le (Dw x (axis i)) (((τ * d1 ψ i x : ℝ) : ℂ) * w x)
        have h2 : ‖((τ * d1 ψ i x : ℝ) : ℂ) * w x‖ = |τ * pd i ψ x| * ‖w x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; rfl
        rw [h2] at h1
        have h3 : (‖Dw x (axis i)‖ + |τ * pd i ψ x| * ‖w x‖) ^ 2 ≤
            2 * ‖Dw x (axis i)‖ ^ 2 + 2 * (|τ * pd i ψ x| * ‖w x‖) ^ 2 := by
          nlinarith [sq_nonneg (‖Dw x (axis i)‖ - |τ * pd i ψ x| * ‖w x‖)]
        have h4 : (|τ * pd i ψ x| * ‖w x‖) ^ 2 = (τ ^ 2 * (pd i ψ x) ^ 2) * ‖w x‖ ^ 2 := by
          rw [mul_pow, sq_abs, mul_pow]
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum
      have hτG : τ ^ 2 * ∑ i, (pd i ψ x) ^ 2 ≤ τ ^ 2 * G :=
        mul_le_mul_of_nonneg_left hS (sq_nonneg _)
      simp only [hQ]
      have := mul_le_mul_of_nonneg_left hsum (hew0 x)
      nlinarith [mul_nonneg (hew0 x) (sq_nonneg ‖w x‖),
        mul_le_mul_of_nonneg_right hτG (mul_nonneg (hew0 x) (sq_nonneg ‖w x‖))]
    · rw [Set.indicator_of_notMem hxK]
      positivity
  have hQint : ∫ x, K.indicator Q x ≤ 2 * (∫ x, ew x * ∑ k, ‖H k x‖ ^ 2) +
      (2 * τ ^ 2 * G) * (∫ x, ew x * ‖w x‖ ^ 2) := by
    calc ∫ x, K.indicator Q x ≤ ∫ x, (2 * (ew x * ∑ k, ‖H k x‖ ^ 2) +
          (2 * τ ^ 2 * G) * (ew x * ‖w x‖ ^ 2)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_)
            ((iH.const_mul 2).add (iA.const_mul _)) (Eventually.of_forall hQle)
          by_cases hxK : x ∈ K
          · rw [Set.indicator_of_mem hxK]; simp only [hQ]; positivity
          · simp [Set.indicator_of_notMem hxK]
      _ = _ := by
          rw [integral_add (iH.const_mul 2) (iA.const_mul _), integral_const_mul,
            integral_const_mul]
  have hA0 : 0 ≤ ∫ x, ew x * ‖w x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hH0 : 0 ≤ ∫ x, ew x * ∑ k, ‖H k x‖ ^ 2 := integral_nonneg fun x => by positivity
  have key' : τ ^ 3 * (∫ x, ew x * ‖w x‖ ^ 2) + τ * ∫ x, ew x * ∑ k, ‖H k x‖ ^ 2 ≤
      4 * C₀ * ∫ x, ew x * Φ x ^ 2 := key
  rw [eA, hQU, ← eP]
  have hτ3 : 0 < τ ^ 3 := by positivity
  have hC0 : 0 < 4 * C₀ := by positivity
  nlinarith [mul_nonneg hτ3.le hA0, mul_nonneg hG0 (mul_nonneg hτpos.le hH0),
    mul_le_mul_of_nonneg_left hQint hτpos.le,
    mul_le_mul_of_nonneg_left key' (by linarith : (0:ℝ) ≤ 2 + 2 * G), mul_nonneg hC0.le hP0]

/-- C1. Carleman estimate (TeX (carleman), 2424-2450) for an operator with principal part
`g⁻¹`, smooth complex drift and `L^∞` potential, on `H²` functions supported in a compact set
of strictness. (The two integral terms are parenthesized: `∫ x in s, f x + ...` would otherwise
absorb the second summand into the first integrand.) -/
theorem carleman_strict {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (hg : SmoothElliptic U g)
    (hgL : ∀ x ∈ U, L.a x = cplx (g x)⁻¹)
    (ψ : E n → ℝ) (hψ : ContDiff ℝ ∞ ψ) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hstrict : ∀ x ∈ K, StrictAt g ψ x) :
    ∃ C τ₀ : ℝ, ∀ τ ≥ τ₀, ∀ w Dw D2w, H2Loc U w Dw D2w → tsupport w ⊆ K →
      τ ^ 3 * (∫ x in (U : Set (E n)), Real.exp (2 * τ * ψ x) * ‖w x‖ ^ 2) +
        τ * (∫ x in (U : Set (E n)), Real.exp (2 * τ * ψ x) *
          ∑ i, ‖Dw x (axis i) + (τ * d1 ψ i x : ℝ) * w x‖ ^ 2) ≤
      C * ∫ x in (U : Set (E n)), Real.exp (2 * τ * ψ x) * ‖L.jet w Dw D2w x‖ ^ 2 := by
  have hginv : ∀ i k, ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ i k) (U : Set (E n)) := by
    intro i k
    have h1 := (Complex.reCLM.contDiff.comp_contDiffOn (hL.1 i k))
    refine h1.congr (fun x hx => ?_)
    simp [hgL x hx, cplx]
  obtain ⟨a, δ, τ₀, C₀, ha, hsymm, hδ, hC₀, haK, hmain⟩ :=
    exists_smooth_carleman U.isOpen hg hginv hψ hK hKU hstrict
  have hLa : ∀ x ∈ K, ∀ i k, L.a x i k = ((a i k x : ℝ) : ℂ) := by
    intro x hx i k; rw [hgL x (hKU hx), haK x hx i k]; simp [cplx]
  have hβc : ∀ k, Continuous (fun x => ((∑ i, pd i (a i k) x : ℝ) : ℂ)) := fun k => by
    have : ∀ i, Continuous (pd i (a i k)) := fun i => (contDiff_pd (ha i k)).continuous
    fun_prop
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, ∀ x ∈ K,
      ∑ k, ‖L.b x k + ((∑ i, pd i (a i k) x : ℝ) : ℂ)‖ ≤ B₀ := by
    have hc : ContinuousOn (fun x => ∑ k, ‖L.b x k + ((∑ i, pd i (a i k) x : ℝ) : ℂ)‖) K := by
      refine continuousOn_finsetSum _ fun k _ => ?_
      exact ((((hL.2.1 k).continuousOn.mono hKU).add (hβc k).continuousOn).norm)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨C, fun x hx => (le_abs_self _).trans (by simpa using hC x hx)⟩
  obtain ⟨Cc, hCc0, hCc⟩ := ae_norm_le_of_memLp_top (hL.2.2.1 K hKU hK)
  have hψ1 : ∀ i, Continuous (pd i ψ) := fun i => (contDiff_pd hψ).continuous
  obtain ⟨G₀, hG₀⟩ := exists_upper_of_compact hK (f := fun x => ∑ i, (pd i ψ x) ^ 2)
    (by fun_prop : Continuous (fun x => ∑ i, (pd i ψ x) ^ 2)).continuousOn
  exact ⟨_, _, carleman_strict_with_bounds hL hψ hK hKU ha hδ hC₀ hLa hmain hB₀ hCc0 hCc hG₀⟩

end LocalCalderon.Thm21
