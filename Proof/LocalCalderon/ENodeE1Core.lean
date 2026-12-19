module
public import Proof.LocalCalderon.ENodeE1Mask
import Mathlib

/-! # E1: integrability of the commutator errors and the masking step

`e12_memLp_F`: the commutator error is `L²` on compacts where `H`, `DH` are.
`e12_int_F_slice`: it is integrable on compact pieces of a slice.
`e12_mask`: replacing the commutator by its restriction to a full-measure part of the band
does not change the pairing with tests on the inner tube. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
  LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

theorem e12_coeff_cont {V : Set (P n)} (hV : IsOpen V) {A : P n → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i k, ContDiffOn ℝ ∞ (fun p => A p i k) V) {b : P n → Fin n → ℂ}
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun p => b p i) V) {Θ : P n → ℂ} (hΘ : ContDiffOn ℝ ∞ Θ V)
    (σ : Fin n → Fin n ⊕ Fin n) :
    (∀ k, ContinuousOn (e12W A Θ σ k) V) ∧ (∀ k, ContinuousOn (pd (e12W A Θ σ k) (σ k)) V) ∧
      ContinuousOn (e12V A b Θ σ) V :=
  ⟨fun k => (e12_W_contDiffOn hV hA hΘ σ k).continuousOn,
    fun k => (contDiffOn_pd hV (e12_W_contDiffOn hV hA hΘ σ k) _).continuousOn,
    (e12_V_contDiffOn hV hA hb hΘ σ).continuousOn⟩

theorem e12_memLp_cmul {Q : Set (P n)} (hQ : IsCompact Q) {c f : P n → ℂ}
    (hc : ContinuousOn c Q) (hf : MemLp f 2 (volume.restrict Q)) :
    MemLp (fun p => c p * f p) 2 (volume.restrict Q) := by
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn hc
  have hc' : MemLp c ∞ (volume.restrict Q) :=
    memLp_top_of_bound (hc.aestronglyMeasurable hQ.measurableSet) M
      (ae_restrict_of_forall_mem hQ.measurableSet hM)
  exact hc'.mul hf

theorem e12_memLp_F {V : Set (P n)} (hV : IsOpen V) {A : P n → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i k, ContDiffOn ℝ ∞ (fun p => A p i k) V) {b : P n → Fin n → ℂ}
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun p => b p i) V) {Θ : P n → ℂ} (hΘ : ContDiffOn ℝ ∞ Θ V)
    (σ : Fin n → Fin n ⊕ Fin n) {Q : Set (P n)} (hQ : IsCompact Q) (hQV : Q ⊆ V)
    {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ} (hH : MemLp H 2 (volume.restrict Q))
    (hDH : MemLp DH 2 (volume.restrict Q)) :
    MemLp (e12F A b σ Θ H DH) 2 (volume.restrict Q) := by
  obtain ⟨h1, h2, h3⟩ := e12_coeff_cont hV hA hb hΘ σ
  have hD : ∀ k, MemLp (fun p => DH p (dirv (σ k))) 2 (volume.restrict Q) := fun k =>
    (ContinuousLinearMap.apply ℝ ℂ (dirv (σ k))).comp_memLp' hDH
  have e1 : MemLp (fun p => ∑ k, e12W A Θ σ k p * DH p (dirv (σ k))) 2 (volume.restrict Q) :=
    memLp_finsetSum _ fun k _ => e12_memLp_cmul hQ ((h1 k).mono hQV) (hD k)
  have e2 : MemLp (fun p => (∑ k, pd (e12W A Θ σ k) (σ k) p + e12V A b Θ σ p) * H p) 2
      (volume.restrict Q) :=
    e12_memLp_cmul hQ ((continuousOn_finsetSum _ fun k _ => (h2 k).mono hQV).add (h3.mono hQV))
      hH
  exact e1.neg.sub e2

theorem e12_int_F_slice {V : Set (P n)} (hV : IsOpen V) {A : P n → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i k, ContDiffOn ℝ ∞ (fun p => A p i k) V) {b : P n → Fin n → ℂ}
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun p => b p i) V) {Θ : P n → ℂ} (hΘ : ContDiffOn ℝ ∞ Θ V)
    (σ : Fin n → Fin n ⊕ Fin n) {K : Set (E n)} (hK : IsCompact K) {ι : E n → P n}
    (hι : Continuous ι) (hKV : MapsTo ι K V) {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ}
    (hH : IntegrableOn (fun w => H (ι w)) K)
    (hDH : ∀ k, IntegrableOn (fun w => DH (ι w) (dirv (σ k))) K) :
    IntegrableOn (fun w => e12F A b σ Θ H DH (ι w)) K := by
  obtain ⟨h1, h2, h3⟩ := e12_coeff_cont hV hA hb hΘ σ
  have e1 : IntegrableOn (fun w => ∑ k, e12W A Θ σ k (ι w) * DH (ι w) (dirv (σ k))) K :=
    integrable_finsetSum _ fun k _ =>
      (hDH k).continuousOn_mul ((h1 k).comp hι.continuousOn hKV) hK
  have hc : ContinuousOn (fun w => ∑ k, pd (e12W A Θ σ k) (σ k) (ι w) + e12V A b Θ σ (ι w)) K :=
    (continuousOn_finsetSum _ fun k _ => (h2 k).comp hι.continuousOn hKV).add
      (h3.comp hι.continuousOn hKV)
  have e2 := hH.continuousOn_mul hc hK
  exact e1.neg.sub e2

/-- Masking: the commutator `F` may be replaced by `Fz` (equal to it a.e. on `O`) restricted to
`M`, which contains almost all of the band `D ⊆ O`, provided `F` vanishes off the band where the
test does not. -/
theorem e12_mask {O D M : Set (P n)} (hDO : D ⊆ O) (hMD : M ⊆ D) {F Fz φ : P n → ℂ}
    (hF : ∀ᵐ p ∂volume.restrict O, F p = Fz p) (hM : ∀ᵐ p, p ∈ D → p ∈ M)
    (hoff : ∀ p, p ∉ D → φ p ≠ 0 → F p = 0) :
    ∫ p, F p * φ p = ∫ p, M.indicator Fz p * φ p := by
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hF, hM] with p h1 h2
  by_cases hp : p ∈ D
  · rw [indicator_of_mem (h2 hp), h1 (hDO hp)]
  · by_cases hφ : φ p = 0
    · simp [hφ]
    · rw [hoff p hp hφ, indicator_of_notMem (fun h => hp (hMD h))]

/-- `L²_loc` of a masked commutator. -/
theorem e12_mask_L2 {O D M : Set (P n)} (hDO : D ⊆ O) (hMD : M ⊆ D) {Fz : P n → ℂ}
    (hM : ∀ᵐ p, p ∈ D → p ∈ M) {K : Set (P n)} (hK : IsCompact K) (hDK : IsCompact (D ∩ K))
    (hF : MemLp Fz 2 (volume.restrict (D ∩ K))) :
    MemLp (M.indicator Fz) 2 (volume.restrict K) := by
  have h1 : MemLp ((D ∩ K).indicator Fz) 2 volume :=
    (memLp_indicator_iff_restrict hDK.measurableSet.nullMeasurableSet).2 hF
  refine (h1.restrict K).ae_eq ?_
  filter_upwards [ae_restrict_of_ae hM, ae_restrict_mem hK.measurableSet] with p hp hpK
  by_cases hpD : p ∈ D
  · rw [indicator_of_mem (show p ∈ D ∩ K from ⟨hpD, hpK⟩), indicator_of_mem (hp hpD)]
  · rw [indicator_of_notMem (show p ∉ D ∩ K from fun h => hpD h.1),
      indicator_of_notMem (fun h => hpD (hMD h))]

end LocalCalderon.Thm21.E12
