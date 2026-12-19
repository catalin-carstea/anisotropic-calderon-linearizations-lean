module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.GreenWkpGain
public import Proof.LocalCalderon.InteriorH2
public import TauCeti.Analysis.Sobolev.Wkp.InteriorMorrey
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import Mathlib
import TauCeti.Topology.Sets.Opens

/-! B0, step 1: continuity of the precise representative of a very weak solution whose right
side is locally `Lʳ` with `n < 2r`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 Metric
open TauCeti TauCeti.MeasureTheory
open scoped ContDiff Topology ENNReal NNReal

variable {n : ℕ}

/-- The precise representative used throughout B0. -/
def prep (u : E n → ℂ) : E n → ℂ := preciseRepresentative volume u

theorem admissible_mono {L : Op n} {Ω W : Set (E n)} (h : L.Admissible Ω) (hW : W ⊆ Ω) :
    L.Admissible W := by
  obtain ⟨ha, hb, hc, κ, m, hκ, hκ0, hm, ham⟩ := h
  exact ⟨fun i k => (ha i k).mono hW, fun i => (hb i).mono hW,
    fun K hK hKc => hc K (hK.trans hW) hKc, κ, m, hκ.mono hW, fun x hx => hκ0 x (hW hx),
    ⟨fun i k => (hm.1 i k).mono hW, fun x hx => hm.2 x (hW hx)⟩, fun x hx => ham x (hW hx)⟩

theorem l2Loc_mono {F : Type*} [NormedAddCommGroup F] {Ω W : Set (E n)} {u : E n → F}
    (h : L2Loc Ω u) (hW : W ⊆ Ω) : L2Loc W u :=
  fun K hK hKc => h K (hK.trans hW) hKc

theorem veryWeakSol_mono {L : Op n} {Ω W : Set (E n)} {u f : E n → ℂ}
    (h : VeryWeakSol L Ω u f) (hW : W ⊆ Ω) : VeryWeakSol L W u f :=
  ⟨l2Loc_mono h.1 hW, fun φ h1 h2 h3 => h.2 φ h1 h2 (h3.trans hW)⟩

theorem l2Loc_locallyIntegrableOn {W : Set (E n)} (hW : IsOpen W) {u : E n → ℂ}
    (h : L2Loc W u) : LocallyIntegrableOn u W volume := by
  rw [locallyIntegrableOn_iff hW.isLocallyClosed]
  intro K hK hKc
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  exact (h K hK hKc).integrable (by norm_num)

/-- **Continuity of the precise representative.**  A very weak solution with locally `Lʳ`
right side (`n < 2r`) on `W` has a continuous precise representative on `W`, equal to it a.e. -/
theorem prep_continuousOn (hn : 2 ≤ n) {M : Op n} {Ω : Opens (E n)} (hM : M.Admissible Ω)
    {u f : E n → ℂ} (hsol : VeryWeakSol M Ω u f) (hf2 : L2Loc (Ω : Set (E n)) f)
    {W : Opens (E n)} (hWΩ : (W : Set (E n)) ⊆ Ω) {r : ℝ≥0} [Fact (1 ≤ (r : ℝ≥0∞))]
    (hr : 2 ≤ r) (hnr : (n : ℝ≥0∞) < 2 * r)
    (hfr : ∀ K ⊆ (W : Set (E n)), IsCompact K → MemLp f r (volume.restrict K)) :
    ContinuousOn (prep u) W ∧ u =ᵐ[volume.restrict (W : Set (E n))] prep u := by
  have hMW : M.Admissible (W : Set (E n)) := admissible_mono hM hWΩ
  have hsolW : VeryWeakSol M (W : Set (E n)) u f := veryWeakSol_mono hsol hWΩ
  obtain ⟨Du, D2u, hH2, hjet⟩ := interiorH2 n M W hMW u f (l2Loc_mono hf2 hWΩ) hsolW
  have hreg : RegW W u r := regW_exists hn hMW hH2 hjet hr hfr
  have hli : LocallyIntegrableOn u W volume := l2Loc_locallyIntegrableOn W.isOpen hsolW.1
  refine ⟨?_, ae_eq_restrict_preciseRepresentative W.isOpen hli⟩
  intro x hx
  obtain ⟨V, hxV, hVW, hVc⟩ := Opens.exists_mem_and_isCompact_closure hx
  obtain ⟨wr, hwr⟩ := hreg V hVc hVW Complex.reCLM
  obtain ⟨wi, hwi⟩ := hreg V hVc hVW Complex.imCLM
  have hfin : (Module.finrank ℝ (E n) : ℝ≥0∞) < 2 * (r : ℝ≥0∞) := by
    rw [finrank_euclideanSpace_fin]; exact hnr
  have cr := Wkp.continuousOn_preciseRepresentative hfin wr
  have ci := Wkp.continuousOn_preciseRepresentative hfin wi
  set g : E n → ℂ := fun z =>
    (((preciseRepresentative volume (Wkp.value 2 wr : E n → ℝ) z : ℝ)) : ℂ) +
    (((preciseRepresentative volume (Wkp.value 2 wi : E n → ℝ) z : ℝ)) : ℂ) * Complex.I
  have hg : ContinuousOn g V :=
    (Complex.continuous_ofReal.comp_continuousOn cr).add
      ((Complex.continuous_ofReal.comp_continuousOn ci).mul continuousOn_const)
  have hVsub : (V : Set (E n)) ⊆ W := subset_closure.trans hVW
  have hae : u =ᵐ[volume.restrict (V : Set (E n))] g := by
    have er := Wkp.ae_eq_preciseRepresentative 2 wr
    have ei := Wkp.ae_eq_preciseRepresentative 2 wi
    filter_upwards [hwr, hwi, er, ei] with z h1 h2 h3 h4
    apply Complex.ext
    · simp only [g, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      rw [← h3, h1]; simp
    · simp only [g, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
      rw [← h4, h2]; simp
  have heq : EqOn (prep u) g V :=
    eqOn_preciseRepresentative_of_continuousOn V.isOpen (hli.mono_set hVsub) hae hg
  have hcV : ContinuousOn (prep u) V := hg.congr heq
  exact (hcV.continuousAt (V.isOpen.mem_nhds hxV)).continuousWithinAt

end LocalCalderon.Thm21.GK0
