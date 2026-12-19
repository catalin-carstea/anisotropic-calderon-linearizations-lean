module

public import Proof.LocalCalderon.TransportMult
public import Proof.LocalCalderon.TransportGhost
public import Proof.LocalCalderon.WeakGreenHalf
public import Proof.LocalCalderon.WeakGreenLp
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.SmoothDens
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal Manifold

variable {n : ℕ} [NeZero n]

/-- A weak derivative of a compactly supported function on an open set containing the support is
a weak derivative on the whole space. -/
theorem hasWeakLineDerivOn_top_of_support {W : Opens (E n)} {K : Set (E n)} (hK : IsCompact K)
    (hKW : K ⊆ (W : Set (E n))) {f v : E n → ℂ} {a : E n}
    (hf : MemLp f 2 volume) (hv : MemLp v 2 volume)
    (hfK : ∀ y ∉ K, f y = 0) (hvK : ∀ y ∉ K, v y = 0)
    (h : TauCeti.HasWeakLineDerivOn volume W f v a) :
    TauCeti.HasWeakLineDerivOn volume ⊤ f v a := by
  let Kc : Opens (E n) := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  have hKc : TauCeti.HasWeakLineDerivOn volume Kc f v a := by
    have hfi : LocallyIntegrableOn f (Kc : Set (E n)) volume :=
      (hf.locallyIntegrable (by norm_num)).locallyIntegrableOn _
    have hvi : LocallyIntegrableOn v (Kc : Set (E n)) volume :=
      (hv.locallyIntegrable (by norm_num)).locallyIntegrableOn _
    refine (TauCeti.hasWeakLineDerivOn_iff hfi hvi).2 fun φ hφ hc hs => ?_
    have h1 : ∀ x, lineDeriv ℝ φ x a • f x = 0 := fun x => by
      by_cases hx : x ∈ K
      · have hxs : x ∉ tsupport φ := fun h' => hs h' hx
        have : lineDeriv ℝ φ x a = 0 := by
          rw [((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv,
            fderiv_of_notMem_tsupport ℝ hxs]
          rfl
        rw [this, zero_smul]
      · rw [hfK x hx, smul_zero]
    have h2 : ∀ x, φ x • v x = 0 := fun x => by
      by_cases hx : x ∈ K
      · have hxs : x ∉ tsupport φ := fun h' => hs h' hx
        rw [image_eq_zero_of_notMem_tsupport hxs, zero_smul]
      · rw [hvK x hx, smul_zero]
    simp [h1, h2]
  have hcover : (⨆ b : Bool, (if b then W else Kc) : Opens (E n)) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    rw [Opens.mem_iSup]
    by_cases hx : x ∈ K
    · exact ⟨true, by simpa using hKW hx⟩
    · exact ⟨false, by simpa [Kc] using hx⟩
  rw [← hcover, TauCeti.hasWeakLineDerivOn_iSup_iff]
  intro b
  cases b
  · simpa using hKc
  · simpa using h

/-- The zero extension of a cut-off chart datum is a compactly supported `W^{1,2}(ℝⁿ)` function. -/
theorem chart_localize {O : Set (E n)} (hO : IsOpen O)
    {w : E n → ℂ} {d : Fin n → E n → ℂ}
    (hw : LocalL2 (O ∩ range (𝓡∂ n)) w) (hd : ∀ i, LocalL2 (O ∩ range (𝓡∂ n)) (d i))
    (hby : ∀ i, ByParts (O ∩ range (𝓡∂ n)) i w (d i))
    {ρ : E n → ℂ} (hρ : ContDiffOn ℝ ∞ ρ (O ∩ range (𝓡∂ n)))
    {K : Set (E n)} (hK : IsCompact K) (hKT : K ⊆ O ∩ range (𝓡∂ n))
    (hρK : ∀ y ∈ O ∩ range (𝓡∂ n), y ∉ K → ρ y = 0) :
    MemLp ((O ∩ range (𝓡∂ n)).indicator (fun y => ρ y * w y)) 2 volume ∧
    (∀ i, MemLp ((O ∩ range (𝓡∂ n)).indicator
      (fun y => ρ y * d i y + dpart i ρ y * w y)) 2 volume) ∧
    (∀ y ∉ K, (O ∩ range (𝓡∂ n)).indicator (fun y => ρ y * w y) y = 0) ∧
    (∀ i, ∀ y ∉ K, (O ∩ range (𝓡∂ n)).indicator
      (fun y => ρ y * d i y + dpart i ρ y * w y) y = 0) ∧
    ∀ i, TauCeti.HasWeakLineDerivOn volume ⊤ ((O ∩ range (𝓡∂ n)).indicator (fun y => ρ y * w y))
      ((O ∩ range (𝓡∂ n)).indicator (fun y => ρ y * d i y + dpart i ρ y * w y)) (axis i) := by
  set T := O ∩ range (𝓡∂ n) with hTdef
  have hT : RelOpen T := ⟨O, hO, rfl⟩
  have hdρ : ∀ i y, y ∈ T → y ∉ K → dpart i ρ y = 0 := by
    intro i y hyT hyK
    have hev : ρ =ᶠ[𝓝[range (𝓡∂ n)] y] fun _ => (0 : ℂ) := by
      have hopen : IsOpen (O ∩ Kᶜ) := hO.inter hK.isClosed.isOpen_compl
      have hy : y ∈ O ∩ Kᶜ := ⟨hyT.1, hyK⟩
      filter_upwards [inter_mem_nhdsWithin (range (𝓡∂ n)) (hopen.mem_nhds hy)] with z hz
      exact hρK z ⟨hz.2.1, hz.1⟩ hz.2.2
    unfold dpart
    rw [hev.fderivWithin_eq (hρK y hyT hyK)]
    simp
  have hFK : ∀ y ∉ K, T.indicator (fun y => ρ y * w y) y = 0 := by
    intro y hy
    by_cases hyT : y ∈ T
    · simp [Set.indicator_of_mem hyT, hρK y hyT hy]
    · simp [Set.indicator_of_notMem hyT]
  have hGK : ∀ i, ∀ y ∉ K, T.indicator (fun y => ρ y * d i y + dpart i ρ y * w y) y = 0 := by
    intro i y hy
    by_cases hyT : y ∈ T
    · simp [Set.indicator_of_mem hyT, hρK y hyT hy, hdρ i y hyT hy]
    · simp [Set.indicator_of_notMem hyT]
  have hρw : LocalL2 T (fun y => ρ y * w y) :=
    LocalL2.smul_continuousOn (c := ρ) hρ.continuousOn hw
  have hρd : ∀ i, LocalL2 T (fun y => ρ y * d i y + dpart i ρ y * w y) := fun i =>
    (LocalL2.smul_continuousOn (c := ρ) hρ.continuousOn (hd i)).add
      (LocalL2.smul_continuousOn (c := dpart i ρ) (contDiffOn_dpart hT hρ i).continuousOn hw)
  have hmem : ∀ {f : E n → ℂ}, LocalL2 T f → (∀ y ∉ K, T.indicator f y = 0) →
      MemLp (T.indicator f) 2 volume := by
    intro f hf hfK
    have : T.indicator f = K.indicator f := by
      funext y
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hKT hy)]
      · rw [Set.indicator_of_notMem hy, hfK y hy]
    rw [this, memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
    exact hf K hKT hK
  have hmw := hmem hρw hFK
  have hmd := fun i => hmem (hρd i) (hGK i)
  refine ⟨hmw, hmd, hFK, hGK, fun i => ?_⟩
  have hg := hasWeakLineDerivOn_ghost hO hρw (hρd i) (byParts_mul hT hρ hw (hd i) (hby i))
  exact hasWeakLineDerivOn_top_of_support (W := ghostOpen hO) hK
    (fun y hy => Or.inl (hKT hy).1) hmw (hmd i) hFK (hGK i) hg

end LocalCalderon.SmoothDens
