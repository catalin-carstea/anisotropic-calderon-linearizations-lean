module

public import Proof.LocalCalderon.Geometry
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Leibniz
public import TauCeti.Analysis.Sobolev.Wkp.Classical
import Mathlib

/-! **G7, Sobolev bookkeeping.** Functions represented, almost everywhere on an open set, by
elements of `W^{k,2}`, for real and complex values, and their closure properties: sums, products
with functions smooth near the closure, weak derivatives, restriction and order lowering. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G7
open Set MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- `f` agrees almost everywhere on `Ω` with an element of `W^{k,2}(Ω)`. -/
def WK (Ω : Opens (E n)) (k : ℕ) (f : E n → ℝ) : Prop :=
  ∃ w : Wkp (volume : Measure (E n)) Ω 2 k, (Wkp.value k w : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] f

/-- Real and imaginary parts of a complex function are in `W^{k,2}(Ω)`. -/
def CK (Ω : Opens (E n)) (k : ℕ) (F : E n → ℂ) : Prop :=
  WK Ω k (fun x => (F x).re) ∧ WK Ω k (fun x => (F x).im)

variable {Ω Ω' : Opens (E n)} {k j : ℕ} {f g : E n → ℝ}

namespace WK

theorem congr (h : WK Ω k f) (hfg : f =ᵐ[volume.restrict (Ω : Set (E n))] g) : WK Ω k g :=
  let ⟨w, hw⟩ := h; ⟨w, hw.trans hfg⟩

theorem add (hf : WK Ω k f) (hg : WK Ω k g) : WK Ω k (fun x => f x + g x) := by
  obtain ⟨w, hw⟩ := hf
  obtain ⟨v, hv⟩ := hg
  refine ⟨w + v, ?_⟩
  filter_upwards [Wkp.value_add_ae k w v, hw, hv] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

theorem neg (hf : WK Ω k f) : WK Ω k (fun x => -f x) := by
  obtain ⟨w, hw⟩ := hf
  refine ⟨-w, ?_⟩
  filter_upwards [Wkp.value_neg_ae k w, hw] with x h1 h2
  rw [h1, Pi.neg_apply, h2]

theorem sub (hf : WK Ω k f) (hg : WK Ω k g) : WK Ω k (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem zero : WK Ω k (fun _ => (0 : ℝ)) :=
  ⟨0, Wkp.value_zero_ae k⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → E n → ℝ} (h : ∀ i ∈ s, WK Ω k (F i)) :
    WK Ω k (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : WK Ω k (fun _ => (0 : ℝ)))
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

theorem mono_order (h : WK Ω k f) (hjk : j ≤ k) : WK Ω j f := by
  obtain ⟨w, hw⟩ := h
  exact ⟨Wkp.toOrderL hjk w, by rw [Wkp.value_toOrderL]; exact hw⟩

theorem restrict (h : WK Ω k f) (hle : Ω' ≤ Ω) : WK Ω' k f :=
  Wkp.exists_value_ae_eq_of_le hle h

/-- Multiplication by a function smooth near the compact closure. -/
theorem mul_left {U : Set (E n)} (hU : UniqueDiffOn ℝ U) (hΩ : IsCompact (closure (Ω : Set (E n))))
    (hΩU : closure (Ω : Set (E n)) ⊆ U) {ψ : E n → ℝ} (hψ : ContDiffOn ℝ ∞ ψ U)
    (h : WK Ω k f) : WK Ω k (fun x => ψ x * f x) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨v, hv⟩ := Wkp.exists_value_ae_eq_mul_of_contDiffOn hU hΩ hΩU k
    (hψ.of_le (by exact_mod_cast le_top)) w
  refine ⟨v, ?_⟩
  filter_upwards [hv, hw] with x h1 h2
  rw [h1, h2]

theorem of_contDiffOn_closure (hΩ : IsCompact (closure (Ω : Set (E n))))
    (hg : ContDiffOn ℝ ∞ g (closure (Ω : Set (E n)))) : WK Ω k g :=
  Wkp.exists_value_ae_eq_of_contDiffOn_closure hΩ k (hg.of_le (by exact_mod_cast le_top))

/-- A weak line derivative of a `W^{k+1,2}` function is in `W^{k,2}`. -/
theorem deriv (h : WK Ω (k + 1) f) {v : E n}
    (hd : HasWeakLineDerivOn (volume : Measure (E n)) Ω f g v) : WK Ω k g := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨d, hdd⟩ := Wkp.exists_hasWeakLineDerivOn_value k w v
  exact ⟨d, (hdd.congr_ae hw).ae_eq hd⟩

end WK

namespace CK

variable {F G : E n → ℂ}

theorem congr (h : CK Ω k F) (hfg : F =ᵐ[volume.restrict (Ω : Set (E n))] G) : CK Ω k G :=
  ⟨h.1.congr (hfg.mono fun x hx => by simp only [hx]),
    h.2.congr (hfg.mono fun x hx => by simp only [hx])⟩

theorem add (hF : CK Ω k F) (hG : CK Ω k G) : CK Ω k (fun x => F x + G x) :=
  ⟨by simpa using hF.1.add hG.1, by simpa using hF.2.add hG.2⟩

theorem zero : CK Ω k (fun _ => (0 : ℂ)) :=
  ⟨by simpa using (WK.zero : WK Ω k (fun _ => (0 : ℝ))),
    by simpa using (WK.zero : WK Ω k (fun _ => (0 : ℝ)))⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → E n → ℂ} (h : ∀ i ∈ s, CK Ω k (F i)) :
    CK Ω k (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : CK Ω k (fun _ => (0 : ℂ)))
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

theorem mono_order (h : CK Ω k F) (hjk : j ≤ k) : CK Ω j F :=
  ⟨h.1.mono_order hjk, h.2.mono_order hjk⟩

theorem restrict (h : CK Ω k F) (hle : Ω' ≤ Ω) : CK Ω' k F :=
  ⟨h.1.restrict hle, h.2.restrict hle⟩

theorem mul_left {U : Set (E n)} (hU : UniqueDiffOn ℝ U) (hΩ : IsCompact (closure (Ω : Set (E n))))
    (hΩU : closure (Ω : Set (E n)) ⊆ U) {ψ : E n → ℂ} (hψ : ContDiffOn ℝ ∞ ψ U)
    (h : CK Ω k F) : CK Ω k (fun x => ψ x * F x) := by
  have hr : ContDiffOn ℝ ∞ (fun x => (ψ x).re) U := Complex.reCLM.contDiff.comp_contDiffOn hψ
  have hi : ContDiffOn ℝ ∞ (fun x => (ψ x).im) U := Complex.imCLM.contDiff.comp_contDiffOn hψ
  refine ⟨?_, ?_⟩
  · have := (h.1.mul_left hU hΩ hΩU hr).sub (h.2.mul_left hU hΩ hΩU hi)
    simpa [Complex.mul_re] using this
  · have := (h.2.mul_left hU hΩ hΩU hr).add (h.1.mul_left hU hΩ hΩU hi)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Complex.mul_im]

theorem of_contDiffOn_closure (hΩ : IsCompact (closure (Ω : Set (E n))))
    (hg : ContDiffOn ℝ ∞ G (closure (Ω : Set (E n)))) : CK Ω k G :=
  ⟨WK.of_contDiffOn_closure hΩ (Complex.reCLM.contDiff.comp_contDiffOn hg),
    WK.of_contDiffOn_closure hΩ (Complex.imCLM.contDiff.comp_contDiffOn hg)⟩

theorem deriv (h : CK Ω (k + 1) F) {v : E n}
    (hd : HasWeakLineDerivOn (volume : Measure (E n)) Ω F G v) : CK Ω k G :=
  ⟨h.1.deriv (hd.clm_comp Complex.reCLM), h.2.deriv (hd.clm_comp Complex.imCLM)⟩

end CK

end LocalCalderon.G7
