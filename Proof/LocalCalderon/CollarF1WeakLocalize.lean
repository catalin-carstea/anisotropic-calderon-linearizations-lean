module

public import Proof.LocalCalderon.CollarF1Mollify
public import Proof.LocalCalderon.CollarF2WeakCutoff
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Proof.LocalCalderon.ENodeE1Reg
import Mathlib

/-! Localizing a weak H² jet to a compact subset of the ambient outer
collar while preserving it on the energy region. -/

public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy
open Set MeasureTheory TopologicalSpace Filter TauCeti LocalCalderon.Thm21 Trace
open scoped ContDiff Topology ENNReal
variable {n : ℕ}
set_option maxSynthPendingDepth 4
set_option synthInstance.maxHeartbeats 250000

private theorem compact_weakFDeriv_global {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {O : Opens (P n)} {K : Set (P n)} {u : P n → F}
    {Du : P n → P n →L[ℝ] F} (hK : IsClosed K) (hKO : K ⊆ O)
    (hu : HasWeakFDerivOn volume O u Du) (huz : ∀ p ∉ K, u p = 0)
    (hDz : ∀ p ∉ K, Du p = 0) :
    HasWeakFDerivOn volume ⊤ u Du := by
  let W : Opens (P n) := ⟨Kᶜ, hK.isOpen_compl⟩
  have hm := ae_restrict_mem W.isOpen.measurableSet (μ := volume)
  have hw : HasWeakFDerivOn volume W u Du := by
    have h := hasWeakFDerivOn_const (Ω := W) (μ := volume) (0 : F)
    exact (h.congr_ae (hm.mono fun p hp => (huz p hp).symm)).congr_ae_deriv
      (hm.mono fun p hp => (hDz p hp).symm)
  have hsup : O ⊔ W = ⊤ := by
    apply Opens.ext
    ext p
    constructor
    · intro _
      exact Opens.mem_top _
    · intro _
      change p ∈ O ∨ p ∉ K
      by_cases hp : p ∈ K
      · exact Or.inl (hKO hp)
      · exact Or.inr hp
  have hh := hu.sup hw
  rwa [hsup] at hh

private theorem memLp_global_of_zero_off {F : Type*} [NormedAddCommGroup F]
    {K : Set (P n)} {u : P n → F} (hKm : MeasurableSet K)
    (hu : MemLp u 2 (volume.restrict K)) (huz : ∀ p ∉ K, u p = 0) : MemLp u 2 volume := by
  have h : K.indicator u = u := by
    funext p
    by_cases hp : p ∈ K
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp, huz p hp]
  exact h ▸ (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 hu

private theorem cutoff_jets_at_constant {φ : P n → ℝ} {p : P n}
    {u : P n → ℂ} {Du : P n → P n →L[ℝ] ℂ} {D2u : P n → P n →L[ℝ] P n →L[ℝ] ℂ}
    {c : ℝ} (hφ : φ =ᶠ[nhds p] fun _ => c) :
    (φ p • u p = c • u p) ∧ (cutoffJetFirst φ u Du p = c • Du p) ∧
      cutoffJetSecond φ u Du D2u p = c • D2u p := by
  have hv : φ p = c := hφ.self_of_nhds
  have hd : fderiv ℝ φ p = 0 := by simp [hφ.fderiv_eq]
  have hm : cutoffJetMap φ =ᶠ[nhds p] fun _ => 0 := by
    filter_upwards [hφ.fderiv (𝕜 := ℝ)] with q hq
    have hq' : fderiv ℝ φ q = 0 := by simp [hq]
    simp only [cutoffJetMap, hq', map_zero]
  have hmp : cutoffJetMap φ p = 0 := hm.self_of_nhds
  have hmd : fderiv ℝ (cutoffJetMap φ) p = 0 := by simp [hm.fderiv_eq]
  simp [cutoffJetFirst, cutoffJetSecond, hv, hd, hmp, hmd]

theorem localize_weak_H2 {O B A : Opens (P n)} {Q : Set (P n)}
    (hQ : IsCompact Q) (hQB : Q ⊆ B) (hBO : B ≤ O) (hAO : A ≤ O)
    {u : P n → ℂ} {Du : P n → P n →L[ℝ] ℂ} {D2u : P n → P n →L[ℝ] P n →L[ℝ] ℂ}
    (hu : HasWeakFDerivOn volume O u Du) (hDu : HasWeakFDerivOn volume O Du D2u)
    (hloc : ∀ K ⊆ (O : Set (P n)), IsCompact K →
      MemLp u 2 (volume.restrict K) ∧ MemLp Du 2 (volume.restrict K) ∧
        MemLp D2u 2 (volume.restrict K))
    (huz : ∀ p ∈ A, p ∉ Q → u p = 0) :
    ∃ v : P n → ℂ, ∃ Dv : P n → P n →L[ℝ] ℂ, ∃ D2v : P n → P n →L[ℝ] P n →L[ℝ] ℂ,
      HasCompactSupport v ∧ tsupport v ⊆ B ∧
      MemLp v 2 volume ∧ MemLp Dv 2 volume ∧ MemLp D2v 2 volume ∧
      HasWeakFDerivOn volume ⊤ v Dv ∧ HasWeakFDerivOn volume ⊤ Dv D2v ∧
      v =ᵐ[volume.restrict A] u ∧ Dv =ᵐ[volume.restrict A] Du ∧ D2v =ᵐ[volume.restrict A] D2u := by
  obtain ⟨φ, hφ, -, hφQ, hφc, hφB⟩ := hQ.exists_contDiff_cutoff_eventuallyEq_one B.isOpen hQB
  let K := tsupport φ
  let v := fun q => φ q • u q
  let Dv := cutoffJetFirst φ u Du
  let D2v := cutoffJetSecond φ u Du D2u
  have hKO : K ⊆ O := hφB.trans hBO
  have hK : IsClosed K := isClosed_tsupport _
  have hzero (x : P n) (hx : x ∉ K) : v x = 0 ∧ Dv x = 0 ∧ D2v x = 0 := by
    have hz := cutoff_jets_at_constant (u := u) (Du := Du) (D2u := D2u) (c := (0 : ℝ))
      (notMem_tsupport_iff_eventuallyEq.mp hx)
    simpa only [v, Dv, D2v, zero_smul] using hz
  obtain ⟨hv, hDv⟩ := weak_cutoff_jets hφ hu hDu
  obtain ⟨hK₁, hK₂, hK₃⟩ := hloc K hKO hφc
  obtain ⟨hL₁, hL₂, hL₃⟩ := weak_cutoff_memLp hφc hφ hK₁ hK₂ hK₃
  have hsupport : tsupport v ⊆ K := by
    refine closure_minimal ?_ hK
    intro x hx
    by_contra h
    exact hx (hzero x h).1
  have hEq : v =ᵐ[volume.restrict A] u := by
    filter_upwards [ae_restrict_mem A.isOpen.measurableSet (μ := volume)] with x hx
    by_cases h : x ∈ Q
    · change φ x • u x = u x
      rw [(hφQ x h).self_of_nhds, one_smul]
    · simp [v, huz x hx h]
  have hEqD : Dv =ᵐ[volume.restrict A] Du :=
    ((hv.mono hAO).congr_ae hEq).ae_eq (hu.mono hAO)
  have hEqD2 : D2v =ᵐ[volume.restrict A] D2u :=
    ((hDv.mono hAO).congr_ae hEqD).ae_eq (hDu.mono hAO)
  exact ⟨v, Dv, D2v, hφc.of_isClosed_subset (isClosed_tsupport _) hsupport, hsupport.trans hφB,
    memLp_global_of_zero_off hK.measurableSet hL₁ (fun x hx => (hzero x hx).1),
    memLp_global_of_zero_off hK.measurableSet hL₂ (fun x hx => (hzero x hx).2.1),
    memLp_global_of_zero_off hK.measurableSet hL₃ (fun x hx => (hzero x hx).2.2),
    compact_weakFDeriv_global hK hKO hv (fun x hx => (hzero x hx).1) (fun x hx => (hzero x hx).2.1),
    compact_weakFDeriv_global hK hKO hDv (fun x hx => (hzero x hx).2.1) (fun x hx => (hzero x hx).2.2),
    hEq, hEqD, hEqD2⟩

end LocalCalderon.Thm21.Geom.Energy
