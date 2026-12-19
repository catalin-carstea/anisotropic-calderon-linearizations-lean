module

public import Proof.LocalCalderon.GlobalG11G8Pack
public import Proof.LocalCalderon.GlobalG11G8Transport
public import Proof.LocalCalderon.GlobalG6Main

@[expose] public section
noncomputable section
namespace LocalCalderon.G8
open Set MeasureTheory Filter TopologicalSpace TauCeti LocalCalderon.G6
open scoped ContDiff Manifold Topology ENNReal
variable {n : ℕ} [NeZero n]

/-- Package the chart jets on a bounded half-ball, retaining the zero face trace. -/
theorem package_halfBall {O : Set (E n)} (hO : IsOpen O)
    {B : Opens (E n)} (hBO : closure (B : Set (E n)) ⊆ O)
    (hBc : IsCompact (closure (B : Set (E n))))
    {U : E n → ℂ} {D : Fin n → E n → ℂ} {w : Fin n → Fin n → E n → ℂ}
    (hU : LocalL2 (O ∩ range (𝓡∂ n)) U)
    (hD : ∀ i, WeakPartial (O ∩ range (𝓡∂ n)) i U (D i))
    (hw : ∀ i j, WeakPartial (O ∩ range (𝓡∂ n)) j (D i) (w i j))
    (hb : ByParts (O ∩ range (𝓡∂ n)) 0 U (D 0)) (L : ℂ →L[ℝ] ℝ) :
    let Ω := B ⊓ Hn n
    ∃ v : Wkp (volume : Measure (E n)) Ω 2 2, ZeroE Ω B v ∧
      (Wkp.value 2 v : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] L ∘ U ∧
      (grad v : E n → E n) =ᵐ[volume.restrict (Ω : Set (E n))] vecOf (fun j => L ∘ D j) ∧
      (fun x => (Wkp.iteratedGradient 1 v x : E n →L[ℝ] E n))
        =ᵐ[volume.restrict (Ω : Set (E n))] hessOf (fun i j => L ∘ w i j) := by
  dsimp only
  let K := closure (B : Set (E n)) ∩ range (𝓡∂ n)
  have hK : IsCompact K := hBc.inter_right (𝓡∂ n).isClosed_range
  have hKT : K ⊆ O ∩ range (𝓡∂ n) := inter_subset_inter hBO Subset.rfl
  have hΩT : ((B ⊓ Hn n : Opens (E n)) : Set (E n)) ⊆ K := by
    intro y hy
    exact ⟨subset_closure hy.1, mem_range_iff.2 (le_of_lt hy.2)⟩
  have hΩI : ((B ⊓ Hn n : Opens (E n)) : Set (E n)) ⊆ interior (O ∩ range (𝓡∂ n)) := by
    rw [interior_inter_range hO]
    exact inter_subset_inter (subset_closure.trans hBO) Subset.rfl
  obtain ⟨v, hv, hg, hh⟩ := exists_wkp_two (Ω := B ⊓ Hn n)
    ((localL2_clm hU L K hKT hK).mono_measure (Measure.restrict_mono hΩT le_rfl))
    (fun i => ((weakPartial_clm (hD i) L).1 K hKT hK).mono_measure
      (Measure.restrict_mono hΩT le_rfl))
    (fun i j => ((weakPartial_clm (hw i j) L).1 K hKT hK).mono_measure
      (Measure.restrict_mono hΩT le_rfl))
    (fun i => (weakPartial_clm (hD i) L).2.mono hΩI)
    (fun i j => (weakPartial_clm (hw i j) L).2.mono hΩI)
  refine ⟨v, ?_, hv, hg, hh⟩
  intro ψ hψ hc hs
  have hv1 : (W1p.value (Wkp.lowerOrder 1 v) : E n → ℝ) =ᵐ[volume.restrict (B ⊓ Hn n : Opens (E n))] L ∘ U := by
    rwa [← Wkp.value_one, ← Wkp.value_succ 1 v]
  obtain ⟨v0, hv0⟩ := exists_w1p0_mul hO (localL2_clm hU L)
    (fun i => weakPartial_clm (hD i) L) (byParts_clm ⟨O, hO, rfl⟩ hU (hD 0).1 hb L)
    (subset_closure.trans hBO) hv1 hψ hc hs
  refine ⟨v0, ?_⟩
  simpa only [← Wkp.value_one, ← Wkp.value_succ 1 v] using hv0

end LocalCalderon.G8
