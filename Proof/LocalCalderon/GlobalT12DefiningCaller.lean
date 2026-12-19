module

public import Proof.LocalCalderon.GlobalT12Defining
public import Proof.LocalCalderon.GlobalT7FieldKernel
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalPatchTopology
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib

@[expose] public section

open Set MeasureTheory
open scoped ContDiff Manifold Topology

namespace LocalCalderon.Global.T12

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n
local notation "Rr" => 𝓘(ℝ, ℝ)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
private theorem h1Zero_of_ae_neg {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {u w : M → ℂ} {Dw : Form n M} (hw : H1Zero w Dw) (h : u =ᵐ[μ] -w) :
    H1Zero u (-Dw) := by
  intro p
  let e := extChartAt J p
  have he : u ∘ e.symm =ᵐ[volume.restrict e.target] -(w ∘ e.symm) :=
    (hμ.ae_iff_chart p (fun x => u x = -w x)).1 (ae_restrict_of_ae h)
  obtain ⟨hL, hD, hb⟩ := hw p
  refine ⟨fun K hK hc => ((hL K hK hc).neg).ae_eq
    (ae_restrict_of_ae_restrict_of_subset hK he.symm), fun i => ?_, ?_⟩
  · refine ⟨fun K hK hc => (hD i).1 K hK hc |>.neg, ?_⟩
    exact (hD i).2.neg.congr_ae (ae_restrict_of_ae_restrict_of_subset interior_subset he.symm)
  · intro φ hφ hc hφs
    have hh := hb φ hφ hc hφs
    change (∫ y in e.target, partialD 0 φ y • u (e.symm y)) =
      -(∫ y in e.target, φ y • -(Dw (e.symm y) (frame p y 0)))
    rw [integral_congr_ae (he.mono fun y hy => by
      change u (e.symm y) = -w (e.symm y) at hy
      rw [hy])]
    simp only [smul_neg, integral_neg]
    exact congrArg Neg.neg hh

/-- A defining function whose derivative along the cap field has an (H^1_0) representative. -/
theorem harmonic_defining_field_component
    (hn : 3 ≤ n) {Γ : Set M} (hΓ : Patch n Γ) (c : Cap n Γ)
    {g g' : Metric n M} {μ μ' : Measure M} (hμ : MetricVolume g μ)
    (hμ' : MetricVolume g' μ') (hg : CapMetric c g g') {k k' : Tensor n M}
    (hk : SymmetricL2 k) (hck : CapTensor c k k') (hinv : Invisible g μ Γ k)
    {X : ∀ x : M, TangentSpace J x} (hX : LieOn g' k' X ((J).interior M))
    (hXE : ∀ x ∈ c.E, X x = 0) {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty)
    (hE₀E : closure E₀ ⊆ c.E) :
    ∃ (α t : M → ℝ) (w : M → ℂ) (Dw : Form n M),
      ContMDiff J Rr ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ E₀ ∧
      (∀ x, 0 ≤ α x) ∧ α ≠ 0 ∧ LaplaceSol g' μ' α t ∧
      (∀ x ∈ (J).interior M, 0 < t x) ∧
      (∀ x ∈ (J).boundary M, mfderiv J Rr t x ≠ 0) ∧
      H1Zero w Dw ∧
      (∀ᵐ x ∂μ', (((show ℝ from mfderiv J Rr t x (X x)) : ℝ) : ℂ) = -w x) ∧
      H1Zero (fun x => (((show ℝ from mfderiv J Rr t x (X x)) : ℝ) : ℂ)) (-Dw) := by
  have hb := c.patch_Γstar.1.mono c.patch_Γstar.2.1
  have hUi := c.E_interior
  have hU := (J).isOpen_interior (M := M) (n := ∞) (by simp)
  obtain ⟨α, t, hs, hc, hαE, hnn, hnz, ht, hp, hd⟩ :=
    exists_harmonic_defining_function hμ' hb hE₀ hne (hE₀E.trans hUi)
  obtain ⟨w, Dw, hw⟩ := exists_cap_BSol c hμ' hk hck ht.1
  refine ⟨α, t, w, Dw, hs, hc, hαE, hnn, hnz, ht, hp, hd, hw.1, ?_⟩
  have hm : μ'.restrict ((J).interior M) = μ' := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact (measure_eq_zero_iff_ae_notMem (μ := μ')).1 (G2.boundary_null hμ') |>.mono
      (fun x hx => ((J).isInteriorPoint_iff_not_isBoundaryPoint x).2 hx)
  have hfield := field_identity_from_cap hn hΓ c hμ hμ' hg hk hck hinv hU
    (isConnected_interior n M) Subset.rfl hUi hX hXE hE₀ hE₀E hs hαE ht hw
  rw [hm] at hfield
  exact ⟨hfield, h1Zero_of_ae_neg hμ' hw.1 hfield⟩

end LocalCalderon.Global.T12
