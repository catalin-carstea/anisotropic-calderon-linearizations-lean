module

public import Proof.LocalCalderon.GlobalG9Glue
import Mathlib

/-! # G9, assembly of the extension on an arbitrary open set `V` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.G9
open Set MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem H2c.congr {Ω : Opens (E n)} {a w : E n → F} {D : Fin n → E n → F}
    {DD : Fin n → Fin n → E n → F} (h : H2c Ω a D DD) (hw : ∀ z ∈ Ω, a z = w z) :
    H2c Ω w D DD :=
  ⟨fun i => (h.1 i).congr_ae (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hw), h.2⟩

theorem hasCompactSupport_th1 {θ : E n → ℝ} (hθ : HasCompactSupport θ) (i : Fin n) :
    HasCompactSupport (th1 θ i) := hθ.fderiv_apply (𝕜 := ℝ) (axis i)

theorem hasCompactSupport_th2 {θ : E n → ℝ} (hθ : HasCompactSupport θ) (i j : Fin n) :
    HasCompactSupport (th2 θ i j) := (hasCompactSupport_th1 hθ i).fderiv_apply (𝕜 := ℝ) (axis j)

/-- Multiplying smooth compactly supported `θ` into `L²` jets. -/
theorem memLp_smul_jet {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    {μ : Measure (E n)} {W : E n → F} {DW : Fin n → E n → F} {DDW : Fin n → Fin n → E n → F}
    (hW : MemLp W 2 μ) (hDW : ∀ i, MemLp (DW i) 2 μ) (hDDW : ∀ i j, MemLp (DDW i j) 2 μ) :
    MemLp (fun x => θ x • W x) 2 μ ∧
      (∀ i, MemLp (fun x => θ x • DW i x + th1 θ i x • W x) 2 μ) ∧
      ∀ i j, MemLp (fun x => (θ x • DDW i j x + th1 θ j x • DW i x) +
        (th1 θ i x • DW j x + th2 θ i j x • W x)) 2 μ := by
  have c0 := hθ.continuous
  have c1 := fun i => (contDiff_th1 hθ i).continuous
  have c2 := fun i j => (contDiff_th2 hθ i j).continuous
  have k1 := hasCompactSupport_th1 hθc
  have k2 := hasCompactSupport_th2 hθc
  refine ⟨memLp_smul_bdd c0 hθc hW, fun i => ?_, fun i j => ?_⟩
  · exact (memLp_smul_bdd c0 hθc (hDW i)).add (memLp_smul_bdd (c1 i) (k1 i) hW)
  · exact ((memLp_smul_bdd c0 hθc (hDDW i j)).add (memLp_smul_bdd (c1 j) (k1 j) (hDW i))).add
      ((memLp_smul_bdd (c1 i) (k1 i) (hDW j)).add (memLp_smul_bdd (c2 i j) (k2 i j) hW))

theorem contDiff_mul_of_contDiffOn {β θ : E n → ℝ} {V : Opens (E n)} (hβ : ContDiff ℝ ∞ β)
    (hβV : tsupport β ⊆ V) (hθ : ContDiffOn ℝ ∞ θ V) : ContDiff ℝ ∞ (fun z => β z * θ z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ (V : Set (E n))
  · exact hβ.contDiffAt.mul (hθ.contDiffAt (V.isOpen.mem_nhds hz))
  · have hz' : z ∉ tsupport β := fun h => hz (hβV h)
    have : (fun z => β z * θ z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with y hy
      simp [hy]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq this

theorem indicator_psi {ψ : E n → ℝ} {u : E n → F} {y : E n} (hy : ψ y = 1) :
    (up : Set (E n)).indicator (fun x => ψ x • u x) y = (up : Set (E n)).indicator u y := by
  by_cases hyu : y ∈ (up : Set (E n))
  · simp [indicator_of_mem hyu, hy]
  · simp [indicator_of_notMem hyu]

end LocalCalderon.G9
