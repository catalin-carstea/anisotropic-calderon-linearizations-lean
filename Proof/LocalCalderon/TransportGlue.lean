module

public import Proof.LocalCalderon.TransportGhost
public import Proof.LocalCalderon.TransportZT
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-! Locality of the zero-trace datum: `ZT` on a relatively open subset of the half space follows
from a local normal form `ZTat` at each point. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

/-- Local normal form of a zero-trace datum near a point `y₀` of `T`. -/
def ZTat (T : Set (E n)) (w : E n → ℂ) (v : Fin n → E n → ℂ) (y₀ : E n) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ball y₀ r ∩ range (𝓡∂ n) ⊆ T ∧
    MemLp w 2 (volume.restrict (ball y₀ r ∩ range (𝓡∂ n))) ∧
    (∀ i, MemLp (v i) 2 (volume.restrict (ball y₀ r ∩ range (𝓡∂ n)))) ∧
    (∀ i, TauCeti.HasWeakLineDerivOn volume ⟨ball y₀ r, isOpen_ball⟩ (T.indicator w)
      (T.indicator (v i)) (axis i)) ∧
    ∀ i j, ∃ z, MemLp z 2 (volume.restrict (ball y₀ r ∩ range (𝓡∂ n))) ∧
      TauCeti.HasWeakLineDerivOn volume
        ⟨ball y₀ r ∩ {y | 0 < y 0}, isOpen_ball.inter isOpen_pos⟩ (v i) z (axis j)

theorem localL2_of_local {T : Set (E n)} (hTH : T ⊆ range (𝓡∂ n)) {f : E n → ℂ}
    (h : ∀ y ∈ T, ∃ r : ℝ, 0 < r ∧ MemLp f 2 (volume.restrict (ball y r ∩ range (𝓡∂ n)))) :
    LocalL2 T f := by
  intro K hKT hK
  choose! r hr hf using h
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun y hy => ball y (r y))
    (fun y hy => ball_mem_nhds y (hr y (hKT hy)))
  refine (memLp_biUnion (fun y : K => ball (y : E n) (r y) ∩ range (𝓡∂ n))
    (fun y => hf y (hKT y.2)) t).mono_measure (Measure.restrict_mono ?_ le_rfl)
  intro x hx
  have hx' := ht hx
  simp only [mem_iUnion] at hx'
  obtain ⟨y, hy, hxy⟩ := hx'
  simp only [mem_iUnion]
  exact ⟨y, hy, hxy, hTH (hKT hx)⟩

theorem byParts_of_local {T : Set (E n)} (hT : RelOpen T) {f v : E n → ℂ} {i : Fin n}
    (h : ∀ y ∈ T, ∃ r : ℝ, 0 < r ∧
      TauCeti.HasWeakLineDerivOn volume ⟨ball y r, isOpen_ball⟩ (T.indicator f) (T.indicator v)
        (axis i)) : ByParts T i f v := by
  have hT' := hT
  obtain ⟨O, hO, rfl⟩ := hT
  refine byParts_of_hasWeakLineDerivOn_ghost hO ?_
  rw [TauCeti.hasWeakLineDerivOn_iff_locally]
  intro x hx
  by_cases hx0 : 0 ≤ x 0
  · have hxT : x ∈ O ∩ range (𝓡∂ n) := by
      refine ⟨?_, mem_range_iff.mpr hx0⟩
      rcases hx with hx | hx
      · exact hx
      · exact absurd hx (not_lt.mpr hx0)
    obtain ⟨r, hr, hw⟩ := h x hxT
    exact ⟨⟨ball x r, isOpen_ball⟩, mem_ball_self hr, hw⟩
  · have hx0' : x 0 < 0 := not_le.mp hx0
    refine ⟨⟨{y | y 0 < 0}, isOpen_lt_zero⟩, hx0', ?_⟩
    have hz : ∀ z : E n, z 0 < 0 → (O ∩ range (𝓡∂ n)).indicator f z = 0 ∧
        (O ∩ range (𝓡∂ n)).indicator v z = 0 := by
      intro z hz
      have : z ∉ O ∩ range (𝓡∂ n) := fun hzm => absurd (mem_range_iff.mp hzm.2) (not_le.mpr hz)
      simp [this]
    have hm : MeasurableSet {y : E n | y 0 < 0} := isOpen_lt_zero.measurableSet
    refine ((TauCeti.hasWeakLineDerivOn_zero (μ := (volume : Measure (E n)))
      (Ω := ⟨{y | y 0 < 0}, isOpen_lt_zero⟩) (F := ℂ) (v := axis i)).congr_ae ?_).congr_ae_deriv ?_
    · exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun z hz' => by
        simp [(hz z hz').1])
    · exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun z hz' => by
        simp [(hz z hz').2])

theorem weakPartial_of_local {T : Set (E n)} (hT : RelOpen T) {f : E n → ℂ} {j : Fin n}
    (h : ∀ y ∈ T, ∃ r : ℝ, 0 < r ∧ ball y r ∩ range (𝓡∂ n) ⊆ T ∧
      ∃ z : E n → ℂ, MemLp z 2 (volume.restrict (ball y r ∩ range (𝓡∂ n))) ∧
        TauCeti.HasWeakLineDerivOn volume
          ⟨ball y r ∩ {y | 0 < y 0}, isOpen_ball.inter isOpen_pos⟩ f z (axis j)) :
    ∃ z, WeakPartial T j f z := by
  have hT' := hT
  obtain ⟨O, hO, hTO⟩ := hT
  choose! r hr hsub z hz1 hz2 using h
  let V : {y // y ∈ T} → Opens (E n) := fun y =>
    ⟨ball (y : E n) (r y) ∩ {y | 0 < y 0}, isOpen_ball.inter isOpen_pos⟩
  obtain ⟨z', hz', hae⟩ := TauCeti.exists_hasWeakLineDerivOn_iSup (μ := volume) (u := f)
    (v := axis j) V (fun y => z y) (fun y => hz2 y y.2)
  refine ⟨z', ?_, ?_⟩
  · refine localL2_of_local hT'.subset_range fun y hy => ⟨r y, hr y hy, ?_⟩
    have hDm : MeasurableSet (ball y (r y) ∩ range (𝓡∂ n)) :=
      isOpen_ball.measurableSet.inter isClosed_range_J.measurableSet
    have hD'm : MeasurableSet (ball y (r y) ∩ {y : E n | 0 < y 0}) :=
      (isOpen_ball.inter isOpen_pos).measurableSet
    have h1 := hae ⟨y, hy⟩
    have h2 := (ae_restrict_iff' hD'm).1 h1
    have hnull : ∀ᵐ x ∂(volume : Measure (E n)), x 0 ≠ 0 := by
      rw [ae_iff]; simpa using volume_face_eq_zero (n := n)
    refine (hz1 y hy).ae_eq ((ae_restrict_iff' hDm).2 ?_)
    filter_upwards [h2, hnull] with x hx hx0 hxD
    exact (hx ⟨hxD.1, lt_of_le_of_ne (mem_range_iff.mp hxD.2) (Ne.symm hx0)⟩).symm
  · have hle : (⟨interior T, isOpen_interior⟩ : Opens (E n)) ≤ ⨆ y, V y := by
      intro x hx
      have hx' : x ∈ O ∩ {y : E n | 0 < y 0} := by
        rw [← interior_inter_range hO, ← hTO]; exact hx
      have hxT : x ∈ T := by
        rw [hTO]; exact ⟨hx'.1, mem_range_iff.mpr hx'.2.le⟩
      have : x ∈ (V ⟨x, hxT⟩ : Set (E n)) := ⟨mem_ball_self (hr x hxT), hx'.2⟩
      exact (le_iSup V ⟨x, hxT⟩) this
    exact hz'.mono hle

theorem zt_glue {T : Set (E n)} (hT : RelOpen T) {w : E n → ℂ} {v : Fin n → E n → ℂ}
    (h : ∀ y ∈ T, ZTat T w v y) : ZT T w v := by
  refine ⟨?_, fun i => ⟨?_, ?_⟩, fun i j => ?_⟩
  · refine localL2_of_local hT.subset_range fun y hy => ?_
    obtain ⟨r, hr, -, hw, -⟩ := h y hy
    exact ⟨r, hr, hw⟩
  · refine localL2_of_local hT.subset_range fun y hy => ?_
    obtain ⟨r, hr, -, -, hv, -⟩ := h y hy
    exact ⟨r, hr, hv i⟩
  · refine byParts_of_local hT fun y hy => ?_
    obtain ⟨r, hr, -, -, -, hg, -⟩ := h y hy
    exact ⟨r, hr, hg i⟩
  · refine weakPartial_of_local hT fun y hy => ?_
    obtain ⟨r, hr, hsub, -, -, -, hz⟩ := h y hy
    obtain ⟨z, hz1, hz2⟩ := hz i j
    exact ⟨r, hr, hsub, z, hz1, hz2⟩

end LocalCalderon
