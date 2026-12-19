module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalElectricContactBall
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

/-- Recenter a coordinate patch by translating its Euclidean coordinates. -/
def CoordPatch.recenter (cp : CoordPatch n M) (p : E n) (hp : p ∈ cp.U) :
    CoordPatch n M where
  U := ⟨(fun y : E n => y + p) ⁻¹' cp.U, cp.U.isOpen.preimage (continuous_id.add continuous_const)⟩
  zero_mem := by
    change (0 : E n) + p ∈ cp.U
    rwa [zero_add]
  φ := fun y => cp.φ (y + p)
  ψ := fun x => cp.ψ x - p
  smooth := cp.smooth.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn (fun _ hy => hy)
  inv_smooth := by
    have heq : (fun y : E n => cp.φ (y + p)) '' ((fun y : E n => y + p) ⁻¹' ↑cp.U) =
        cp.φ '' (cp.U : Set (E n)) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y + p, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨y - p, by simpa using hy, by simp⟩
    change ContMDiffOn J Ie ∞ (fun x => cp.ψ x - p) ((fun y => cp.φ (y + p)) '' ((fun y : E n => y + p) ⁻¹' ↑cp.U))
    rw [heq]
    exact (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn cp.inv_smooth
  left_inv := fun y hy => by rw [cp.left_inv _ hy, add_sub_cancel_right]
  isOpen_image := by
    convert cp.isOpen_image using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y + p, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y - p, by simpa using hy, by simp⟩
  image_interior := by
    rintro _ ⟨y, hy, rfl⟩
    exact cp.image_interior ⟨y + p, hy, rfl⟩

/-- Restrict a chart to a smaller open coordinate domain containing its origin. -/
def CoordPatch.contactRestrict (c : CoordPatch n M) (U : Opens (E n))
    (hz : (0 : E n) ∈ U) (hU : U ≤ c.U) : CoordPatch n M where
  U := U
  zero_mem := hz
  φ := c.φ
  ψ := c.ψ
  smooth := c.smooth.mono hU
  inv_smooth := c.inv_smooth.mono (image_mono hU)
  left_inv := fun y hy => c.left_inv y (hU hy)
  isOpen_image := by
    have he : c.φ '' (U : Set (E n)) = c.φ '' (c.U : Set (E n)) ∩ c.ψ ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hU hy, rfl⟩, by simpa only [mem_preimage, c.left_inv y (hU hy)] using hy⟩
      · rintro ⟨⟨y, hy, rfl⟩, hxy⟩
        exact ⟨y, by simpa only [mem_preimage, c.left_inv y hy] using hxy, rfl⟩
    rw [he]
    exact c.inv_smooth.continuousOn.isOpen_inter_preimage c.isOpen_image U.isOpen
  image_interior := (image_mono hU).trans c.image_interior

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- Locate first contact inside the harmonic chart and translate to that contact.
The defining function can therefore be an ordinary squared distance in the final chart. -/
theorem exists_recentered_harmonic_contact (cp : CoordPatch n M)
    {O : Set M} (hO : IsOpen O) (hc : cp.φ 0 ∈ closure O) (hno : cp.φ 0 ∉ O)
    {u : Fin n → M → ℝ} {b : Fin n → ℝ}
    (hcoord : ∀ y ∈ (cp.U : Set (E n)), ∀ i, u i (cp.φ y) = y i + b i) :
    ∃ (wide c : CoordPatch n M) (I : Thm21.Interface n) (b' : Fin n → ℝ)
      (K : Set (E n)),
      c.φ = wide.φ ∧ c.ψ = wide.ψ ∧ IsCompact K ∧ (c.U : Set (E n)) ⊆ K ∧ K ⊆ wide.U ∧
      c.φ 0 ∉ O ∧ c.φ 0 ∈ closure O ∧ I.U = c.U ∧
      I.W ⊆ c.φ ⁻¹' O ∧ wide.φ '' (wide.U : Set (E n)) ⊆ cp.φ '' (cp.U : Set (E n)) ∧
      ∀ y ∈ (wide.U : Set (E n)), ∀ i, u i (wide.φ y) = y i + b' i := by
  let A := (cp.U : Set (E n)) ∩ cp.φ ⁻¹' O
  have hA : IsOpen A := cp.smooth.continuousOn.isOpen_inter_preimage cp.U.isOpen hO
  have horig : (0 : E n) ∈ closure A := by
    rw [mem_closure_iff]
    intro t ht hzt
    have hOpen : IsOpen (cp.φ '' ((cp.U : Set (E n)) ∩ t)) := by
      have heq : cp.φ '' ((cp.U : Set (E n)) ∩ t) =
          cp.φ '' (cp.U : Set (E n)) ∩ cp.ψ ⁻¹' t := by
        ext x
        constructor
        · rintro ⟨y, ⟨hy, hyt⟩, rfl⟩
          exact ⟨⟨y, hy, rfl⟩, by rwa [mem_preimage, cp.left_inv y hy]⟩
        · rintro ⟨⟨y, hy, rfl⟩, hyt⟩
          exact ⟨y, ⟨hy, by simpa only [mem_preimage, cp.left_inv y hy] using hyt⟩, rfl⟩
      rw [heq]
      exact cp.inv_smooth.continuousOn.isOpen_inter_preimage cp.isOpen_image ht
    obtain ⟨x, hx, hxO⟩ := mem_closure_iff.mp hc _ hOpen ⟨0, ⟨cp.zero_mem, hzt⟩, rfl⟩
    obtain ⟨y, ⟨hy, hyt⟩, rfl⟩ := hx
    exact ⟨y, hyt, hy, hxO⟩
  obtain ⟨q, r, p, _, hr, hp, hpA, hdist, _, hball⟩ :=
    ElectricContact.exists_touchingBall cp.U.isOpen hA cp.zero_mem horig (fun h => hno h.2)
  let wide := cp.recenter p hp
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (wide.U.isOpen.mem_nhds wide.zero_mem)
  let K := Metric.closedBall (0 : E n) (δ / 2)
  have hKU : K ⊆ wide.U := (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδU
  let U : Opens (E n) := ⟨Metric.ball (0 : E n) (δ / 2), Metric.isOpen_ball⟩
  have hUK : (U : Set (E n)) ⊆ K := Metric.ball_subset_closedBall
  let c := wide.contactRestrict U (Metric.mem_ball_self (half_pos hδ)) (hUK.trans hKU)
  have hnorm : ‖q - p‖ = r := by
    rw [← dist_eq_norm, dist_comm, hdist]
  obtain ⟨I, hI, hIW⟩ := ElectricContact.ballInterface c.U c.zero_mem hr hnorm
  refine ⟨wide, c, I, fun i => p i + b i, K, rfl, rfl, isCompact_closedBall _ _, hUK, hKU,
    ?_, ?_, hI, ?_, ?_, ?_⟩
  · intro h
    change cp.φ (0 + p) ∈ O at h
    rw [zero_add] at h
    exact hpA ⟨hp, h⟩
  · have hpB : p ∈ closure (Metric.ball q r) := by
      rw [closure_ball _ hr.ne']
      exact hdist.le
    change cp.φ (0 + p) ∈ closure O
    rw [zero_add, mem_closure_iff]
    intro t ht hpt
    have hOpen := cp.smooth.continuousOn.isOpen_inter_preimage cp.U.isOpen ht
    obtain ⟨y, hy, hyB⟩ := mem_closure_iff.mp hpB _ hOpen ⟨hp, hpt⟩
    exact ⟨cp.φ y, hy.2, (hball hyB).2⟩
  · intro y hy
    have hb := hIW hy
    rw [Metric.mem_ball, dist_eq_norm] at hb
    have heq : y + p - q = y - (q - p) := by abel
    have hy' : y + p ∈ Metric.ball q r := by
      rwa [Metric.mem_ball, dist_eq_norm, heq]
    exact (hball hy').2
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y + p, hy, rfl⟩
  · intro y hy i
    change u i (cp.φ (y + p)) = _
    rw [hcoord _ hy i]
    change (y i + p i) + b i = y i + (p i + b i)
    exact add_assoc _ _ _

end LocalCalderon.Global
