module

public import Proof.LocalCalderon.GlobalN2ShiftedRead
import Proof.LocalCalderon.GlobalCapShift
import Mathlib

/-! # N2: transport of the signed coordinates and local coefficient fields -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N2

open Filter Set Cap
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

def coeffDomain (D : ProductBoundaryChart n M) : Set (E n) := splitL n ⁻¹' D.ambient

theorem nativeRead_mem (D : ProductBoundaryChart n M) {x : M} (hx : x ∈ D.coord.source) :
    nativeRead D x ∈ coeffDomain D ∩ range J := by
  have hm : D.coord x ∈ D.ambient ∩ (univ : Set (Zt n)) ×ˢ Ici (0 : ℝ) :=
    D.target_eq ▸ D.coord.map_source hx
  refine ⟨?_, mem_range_iff.2 ?_⟩
  · change splitL n ((splitL n).symm (D.coord x)) ∈ D.ambient
    rw [(splitL n).apply_symm_apply]
    exact hm.1
  · change 0 ≤ (splitL n).symm (D.coord x) 0
    rw [splitL_symm_zero']
    exact hm.2.2

theorem signedRead_mem (D : ProductBoundaryChart n M) {e : (Zt n × ℝ) ≃ (Zt n × ℝ)}
    {z₀ : Zt n} {r : ℝ} (hbox : Metric.closedBall z₀ r ×ˢ Icc (-r) r ⊆ D.ambient)
    (he : EqOn e id (Metric.ball z₀ r ×ˢ Ioo (-r) r)ᶜ)
    {x : M} (hx : x ∈ D.coord.source) : signedRead D e x ∈ coeffDomain D := by
  have hm : D.coord x ∈ D.ambient :=
    (D.target_eq ▸ D.coord.map_source hx : D.coord x ∈ D.ambient ∩ _).1
  change splitL n ((splitL n).symm (e.symm (D.coord x))) ∈ D.ambient
  rw [(splitL n).apply_symm_apply]
  apply (equiv_mem_of_fixes_outside (e := e) (U := D.ambient) (he.mono ?_) (e.symm (D.coord x))).mp
  · rwa [e.apply_symm_apply]
  · exact compl_subset_compl.mpr ((Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self).trans hbox)

theorem signedRead_cap_exterior {Γ : Set M} {D : ProductBoundaryChart n M}
    {z₀ : Zt n} {r : ℝ} {b : Zt n → ℝ} {e : (Zt n × ℝ) ≃ (Zt n × ℝ)}
    (C : ShiftedCapChart D Γ b e z₀ r) (hb : ∀ z, 0 ≤ b z ∧ b z < r)
    (hb₁ : {z | 0 < b z} = Metric.ball z₀ r)
    (hbox : Metric.closedBall z₀ r ×ˢ Icc (-r) r ⊆ D.ambient)
    (hT : ∀ v, (e v).1 = v.1) (hSeam : ∀ z, e (z, 0) = (z, b z))
    (hM : ∀ z, StrictMono (fun t => (e (z, t)).2))
    {x : M} (hx : x ∈ C.cap.E) : signedRead D e x ∉ range J := by
  rw [C.cap_eq] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' := pushedCap_target D hb hb₁ hbox hy
  change (splitL n).symm (e.symm (D.coord (D.coord.symm y))) ∉ range J
  rw [D.coord.right_inv hy', mem_range_iff, splitL_symm_zero']
  intro hn
  let w := e.symm y
  have hwy : y.1 = w.1 := (e.apply_symm_apply y) ▸ hT w
  have hle := (hM w.1).monotone (show 0 ≤ w.2 from hn)
  rw [hSeam w.1, Prod.mk.eta, e.apply_symm_apply, ← hwy] at hle
  exact (not_lt_of_ge hle) hy.2

variable {Γ : Set M} {Δ : Set N} {p : M} {Θ : M → N} {O : Set M}
variable (D : CommonProductCharts (n := n) Γ Δ p Θ O)

theorem nativeRead_preferred : nativeRead D.D₁ = extChartAt J p := by
  funext x
  change (splitL n).symm (D.D₁.coord x) = extChartAt J p x
  rw [D.native_coords]
  exact (splitL n).symm_apply_apply _

theorem nativeRead_comp_capMap {x : M} (hx : x ∈ D.D₁.coord.source) :
    nativeRead D.D₂ (capMap D x) = nativeRead D.D₁ x := by
  change (splitL n).symm (D.D₂.coord (capMap D x)) = (splitL n).symm (D.D₁.coord x)
  rw [capMap_coords D hx]

theorem nativeRead_comp_Θ_deriv (hO : IsOpen O) (hΘ : ContMDiffOn J J ∞ Θ O)
    {x : M} (hx : x ∈ D.D₁.coord.source) :
    (mfderiv J Ie (nativeRead D.D₂) (Θ x)).comp (mfderiv J J Θ x) =
      mfderiv J Ie (nativeRead D.D₁) x := by
  have hx₂ : Θ x ∈ D.D₂.coord.source := (capMap_eq D hx) ▸ capMap_mem D hx
  have hD := ((nativeRead_smooth D.D₂).contMDiffAt
    (D.D₂.open_source.mem_nhds hx₂)).mdifferentiableAt (by simp)
  have hΘd := (hΘ.contMDiffAt (hO.mem_nhds (D.source_sub hx))).mdifferentiableAt (by simp)
  have he : nativeRead D.D₂ ∘ Θ =ᶠ[𝓝 x] nativeRead D.D₁ :=
    mem_of_superset (D.D₁.open_source.mem_nhds hx) (fun y hy => by
      change nativeRead D.D₂ (Θ y) = nativeRead D.D₁ y
      rw [← capMap_eq D hy, nativeRead_comp_capMap D hy])
  have hh := he.mfderiv_eq (I := J) (I' := Ie)
  ext v
  have hv := congrArg (fun L : E n →L[ℝ] E n => L v) hh
  rw [mfderiv_comp x hD hΘd] at hv
  exact hv

theorem signedRead_comp_capMap_deriv (e : (Zt n × ℝ) ≃ (Zt n × ℝ)) (he : ContDiff ℝ ∞ e.symm)
    {x : M} (hx : x ∈ D.D₁.coord.source) :
    (mfderiv J Ie (signedRead D.D₂ e) (capMap D x)).comp (mfderiv J J (capMap D) x) =
      mfderiv J Ie (signedRead D.D₁ e) x := by
  have hD := ((signedRead_smooth D.D₂ he).contMDiffAt
    (D.D₂.open_source.mem_nhds (capMap_mem D hx))).mdifferentiableAt (by simp)
  have hΘd := ((capMap_smooth D).contMDiffAt (D.D₁.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have heq : signedRead D.D₂ e ∘ capMap D =ᶠ[𝓝 x] signedRead D.D₁ e :=
    mem_of_superset (D.D₁.open_source.mem_nhds hx) (fun y hy => by
      change (splitL n).symm (e.symm (D.D₂.coord (capMap D y))) =
        (splitL n).symm (e.symm (D.D₁.coord y))
      rw [capMap_coords D hy])
  have hh := heq.mfderiv_eq (I := J) (I' := Ie)
  ext v
  have hv := congrArg (fun L : E n →L[ℝ] E n => L v) hh
  rw [mfderiv_comp x hD hΘd] at hv
  exact hv

theorem pullOp_injective (Pb : PullOp n V) {L : E n →L[ℝ] E n} (hL : Function.Injective L) :
    Function.Injective (Pb.P L) := by
  let e : E n ≃L[ℝ] E n := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hL)
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (f := L.toLinearMap) hL))
  have hA : (L.comp (e.symm : E n →L[ℝ] E n)) = ContinuousLinearMap.id ℝ (E n) := by
    apply ContinuousLinearMap.ext
    intro v
    exact e.apply_symm_apply v
  intro a b h
  apply congrArg (Pb.P (e.symm : E n →L[ℝ] E n)) at h
  rw [← Pb.comp, ← Pb.comp, hA, Pb.id, Pb.id] at h
  exact h

end LocalCalderon.Global.N2
