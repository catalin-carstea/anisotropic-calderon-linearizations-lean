module

public import Proof.LocalCalderon.GlobalDefs
import Mathlib

/-! # Routine nodes C0, K3, G12 of the global layer -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

section C0

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

theorem Cap.disjoint_range : Cap.disjoint_rangeStmt n M := by
  intro _ _ _ _ _ _ Γ c
  rw [Set.disjoint_left]
  rintro y ⟨x, rfl⟩ hE
  have hEi := c.E_interior hE
  rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint x with hx | hx
  · have : c.emb x ∈ c.emb '' (𝓡∂ n).interior M := ⟨x, hx, rfl⟩
    rw [c.range_interior] at this
    exact this.2 (subset_closure hE)
  · have : c.emb x ∈ c.emb '' (𝓡∂ n).boundary M := ⟨x, hx, rfl⟩
    rcases c.boundary_image this with hb | hf
    · exact (𝓡∂ n).disjoint_interior_boundary.le_bot ⟨hEi, hb⟩
    · rw [c.isOpen_E.frontier_eq] at hf
      exact hf.2 hE

end C0

section K3

variable {n : ℕ}

theorem Thm21.d1_congr_eventually {f g : E n → ℂ} {x : E n} (h : f =ᶠ[𝓝 x] g) (i : Fin n) :
    Thm21.d1 f i x = Thm21.d1 g i x := by
  unfold Thm21.d1; rw [h.fderiv_eq]

theorem Thm21.d2_congr_eventually {f g : E n → ℂ} {x : E n} (h : f =ᶠ[𝓝 x] g) (i k : Fin n) :
    Thm21.d2 f i k x = Thm21.d2 g i k x := by
  unfold Thm21.d2
  have : fderiv ℝ (fun z => fderiv ℝ f z (axis k)) x = fderiv ℝ (fun z => fderiv ℝ g z (axis k)) x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]
  rw [this]

theorem Thm21.appT_congr_eventually {L L' : Thm21.Op n} {v : E n → ℂ} {x : E n}
    (ha : ∀ i k, (fun z => L.a z i k) =ᶠ[𝓝 x] fun z => L'.a z i k)
    (hb : ∀ i, (fun z => L.b z i) =ᶠ[𝓝 x] fun z => L'.b z i) (hc : L.c x = L'.c x) :
    L.appT v x = L'.appT v x := by
  unfold Thm21.Op.appT
  rw [hc]
  congr 2
  · congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    refine Thm21.d2_congr_eventually ?_ i k
    filter_upwards [ha i k] with z hz using by rw [hz]
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine Thm21.d1_congr_eventually ?_ i
    filter_upwards [hb i] with z hz using by rw [hz]

theorem Thm21.appT_eq_zero_of_not_mem_tsupport (L : Thm21.Op n) {v : E n → ℂ} {x : E n}
    (hx : x ∉ tsupport v) : L.appT v x = 0 := by
  have hv : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have h0 : ∀ f : E n → ℂ, (∀ z, f z = 0) → ∀ i k, Thm21.d2 f i k x = 0 := by
    intro f hf i k
    have : f = fun _ => 0 := funext hf
    subst this
    simp [Thm21.d2]
  have h1 : ∀ f : E n → ℂ, (∀ z, f z = 0) → ∀ i, Thm21.d1 f i x = 0 := by
    intro f hf i
    have : f = fun _ => 0 := funext hf
    subst this
    simp [Thm21.d1]
  unfold Thm21.Op.appT
  have e1 : ∀ i k, Thm21.d2 (fun z => L.a z i k * v z) i k x = 0 := fun i k => by
    rw [Thm21.d2_congr_eventually (g := fun _ => 0) (by filter_upwards [hv] with z hz; simp [hz])]
    exact h0 _ (fun _ => rfl) i k
  have e2 : ∀ i, Thm21.d1 (fun z => L.b z i * v z) i x = 0 := fun i => by
    rw [Thm21.d1_congr_eventually (g := fun _ => 0) (by filter_upwards [hv] with z hz; simp [hz])]
    exact h1 _ (fun _ => rfl) i
  simp [e1, e2, hv.eq_of_nhds]

variable (n) [NeZero n] (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]

theorem greenKernel_congr : greenKernel_congrStmt n M := by
  intro _ _ _ _ _ _ L L' U G ha hb hc hG
  have hLU : ∀ x ∈ (U : Set (E n)), (∀ i k, (fun z => L.a z i k) =ᶠ[𝓝 x] fun z => L'.a z i k) ∧
      (∀ i, (fun z => L.b z i) =ᶠ[𝓝 x] fun z => L'.b z i) ∧ L.c x = L'.c x := by
    intro x hx
    have hn : (U : Set (E n)) ∈ 𝓝 x := U.isOpen.mem_nhds hx
    refine ⟨fun i k => ?_, fun i => ?_, hc x hx⟩
    · filter_upwards [hn] with z hz using by rw [ha z hz]
    · filter_upwards [hn] with z hz using by rw [hb z hz]
  have hT : ∀ φ : E n → ℂ, tsupport φ ⊆ U → ∀ x, L.appT φ x = L'.appT φ x := by
    intro φ hφ x
    by_cases hx : x ∈ (U : Set (E n))
    · obtain ⟨h1, h2, h3⟩ := hLU x hx
      exact Thm21.appT_congr_eventually h1 h2 h3
    · rw [Thm21.appT_eq_zero_of_not_mem_tsupport L (fun h => hx (hφ h)),
        Thm21.appT_eq_zero_of_not_mem_tsupport L' (fun h => hx (hφ h))]
  have hjet : ∀ (u : E n → ℂ) Du D2u, ∀ y ∈ (U : Set (E n)), L.jet u Du D2u y = L'.jet u Du D2u y := by
    intro u Du D2u y hy
    unfold Thm21.Op.jet
    rw [ha y hy, hb y hy, hc y hy]
  exact
    { bounded := hG.bounded
      right_inv := fun f hf hc hs φ hφ hφc hφs => by
        rw [← hG.right_inv f hf hc hs φ hφ hφc hφs]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [hT φ hφs x])
      left_inv := fun u Du D2u h hc hs => by
        have := hG.left_inv u Du D2u h hc hs
        have hk : Thm21.kernelOp (U : Set (E n)) G (L'.jet u Du D2u) =
            Thm21.kernelOp (U : Set (E n)) G (L.jet u Du D2u) := by
          funext x
          unfold Thm21.kernelOp
          refine setIntegral_congr_fun U.isOpen.measurableSet fun y hy => ?_
          simp only [hjet u Du D2u y hy]
        rw [hk]; exact this
      offDiag_l2 := hG.offDiag_l2 }

end K3

end LocalCalderon.Global
