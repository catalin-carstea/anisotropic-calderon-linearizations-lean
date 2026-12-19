module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalCapVertical
public import Proof.LocalCalderon.GlobalCapChart
import Mathlib

/-! # Cap construction, part 2: from a vertical push in a product chart to a `Cap`

Adapted from calderon-theorem-1-1 work/Proof/CalderonPatch/CapShift.lean
(`capShift_of_vertical`, earlier project), renamed into `LocalCalderon.Global.Cap`; the output is
the revised `Cap` structure of `GlobalDefs`. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.Cap
open Set Filter _root_.Metric
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n

-- Adapted from calderon-theorem-1-1 work/Proof/CalderonPatch/CapShift.lean
theorem equiv_mem_of_fixes_outside {E : Type*} {e : E ≃ E} {U : Set E}
    (h : EqOn e id Uᶜ) (x : E) : e x ∈ U ↔ x ∈ U := by
  constructor
  · intro hx
    by_contra hx'
    have he : e x = x := h hx'
    rw [he] at hx
    exact hx' hx
  · intro hx
    by_contra hx'
    have he : e (e x) = e x := h hx'
    exact hx' ((e.injective he).symm ▸ hx)


-- Adapted from calderon-theorem-1-1 work/Proof/CalderonPatch/CapSeam.lean
theorem mem_closure_pushedCap_of_pos {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {b : Z → ℝ} {z : Z} (hz : 0 < b z) :
    (z, b z) ∈ closure (pushedCap b) := by
  have hI : b z ∈ closure (Ioo 0 (b z)) := by rw [closure_Ioo hz.ne]; exact ⟨hz.le, le_rfl⟩
  have hc : Continuous (fun t : ℝ => (z, t)) := continuous_const.prodMk continuous_id
  have hsub : (fun t : ℝ => (z, t)) '' Ioo 0 (b z) ⊆ pushedCap b := by
    rintro _ ⟨t, ht, rfl⟩
    exact ht
  exact closure_mono hsub (image_closure_subset_closure_image hc (mem_image_of_mem _ hI))

-- Adapted from calderon-theorem-1-1 work/Proof/CalderonPatch/CapShift.lean (`capShift_of_vertical`)
theorem exists_cap_of_vertical_with_coordinates {Γ : Set M} (D : ProductBoundaryChart n M)
    (z₀ : Zt n) {a r : ℝ} (ha : 0 < a)
    (hFit : closedBall z₀ a ×ˢ Icc (-r) r ⊆ D.ambient)
    (hΓ : ∀ x ∈ D.coord.source, (D.coord x).2 = 0 → (D.coord x).1 ∈ closedBall z₀ a → x ∈ Γ)
    (b : Zt n → ℝ) (e : (Zt n × ℝ) ≃ (Zt n × ℝ))
    (hb : ContDiff ℝ ∞ b) (hbnd : ∀ z, 0 ≤ b z ∧ b z < r)
    (hbpos : {z | 0 < b z} = ball z₀ a)
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (heId : EqOn e id (ball z₀ a ×ˢ Ioo (-r) r)ᶜ)
    (hGraph : ∀ z, e (z, 0) = (z, b z))
    (heH : e '' (univ ×ˢ Ici (0 : ℝ)) = {p | b p.1 ≤ p.2})
    (heI : e '' (univ ×ˢ Ioi (0 : ℝ)) = {p | b p.1 < p.2}) :
    ∃ C : Cap n Γ,
      C.E = D.coord.symm '' pushedCap b ∧ closure C.E ⊆ D.coord.source ∧
      C.Γstar = D.coord.symm '' (ball z₀ a ×ˢ ({0} : Set ℝ)) ∧
      (∀ x, C.emb x ∈ D.coord.source ↔ x ∈ D.coord.source) ∧
      (∀ x ∈ D.coord.source, D.coord (C.emb x) = e (D.coord x)) ∧
      ∀ y ∈ D.coord.source, y ∈ range C.emb ↔ b (D.coord y).1 ≤ (D.coord y).2 := by
  classical
  let c := D.coord
  let W := D.ambient
  let H : Set (Zt n × ℝ) := univ ×ˢ Ici 0
  let P : Set (Zt n × ℝ) := univ ×ˢ Ioi 0
  let L := closedBall z₀ a ×ˢ Icc (-r) r
  let A := c.symm '' (L ∩ H)
  let E := pushedCap b
  let cap := c.symm '' E
  have hT : c.target = W ∩ H := D.target_eq
  have hLH : L ∩ H ⊆ c.target := hT.symm ▸ inter_subset_inter_left H hFit
  have hLc : IsCompact (L ∩ H) := ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
    (isClosed_univ.prod isClosed_Ici)
  have hA : IsClosed A := (hLc.image_of_continuousOn (D.smooth_inverse.continuousOn.mono hLH)).isClosed
  have hAs : A ⊆ c.source := by
    rintro _ ⟨p,hp,rfl⟩
    exact c.map_target (hLH hp)
  have hFix : EqOn e id Lᶜ := by
    apply heId.mono
    exact compl_subset_compl.mpr (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
  have heW (p : Zt n × ℝ) : e p ∈ W ↔ p ∈ W :=
    equiv_mem_of_fixes_outside (hFix.mono (compl_subset_compl.mpr hFit)) p
  have heiW (p : Zt n × ℝ) : e.symm p ∈ W ↔ p ∈ W := by rw [← heW (e.symm p), e.apply_symm_apply]
  have hTo : MapsTo e c.target c.target := by
    intro p hp
    have h := mem_image_of_mem e ((hT ▸ hp : p ∈ W ∩ H).2)
    change e p ∈ e '' (univ ×ˢ Ici 0) at h
    rw [heH] at h
    exact hT.symm ▸ ⟨(heW p).mpr (hT ▸ hp : p ∈ W ∩ H).1,
      mem_univ _, (hbnd (e p).1).1.trans (show b (e p).1 ≤ (e p).2 from h)⟩
  let f : M → M := c.source.piecewise (c.symm ∘ e ∘ c) id
  let g : M → M := c.source.piecewise (c.symm ∘ e.symm ∘ c) id
  have hfChart (x : M) (hx : x ∈ c.source) : f x = c.symm (e (c x)) :=
    piecewise_eq_of_mem _ _ _ hx
  have hgChart (x : M) (hx : x ∈ c.source) : g x = c.symm (e.symm (c x)) :=
    piecewise_eq_of_mem _ _ _ hx
  have hfOut (x : M) (hx : x ∉ A) : f x = x := by
    by_cases hxs : x ∈ c.source
    · have hxL : c x ∉ L := fun hp => hx ⟨c x, ⟨hp, (hT ▸ c.map_source hxs : c x ∈ W ∩ H).2⟩, c.left_inv hxs⟩
      rw [hfChart x hxs, hFix hxL, id_eq, c.left_inv hxs]
    · exact piecewise_eq_of_notMem _ _ _ hxs
  have hgOut (x : M) (hx : x ∉ A) : g x = x := by
    by_cases hxs : x ∈ c.source
    · have hxL : c x ∉ L := fun hp => hx ⟨c x, ⟨hp, (hT ▸ c.map_source hxs : c x ∈ W ∩ H).2⟩, c.left_inv hxs⟩
      have hInv : e.symm (c x) = c x := by
        apply e.injective
        rw [e.apply_symm_apply, hFix hxL, id_eq]
      rw [hgChart x hxs, hInv, c.left_inv hxs]
    · exact piecewise_eq_of_notMem _ _ _ hxs
  have hfMem (x : M) : f x ∈ c.source ↔ x ∈ c.source := by
    by_cases hx : x ∈ c.source
    · simp only [hx, iff_true, hfChart x hx]
      exact c.map_target (hTo (c.map_source hx))
    · rw [hfOut x (fun h => hx (hAs h))]
  have hfCoord (x : M) (hx : x ∈ c.source) : c (f x) = e (c x) := by
    rw [hfChart x hx, c.right_inv (hTo (c.map_source hx))]
  have hgLeft : Function.LeftInverse g f := by
    intro x
    by_cases hx : x ∈ c.source
    · rw [hgChart _ ((hfMem x).mpr hx), hfCoord x hx, e.symm_apply_apply, c.left_inv hx]
    · have h := fun h => hx (hAs h)
      rw [hfOut x h, hgOut x h]
  have hGmap : MapsTo (e.symm ∘ c) (range f ∩ c.source) c.target := by
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    have hxs := (hfMem x).mp hx
    rw [Function.comp_apply, hfCoord x hxs, e.symm_apply_apply]
    exact c.map_source hxs
  have hF : ContMDiff J J ∞ f := by
    intro x
    by_cases hx : x ∈ c.source
    · apply ContMDiffAt.congr_of_eventuallyEq
        (((D.smooth_inverse.comp (he.contMDiff.comp_contMDiffOn D.smooth)
          (fun _ hx => hTo (c.map_source hx))).contMDiffAt (D.open_source.mem_nhds hx)))
      exact Filter.mem_of_superset (D.open_source.mem_nhds hx) (fun y hy => hfChart y hy)
    · have hn : x ∈ Aᶜ := fun h => hx (hAs h)
      apply ContMDiffAt.congr_of_eventuallyEq contMDiffAt_id
      exact Filter.mem_of_superset (hA.isOpen_compl.mem_nhds hn) (fun y hy => hfOut y hy)
  have hG : ContMDiffOn J J ∞ g (range f) := by
    intro x hx
    by_cases hxs : x ∈ c.source
    · have hlocal : ContMDiffOn J J ∞ (c.symm ∘ e.symm ∘ c) (range f ∩ c.source) :=
        D.smooth_inverse.comp ((hei.contMDiff.comp_contMDiffOn D.smooth).mono inter_subset_right) hGmap
      apply (contMDiffWithinAt_inter (D.open_source.mem_nhds hxs)).mp
      apply (hlocal x ⟨hx,hxs⟩).congr_of_eventuallyEq
      · exact Filter.mem_of_superset self_mem_nhdsWithin (fun y hy => hgChart y hy.2)
      · exact hgChart x hxs
    · have hn : x ∈ Aᶜ := fun h => hxs (hAs h)
      exact contMDiffAt_id.contMDiffWithinAt.congr_of_eventuallyEq
        (Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (hA.isOpen_compl.mem_nhds hn))
          (fun y hy => hgOut y hy)) (hgOut x hn)
  have hEL : E ⊆ L ∩ H := by
    intro p hp
    have hp' : 0 < p.2 ∧ p.2 < b p.1 := by simpa only [E, pushedCap, mem_ofPred_eq] using hp
    have hz : p.1 ∈ ball z₀ a := hbpos ▸ (hp'.1.trans hp'.2)
    have hrp : p.2 < r := hp'.2.trans (hbnd _).2
    exact ⟨⟨ball_subset_closedBall hz, ⟨by linarith [hp'.1], hrp.le⟩⟩, mem_univ _, hp'.1.le⟩
  have hET : E ⊆ c.target := hEL.trans hLH
  have hCap : cap = c.source ∩ c ⁻¹' E := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨c.map_target (hET hp), by change c (c.symm p) ∈ E; rwa [c.right_inv (hET hp)]⟩
    · rintro ⟨hx,hE⟩
      exact ⟨c x,hE,c.left_inv hx⟩
  have hCapo : IsOpen cap := hCap.symm ▸ D.smooth.continuousOn.isOpen_inter_preimage
    D.open_source (isOpen_pushedCap hb.continuous)
  have hEConn : IsConnected E := isConnected_pushedCap hb.continuous
    (hbpos.symm ▸ (convex_ball _ _).isConnected ⟨z₀, mem_ball_self ha⟩)
  have hCapI : cap ⊆ (J).interior M := by
    intro x hx
    rw [hCap] at hx
    have h : 0 < (c x).2 ∧ (c x).2 < b (c x).1 := by
      simpa only [E, pushedCap, mem_ofPred_eq] using (show c x ∈ E from hx.2)
    exact (D.interior_iff x hx.1).mpr h.1
  have hClo : closure cap ⊆ A := closure_minimal (image_mono hEL) hA
  have hCloCoord (x : M) (hx : x ∈ c.source) : x ∈ closure cap ↔ c x ∈ closure E := by
    constructor
    · intro h
      have hc : ContinuousAt c x := D.smooth.continuousOn.continuousAt (D.open_source.mem_nhds hx)
      have hSub : c '' cap ⊆ E := by
        rintro _ ⟨y, hy, rfl⟩
        exact (hCap ▸ hy : y ∈ c.source ∩ c ⁻¹' E).2
      exact closure_mono hSub (hc.continuousWithinAt.mem_closure_image h)
    · intro h
      have hc := (D.smooth_inverse.continuousOn (c x) (c.map_source hx)).mono hET
      have hh := hc.mem_closure_image h
      rwa [c.left_inv hx] at hh
  have hComp (x : M) (hx : x ∈ c.source) :
      x ∈ (J).interior M \ closure cap ↔ b (c x).1 < (c x).2 := by
    change (x ∈ (J).interior M ∧ x ∉ closure cap) ↔ _
    rw [D.interior_iff x hx, hCloCoord x hx]
    have hh := positiveHalfSpace_sdiff_closure_pushedCap hb.continuous (fun z => (hbnd z).1)
    simpa only [E, c, Set.mem_sdiff, mem_prod, mem_univ, true_and, mem_Ioi, mem_ofPred_eq] using
      (Set.ext_iff.mp hh (c x))
  have hImage : f '' (J).interior M = (J).interior M \ closure cap := by
    ext x
    by_cases hx : x ∈ c.source
    · rw [hComp x hx]
      constructor
      · rintro ⟨y,hy,rfl⟩
        have hys := (hfMem y).mp hx
        rw [hfCoord y hys]
        have hh := mem_image_of_mem e (show c y ∈ P from ⟨mem_univ _, (D.interior_iff y hys).mp hy⟩)
        rwa [heI] at hh
      · intro hx'
        have hh : c x ∈ e '' P := heI.symm ▸ hx'
        obtain ⟨p,hp,hpx⟩ := hh
        have hpW : p ∈ W := (heW p).mp (hpx.symm ▸ (hT ▸ c.map_source hx : c x ∈ W ∩ H).1)
        have hpT : p ∈ c.target := hT.symm ▸ ⟨hpW,mem_univ _,hp.2.le⟩
        refine ⟨c.symm p, (D.interior_iff _ (c.map_target hpT)).mpr ?_, ?_⟩
        · rw [c.right_inv hpT]
          exact hp.2
        · rw [hfChart _ (c.map_target hpT), c.right_inv hpT, hpx, c.left_inv hx]
    · have hNot : x ∉ closure cap := fun h => hx (hAs (hClo h))
      constructor
      · rintro ⟨y,hy,rfl⟩
        have hny : y ∉ c.source := fun h => hx ((hfMem y).mpr h)
        have heq := hfOut y (fun h => hny (hAs h))
        exact ⟨heq.symm ▸ hy,hNot⟩
      · intro hi
        exact ⟨x,hi.1,hfOut x (fun h => hx (hAs h))⟩
  -- the revised `Cap` fields
  have hbd : ∀ x : M, x ∈ (J).boundary M ↔ x ∉ (J).interior M :=
    fun x => (J).isBoundaryPoint_iff_not_isInteriorPoint x
  have hHeight : ∀ x ∈ c.source, 0 ≤ (c x).2 := fun x hx =>
    ((hT ▸ c.map_source hx : c x ∈ W ∩ H).2 : c x ∈ univ ×ˢ Ici (0 : ℝ)).2
  have hr : 0 < r := (hbnd z₀).1.trans_lt (hbnd z₀).2
  have hzT : ∀ z, 0 < b z → (z, (0 : ℝ)) ∈ c.target := by
    intro z hz
    have hzb : z ∈ ball z₀ a := hbpos ▸ hz
    rw [hT]
    exact ⟨hFit ⟨ball_subset_closedBall hzb, ⟨by linarith, hr.le⟩⟩, mem_univ _, le_rfl⟩
  have hGraphMem : ∀ z, 0 < b z → c.symm (z, b z) ∈ c.source ∧ c (c.symm (z, b z)) = (z, b z) := by
    intro z hz
    have h := hTo (hzT z hz)
    rw [hGraph z] at h
    exact ⟨c.map_target h, c.right_inv h⟩
  have hSeamFront : ∀ z, 0 < b z → c.symm (z, b z) ∈ frontier cap := by
    intro z hz
    obtain ⟨hs, hc⟩ := hGraphMem z hz
    rw [frontier, hCapo.interior_eq]
    refine ⟨(hCloCoord _ hs).mpr (by rw [hc]; exact mem_closure_pushedCap_of_pos hz), ?_⟩
    intro hx
    have hx' : c.symm (z, b z) ∈ c.source ∩ c ⁻¹' E := hCap ▸ hx
    have h2 : c (c.symm (z, b z)) ∈ E := hx'.2
    rw [hc] at h2
    exact lt_irrefl _ h2.2
  have hbz_of_height : ∀ x ∈ c.source, x ∈ (J).boundary M → c x = ((c x).1, 0) := by
    intro x hx hxb
    have h1 : ¬ 0 < (c x).2 := fun h => (hbd x).mp hxb ((D.interior_iff x hx).mpr h)
    exact Prod.ext rfl (le_antisymm (not_lt.mp h1) (hHeight x hx))
  let Γs : Set M := c.symm '' (ball z₀ a ×ˢ ({0} : Set ℝ))
  let Γ0 : Set M := c.symm '' (closedBall z₀ a ×ˢ ({0} : Set ℝ))
  have hΓsT : ball z₀ a ×ˢ ({0} : Set ℝ) ⊆ c.target := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    have ht0 : t = 0 := ht
    subst ht0
    rw [hT]
    exact ⟨hFit ⟨ball_subset_closedBall hz, ⟨by linarith, hr.le⟩⟩, mem_univ _, le_rfl⟩
  have hΓ0T : closedBall z₀ a ×ˢ ({0} : Set ℝ) ⊆ c.target := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    have ht0 : t = 0 := ht
    subst ht0
    rw [hT]
    exact ⟨hFit ⟨hz, ⟨by linarith, hr.le⟩⟩, mem_univ _, le_rfl⟩
  have hΓsBd : ∀ y ∈ Γs, y ∈ c.source ∧ (c y).2 = 0 ∧ (c y).1 ∈ ball z₀ a := by
    rintro _ ⟨q, hq, rfl⟩
    have hqT := hΓsT hq
    refine ⟨c.map_target hqT, ?_, ?_⟩ <;> rw [c.right_inv hqT]
    · exact hq.2
    · exact hq.1
  have hΓsMem : ∀ x ∈ (J).boundary M, x ∈ Γs ↔ x ∈ c.source ∧ (c x).1 ∈ ball z₀ a := by
    intro x hxb
    constructor
    · intro h
      exact ⟨(hΓsBd x h).1, (hΓsBd x h).2.2⟩
    · rintro ⟨hs, hz⟩
      have h0 := hbz_of_height x hs hxb
      refine ⟨c x, ⟨hz, ?_⟩, c.left_inv hs⟩
      show (c x).2 = 0
      exact congrArg Prod.snd h0
  have hΓsBoundary : Γs ⊆ (J).boundary M := by
    intro y hy
    obtain ⟨hs, h0, _⟩ := hΓsBd y hy
    rw [hbd]
    intro hi
    have := (D.interior_iff y hs).mp hi
    rw [h0] at this
    exact lt_irrefl _ this
  have hΓsNe : Γs.Nonempty :=
    ⟨c.symm (z₀, 0), ⟨(z₀, 0), ⟨mem_ball_self ha, rfl⟩, rfl⟩⟩
  have hΓsOpen : IsOpen ((↑) ⁻¹' Γs : Set ((J).boundary M)) := by
    have hO : IsOpen (c.source ∩ c ⁻¹' (ball z₀ a ×ˢ (univ : Set ℝ))) :=
      D.smooth.continuousOn.isOpen_inter_preimage D.open_source (isOpen_ball.prod isOpen_univ)
    have : ((↑) ⁻¹' Γs : Set ((J).boundary M)) =
        (↑) ⁻¹' (c.source ∩ c ⁻¹' (ball z₀ a ×ˢ (univ : Set ℝ))) := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true]
      exact hΓsMem x hx
    rw [this]
    exact hO.preimage continuous_subtype_val
  have hΓ0C : IsCompact Γ0 := by
    have hc : IsCompact (closedBall z₀ a ×ˢ ({0} : Set ℝ)) :=
      (isCompact_closedBall _ _).prod isCompact_singleton
    exact hc.image_of_continuousOn (D.smooth_inverse.continuousOn.mono hΓ0T)
  have hΓ0sub : Γ0 ⊆ Γ := by
    rintro _ ⟨q, hq, rfl⟩
    have hqT := hΓ0T hq
    refine hΓ _ (c.map_target hqT) ?_ ?_ <;> rw [c.right_inv hqT]
    · exact hq.2
    · exact hq.1
  have hfFix : ∀ x ∈ (J).boundary M, x ∉ Γs → f x = x := by
    intro x hxb hxΓ
    by_cases hxs : x ∈ c.source
    · have h0 := hbz_of_height x hxs hxb
      have hz : (c x).1 ∉ ball z₀ a := fun hz => hxΓ ((hΓsMem x hxb).mpr ⟨hxs, hz⟩)
      have hb0 : b (c x).1 = 0 := by
        by_contra hne
        exact hz (hbpos ▸ lt_of_le_of_ne (hbnd _).1 (Ne.symm hne))
      rw [hfChart x hxs, h0, hGraph, hb0, ← h0, c.left_inv hxs]
    · exact hfOut x (fun h => hxs (hAs h))
  have hfRange (y : M) (hy : y ∈ c.source) :
      y ∈ range f ↔ b (c y).1 ≤ (c y).2 := by
    constructor
    · rintro ⟨x, rfl⟩
      have hx := (hfMem x).mp hy
      have hh := mem_image_of_mem e ((hT ▸ c.map_source hx : c x ∈ W ∩ H).2)
      rwa [heH, ← hfCoord x hx] at hh
    · intro hyb
      have hh : c y ∈ e '' H := heH.symm ▸ hyb
      obtain ⟨p, hp, hpy⟩ := hh
      have hpW : p ∈ W := (heW p).mp (hpy.symm ▸ (hT ▸ c.map_source hy : c y ∈ W ∩ H).1)
      have hpT : p ∈ c.target := hT.symm ▸ ⟨hpW, hp⟩
      refine ⟨c.symm p, ?_⟩
      rw [hfChart _ (c.map_target hpT), c.right_inv hpT, hpy, c.left_inv hy]
  refine ⟨⟨f, g, hF, hgLeft, hG, cap, hCapo, hEConn.image c.symm
    (D.smooth_inverse.continuousOn.mono hET), hCapI, hImage, ?_, Γ0, hΓ0C, hΓ0sub, Γs,
    ⟨hΓsNe, hΓsBoundary, hΓsOpen⟩, ?_, hfFix, ?_⟩, rfl, hClo.trans hAs, rfl, hfMem,
    hfCoord, hfRange⟩
  · -- boundary_image
    rintro _ ⟨x, hxb, rfl⟩
    by_cases hxs : x ∈ c.source
    · have h0 := hbz_of_height x hxs hxb
      have hcf : c (f x) = ((c x).1, b (c x).1) := by
        rw [hfCoord x hxs, h0, hGraph]
      have hfs := (hfMem x).mpr hxs
      by_cases hz : 0 < b (c x).1
      · right
        have := hSeamFront _ hz
        have hfe : f x = c.symm ((c x).1, b (c x).1) := by
          rw [← hcf, c.left_inv hfs]
        rw [hfe]
        exact this
      · left
        have hb0 : b (c x).1 = 0 := le_antisymm (not_lt.mp hz) (hbnd _).1
        rw [hbd]
        intro hi
        have := (D.interior_iff _ hfs).mp hi
        rw [hcf, hb0] at this
        exact lt_irrefl _ this
    · left
      rw [hfOut x (fun h => hxs (hAs h))]
      exact hxb
  · -- Γstar ⊆ Γ₀
    exact image_mono (prod_mono ball_subset_closedBall subset_rfl)
  · -- seam
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hs, h0, hz⟩ := hΓsBd y hy
    have hyb : y ∈ (J).boundary M := hΓsBoundary hy
    have hcy : c y = ((c y).1, 0) := hbz_of_height y hs hyb
    have hbz : 0 < b (c y).1 := (Set.ext_iff.mp hbpos _).mpr hz
    have hcf : c (f y) = ((c y).1, b (c y).1) := by rw [hfCoord y hs, hcy, hGraph]
    have hfs := (hfMem y).mpr hs
    refine ⟨(D.interior_iff _ hfs).mpr (by rw [hcf]; exact hbz), ?_⟩
    have hfe : f y = c.symm ((c y).1, b (c y).1) := by rw [← hcf, c.left_inv hfs]
    rw [hfe]
    exact hSeamFront _ hbz

/-- The existence form used by the single-cap constructions. -/
theorem exists_cap_of_vertical {Γ : Set M} (D : ProductBoundaryChart n M)
    (z₀ : Zt n) {a r : ℝ} (ha : 0 < a)
    (hFit : closedBall z₀ a ×ˢ Icc (-r) r ⊆ D.ambient)
    (hΓ : ∀ x ∈ D.coord.source, (D.coord x).2 = 0 → (D.coord x).1 ∈ closedBall z₀ a → x ∈ Γ)
    (b : Zt n → ℝ) (e : (Zt n × ℝ) ≃ (Zt n × ℝ))
    (hb : ContDiff ℝ ∞ b) (hbnd : ∀ z, 0 ≤ b z ∧ b z < r)
    (hbpos : {z | 0 < b z} = ball z₀ a)
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (heId : EqOn e id (ball z₀ a ×ˢ Ioo (-r) r)ᶜ)
    (hGraph : ∀ z, e (z, 0) = (z, b z))
    (heH : e '' (univ ×ˢ Ici (0 : ℝ)) = {p | b p.1 ≤ p.2})
    (heI : e '' (univ ×ˢ Ioi (0 : ℝ)) = {p | b p.1 < p.2}) :
    ∃ c : Cap n Γ, True := by
  obtain ⟨c, _⟩ :=
    exists_cap_of_vertical_with_coordinates D z₀ ha hFit hΓ b e hb hbnd hbpos he hei heId hGraph heH heI
  exact ⟨c, trivial⟩

end LocalCalderon.Global.Cap
