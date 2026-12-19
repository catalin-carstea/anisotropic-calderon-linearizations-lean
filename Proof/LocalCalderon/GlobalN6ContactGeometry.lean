module

public import Proof.LocalCalderon.GlobalElectricContactBall
import Proof.LocalCalderon.GlobalPatchTopology
import Proof.LocalCalderon.GlobalN4Response
import Proof.LocalCalderon.GlobalL1PointOrder
public import Proof.LocalCalderon.GlobalN7ClosedGraph

public section

namespace LocalCalderon.Global
open Set Filter _root_.Metric TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- A proper nonempty open subset of the manifold interior has an interior frontier. -/
theorem n6_exists_interior_frontier {W : Set M} (hW : IsOpen W) (hne : W.Nonempty)
    (hsub : W ⊆ (𝓡∂ n).interior M) [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (hproper : W ≠ (𝓡∂ n).interior M) :
    ∃ p : M, p ∈ closure W ∧ p ∈ (𝓡∂ n).interior M ∧ p ∉ W := by
  by_contra! h
  exact hproper (Subset.antisymm hsub
    ((isConnected_interior n M).isPreconnected.subset_of_closure_inter_subset hW
      ⟨hne.some, hsub hne.some_mem, hne.some_mem⟩
      (fun _ hx => h _ hx.1 hx.2)))

omit [T2Space M] [ConnectedSpace M] [IsManifold (𝓡∂ n) ∞ M] in
/-- A coordinate neighborhood of an interior frontier contains a touching chart ball. -/
theorem n6_touching_in_patch (c : CoordPatch n M) {W : Set M} (hW : IsOpen W)
    (hcl : c.φ 0 ∈ closure W) (hout : c.φ 0 ∉ W) :
    ∃ (b : E n) (r : ℝ) (z : E n), 0 < r ∧ z ∈ c.U ∧ c.φ z ∉ W ∧
      c.φ z ∈ closure W ∧ dist z b = r ∧ closedBall b r ⊆ c.U ∧ c.φ '' ball b r ⊆ W := by
  let A := (c.U : Set (E n)) ∩ c.φ ⁻¹' W
  have hA : IsOpen A := c.smooth.continuousOn.isOpen_inter_preimage c.U.isOpen hW
  have hc : (0 : E n) ∈ closure A := by
    rw [_root_.mem_closure_iff]
    intro t ht hzt
    have eq : c.φ '' ((c.U : Set (E n)) ∩ t) =
        c.φ '' (c.U : Set (E n)) ∩ c.ψ ⁻¹' t := by
      ext x
      constructor
      · rintro ⟨y, ⟨hy, hyt⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, by rwa [mem_preimage, c.left_inv y hy]⟩
      · rintro ⟨⟨y, hy, rfl⟩, hyt⟩
        exact ⟨y, ⟨hy, by simpa only [mem_preimage, c.left_inv y hy] using hyt⟩, rfl⟩
    have hopen : IsOpen (c.φ '' ((c.U : Set (E n)) ∩ t)) := by
      rw [eq]
      exact c.inv_smooth.continuousOn.isOpen_inter_preimage c.isOpen_image ht
    obtain ⟨_, ⟨y, ⟨hy, hyt⟩, rfl⟩, hyW⟩ :=
      _root_.mem_closure_iff.mp hcl _ hopen ⟨0, ⟨c.zero_mem, hzt⟩, rfl⟩
    exact ⟨y, hyt, hy, hyW⟩
  obtain ⟨b, r, z, _, hr, hz, hzA, hdist, hclosed, hball⟩ :=
    ElectricContact.exists_touchingBall c.U.isOpen hA c.zero_mem hc (fun h => hout h.2)
  refine ⟨b, r, z, hr, hz, fun h => hzA ⟨hz, h⟩, ?_, hdist, hclosed, ?_⟩
  · have hzB : z ∈ closure (ball b r) := by
      rw [closure_ball _ hr.ne']
      exact hdist.le
    rw [_root_.mem_closure_iff]
    intro t ht hzt
    have hopen := c.smooth.continuousOn.isOpen_inter_preimage c.U.isOpen ht
    obtain ⟨y, hy, hyB⟩ := _root_.mem_closure_iff.mp hzB _ hopen ⟨hz, hzt⟩
    exact ⟨c.φ y, hy.2, (hball hyB).2⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hball hy).2


section Graph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [CompactSpace X] [CompactSpace Y]
  {W : Set X} {Φ : X → Y}

theorem n6_graph_fst_image :
    Prod.fst '' closure (n7Graph W Φ) = closure W := by
  have hGraph : Prod.fst '' n7Graph W Φ = W := by
    rw [n7Graph, image_image]
    exact image_id W
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    have himg := map_mem_closure continuous_fst hz (fun p hp => mem_image_of_mem Prod.fst hp)
    simpa only [hGraph] using himg
  · exact ((isClosed_closure.isCompact.image continuous_fst).isClosed.closure_subset_iff).mpr
      (by nth_rw 1 [← hGraph]; exact image_mono subset_closure)

/-- An injective first projection makes every graph limit a limit of the matching
map within its domain. -/
theorem n6_tendsto_of_graph {p : X} {q : Y}
    (h : (p, q) ∈ closure (n7Graph W Φ))
    (hinj : InjOn Prod.fst (closure (n7Graph W Φ))) :
    Tendsto Φ (𝓝[W] p) (𝓝 q) := by
  rw [tendsto_def]
  intro V hV
  obtain ⟨U, hUV, hU, hqU⟩ := mem_nhds_iff.mp hV
  let K := closure (n7Graph W Φ) ∩ Prod.snd ⁻¹' Uᶜ
  have hK : IsClosed K := isClosed_closure.inter (hU.isClosed_compl.preimage continuous_snd)
  have hp : p ∉ Prod.fst '' K := by
    rintro ⟨z, hz, hzp⟩
    have he := hinj hz.1 h hzp
    exact hz.2 (by simpa only [he] using hqU)
  filter_upwards [nhdsWithin_le_nhds (((hK.isCompact.image continuous_fst).isClosed.isOpen_compl.mem_nhds hp)),
    self_mem_nhdsWithin] with x hx hxW
  apply hUV
  by_contra hnot
  exact hx ⟨(x, Φ x), ⟨subset_closure (mem_image_of_mem _ hxW), hnot⟩, rfl⟩

end Graph

omit [NeZero n] in
/-- Transport a defining function through a smooth local change of coordinates.
The global smooth representative is taken only after restricting to its germ. -/
theorem n6_pullback_interface {U : Opens (E n)} (hU : (0 : E n) ∈ U)
    {t s : E n → E n} (ht : ContDiffOn ℝ ∞ t U) (ht0 : t 0 = 0)
    (hs : DifferentiableAt ℝ s 0) (hs0 : s 0 = 0) (hInv : t ∘ s =ᶠ[𝓝 (0 : E n)] id)
    (J : Thm21.Interface n) (hT : MapsTo t U J.U) :
    ∃ I : Thm21.Interface n, I.U ≤ U ∧ MapsTo t I.W J.W := by
  let r := J.ρ ∘ t
  have hsm : ContDiffOn ℝ ∞ r U := J.smooth.contDiffOn.comp ht hT
  have htsm := ht.contDiffAt (U.isOpen.mem_nhds hU)
  have hsurj : Function.Surjective (fderiv ℝ t 0) := by
    intro y
    refine ⟨fderiv ℝ s 0 y, ?_⟩
    have hd := hInv.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hs0.symm ▸ htsm.differentiableAt (by simp)) hs,
      fderiv_id, hs0] at hd
    exact DFunLike.congr_fun hd y
  have hdr : fderiv ℝ r 0 ≠ 0 := by
    rw [show r = J.ρ ∘ t from rfl,
      fderiv_comp _ (J.smooth.differentiable (by simp) _) (htsm.differentiableAt (by simp)),
      ht0]
    intro hzero
    apply J.regular
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    exact DFunLike.congr_fun hzero x
  have hsmC : ContDiffOn ℝ ∞ (fun x => (r x : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hsm
  obtain ⟨v, hv, he⟩ := n4_exists_smooth_germ hsmC hU
  let R := fun x => (v x).re
  have hR : ContDiff ℝ ∞ R := Complex.reCLM.contDiff.comp hv
  have hRe : R =ᶠ[𝓝 0] r := by
    filter_upwards [he] with x hx
    change (v x).re = r x
    rw [hx, Complex.ofReal_re]
  obtain ⟨O, hO, hOo, h0O⟩ := _root_.mem_nhds_iff.mp hRe
  let Us : Opens (E n) := ⟨(U : Set (E n)) ∩ O, U.isOpen.inter hOo⟩
  refine ⟨⟨Us, R, ⟨hU, h0O⟩, hR, ?_, ?_⟩, inter_subset_left, ?_⟩
  · rw [hRe.eq_of_nhds]
    exact (congrArg J.ρ ht0).trans J.at_zero
  · rwa [hRe.fderiv_eq]
  · rintro x ⟨hx, hxneg⟩
    have hρ : R x = J.ρ (t x) := hO hx.2
    exact ⟨hT hx.1, hρ ▸ hxneg⟩

omit [T2Space M] [ConnectedSpace M] [IsManifold (𝓡∂ n) ∞ M] in
/-- The known side of the touching ball remains a smooth side in the final
ratio chart, after restricting to the common coordinate neighborhood. -/
theorem n6_interface_in_new_chart (c d : CoordPatch n M) (he : c.φ 0 = d.φ 0)
    (J : Thm21.Interface n) (hJ : J.U = d.U) :
    ∃ I : Thm21.Interface n, I.U ≤ c.U ∧ MapsTo (d.ψ ∘ c.φ) I.W J.W ∧
      EqOn (d.φ ∘ d.ψ ∘ c.φ) c.φ I.U := by
  let U : Opens (E n) :=
    ⟨(c.U : Set (E n)) ∩ c.φ ⁻¹' (d.φ '' (d.U : Set (E n))),
      c.smooth.continuousOn.isOpen_inter_preimage c.U.isOpen d.isOpen_image⟩
  let V : Opens (E n) :=
    ⟨(d.U : Set (E n)) ∩ d.φ ⁻¹' (c.φ '' (c.U : Set (E n))),
      d.smooth.continuousOn.isOpen_inter_preimage d.U.isOpen c.isOpen_image⟩
  have hU : (0 : E n) ∈ U := by
    refine ⟨c.zero_mem, ?_⟩
    change c.φ 0 ∈ d.φ '' (d.U : Set (E n))
    rw [he]
    exact mem_image_of_mem d.φ d.zero_mem
  have hV : (0 : E n) ∈ V := by
    refine ⟨d.zero_mem, ?_⟩
    change d.φ 0 ∈ c.φ '' (c.U : Set (E n))
    rw [← he]
    exact mem_image_of_mem c.φ c.zero_mem
  let t := d.ψ ∘ c.φ
  let s := c.ψ ∘ d.φ
  have ht : ContDiffOn ℝ ∞ t U :=
    (contMDiffOn_iff_contDiffOn.mp (d.inv_smooth.comp (c.smooth.mono inter_subset_left)
      (fun _ hx => hx.2)))
  have hs : ContDiffOn ℝ ∞ s V :=
    (contMDiffOn_iff_contDiffOn.mp (c.inv_smooth.comp (d.smooth.mono inter_subset_left)
      (fun _ hx => hx.2)))
  have ht0 : t 0 = 0 := by
    change d.ψ (c.φ 0) = 0
    rw [he, d.left_inv _ d.zero_mem]
  have hs0 : s 0 = 0 := by
    change c.ψ (d.φ 0) = 0
    rw [← he, c.left_inv _ c.zero_mem]
  have hInv : t ∘ s =ᶠ[𝓝 (0 : E n)] id := by
    filter_upwards [V.isOpen.mem_nhds hV] with x hx
    obtain ⟨y, hy, heq⟩ := hx.2
    change d.ψ (c.φ (c.ψ (d.φ x))) = x
    rw [← heq, c.left_inv _ hy, heq, d.left_inv _ hx.1]
  have hT : MapsTo t U J.U := by
    intro x hx
    rw [hJ]
    obtain ⟨y, hy, heq⟩ := hx.2
    change d.ψ (c.φ x) ∈ d.U
    rwa [← heq, d.left_inv _ hy]
  obtain ⟨I, hI, hIt⟩ := n6_pullback_interface hU ht ht0
    ((hs.contDiffAt (V.isOpen.mem_nhds hV)).differentiableAt (by simp)) hs0 hInv J hT
  refine ⟨I, hI.trans inter_subset_left, hIt, ?_⟩
  intro x hx
  obtain ⟨y, hy, heq⟩ := (hI hx).2
  change d.φ (d.ψ (c.φ x)) = c.φ x
  rw [← heq, d.left_inv _ hy]

omit [T2Space M] [ConnectedSpace M] [IsManifold (𝓡∂ n) ∞ M] in
/-- The original touching ball produces the known smooth side of the ratio chart. -/
theorem n6_touching_interface (d : CoordPatch n M) {center z : E n} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ d.U) (hdist : dist z center = r)
    {W : Set M} (hball : d.φ '' ball center r ⊆ W)
    (c : CoordPatch n M) (hc : c.φ 0 = d.φ z) :
    ∃ I : Thm21.Interface n, I.U ≤ c.U ∧ I.W ⊆ c.φ ⁻¹' W := by
  let d' := n4_restrictPatch d isOpen_univ hz (mem_univ (d.φ z))
  have hc' : c.φ 0 = d'.φ 0 := by
    change c.φ 0 = d.φ (0 + z)
    simpa using hc
  have hnorm : ‖center - z‖ = r := by rw [← dist_eq_norm, dist_comm, hdist]
  obtain ⟨J, hJ, hJW⟩ := ElectricContact.ballInterface d'.U d'.zero_mem hr hnorm
  obtain ⟨I, hI, hm, hEq⟩ := n6_interface_in_new_chart c d' hc' J hJ
  refine ⟨I, hI, ?_⟩
  intro x hx
  have hxI : x ∈ I.U := hx.1
  have hxb := hJW (hm hx)
  rw [mem_ball, dist_eq_norm] at hxb
  have he := hEq hxI
  let y := d'.ψ (c.φ x)
  change ‖y - (center - z)‖ < r at hxb
  change d.φ (y + z) = c.φ x at he
  have hy : y + z ∈ ball center r := by
    rw [mem_ball, dist_eq_norm]
    rwa [show y + z - center = y - (center - z) by abel]
  change c.φ x ∈ W
  exact he ▸ hball (mem_image_of_mem d.φ hy)


omit [ConnectedSpace M] in
/-- A Green pole does not disconnect an open connected interior matching domain. -/
theorem n6_isConnected_punctured (hn : 2 ≤ n) {W : Set M} (ho : IsOpen W)
    (hc : IsConnected W) (hi : W ⊆ (𝓡∂ n).interior M) (p : M) :
    IsConnected (W \ {p}) := by
  classical
  have hLocal : ∀ x ∈ W ∩ ({p} : Set M), ∀ V, IsOpen V → x ∈ V →
      ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ W ∩ V ∧ IsConnected (B \ {p}) := by
    intro x hx V hV hxV
    have he : x = p := mem_singleton_iff.mp hx.2
    subst x
    obtain ⟨B, hB, hpB, hBV, hBc⟩ := exists_punctured_chart_nhds hn {p} p
      ⟨hi hx.1, Finset.mem_singleton_self p⟩ (W ∩ V) (ho.inter hV) ⟨hx.1, hxV⟩
    exact ⟨B, hB, hpB, hBV.trans inter_subset_right, by simpa using hBc⟩
  refine ⟨?_, isPreconnected_sdiff_of_punctured_nhds ho isClosed_singleton hc.2 hLocal⟩
  by_cases hp : p ∈ W
  · obtain ⟨B, _, _, hBV, hBc⟩ := hLocal p ⟨hp, rfl⟩ univ isOpen_univ (mem_univ p)
    exact hBc.nonempty.mono (sdiff_subset_sdiff (hBV.trans inter_subset_left) Subset.rfl)
  · exact hc.nonempty.mono (fun x hx => ⟨hx, fun he => hp (mem_singleton_iff.mp he ▸ hx)⟩)


omit [ConnectedSpace M] in
/-- The off-diagonal product of an open connected interior domain is connected.
The connected coordinate fibres link any pair to a fixed base pair. -/
theorem n6_isConnected_offDiag_prod (hn : 2 ≤ n) {W : Set M} (hW : IsOpen W)
    (hc : IsConnected W) (hi : W ⊆ (𝓡∂ n).interior M) :
    IsConnected ((W ×ˢ W) \ diagonal M) := by
  classical
  let Ω := (W ×ˢ W) \ diagonal M
  obtain ⟨p, hp⟩ := hc.nonempty
  obtain ⟨q, hq, hqp⟩ := (n6_isConnected_punctured hn hW hc hi p).nonempty
  have hpq : (p, q) ∈ Ω := ⟨⟨hp, hq⟩, fun he => hqp (mem_singleton_iff.mpr he.symm)⟩
  have hex (w : Ω) : ∃ S : Set (M × M), S ⊆ Ω ∧ IsConnected S ∧ w.1 ∈ S ∧ (p, q) ∈ S := by
    obtain ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩⟩ := w
    obtain ⟨z, hz₁, hzp⟩ := (n6_isConnected_punctured hn (hW.sdiff isClosed_singleton)
      (n6_isConnected_punctured hn hW hc hi x) (sdiff_subset.trans hi) p).nonempty
    obtain ⟨hz, hzx⟩ := hz₁
    let R := ({x} : Set M) ×ˢ (W \ {x})
    let C := (W \ {z}) ×ˢ ({z} : Set M)
    let V := ({p} : Set M) ×ˢ (W \ {p})
    have hxz : x ∉ ({z} : Set M) := fun h => hzx (mem_singleton_iff.mpr (mem_singleton_iff.mp h).symm)
    have hpz : p ∉ ({z} : Set M) := fun h => hzp (mem_singleton_iff.mpr (mem_singleton_iff.mp h).symm)
    have hR : R ⊆ Ω := by
      rintro ⟨a, b⟩ ⟨ha, hb, hba⟩
      have he : a = _ := mem_singleton_iff.mp ha
      subst a
      exact ⟨⟨hx, hb⟩, fun h => hba (mem_singleton_iff.mpr h.symm)⟩
    have hC : C ⊆ Ω := by
      rintro ⟨a, b⟩ ⟨⟨ha, hza⟩, hb⟩
      have he : b = z := mem_singleton_iff.mp hb
      subst b
      exact ⟨⟨ha, hz⟩, fun h => hza (mem_singleton_iff.mpr h)⟩
    have hV : V ⊆ Ω := by
      rintro ⟨a, b⟩ ⟨ha, hb, hba⟩
      have he : a = _ := mem_singleton_iff.mp ha
      subst a
      exact ⟨⟨hp, hb⟩, fun h => hba (mem_singleton_iff.mpr h.symm)⟩
    have hRc : IsConnected R := isConnected_singleton.prod (n6_isConnected_punctured hn hW hc hi x)
    have hCc : IsConnected C := (n6_isConnected_punctured hn hW hc hi z).prod isConnected_singleton
    have hVc : IsConnected V := isConnected_singleton.prod (n6_isConnected_punctured hn hW hc hi p)
    have hRC : (R ∩ C).Nonempty := ⟨(x, z), ⟨rfl, hz, hzx⟩, ⟨⟨hx, hxz⟩, rfl⟩⟩
    have hCV : ((R ∪ C) ∩ V).Nonempty :=
      ⟨(p, z), Or.inr ⟨⟨hp, hpz⟩, rfl⟩, ⟨rfl, hz, hzp⟩⟩
    exact ⟨R ∪ C ∪ V, union_subset (union_subset hR hC) hV, (hRc.union hRC hCc).union hCV hVc,
      Or.inl (Or.inl ⟨rfl, hy, fun h => hxy (mem_singleton_iff.mp h).symm⟩),
      Or.inr ⟨rfl, hq, hqp⟩⟩
  choose S hSsub hSconn hSself hSbase using hex
  have he : Ω = ⋃ w : Ω, S w := Subset.antisymm
    (fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, hSself ⟨w, hw⟩⟩)
    (iUnion_subset hSsub)
  refine ⟨⟨(p, q), hpq⟩, ?_⟩
  change IsPreconnected Ω
  rw [he]
  exact isPreconnected_iUnion ⟨(p, q), mem_iInter.mpr hSbase⟩ (fun w => (hSconn w).2)


omit [T2Space M] [ConnectedSpace M] [IsManifold (𝓡∂ n) ∞ M] in
/-- Restrict a centered coordinate patch without changing its coordinate maps. -/
@[expose] def n6_restrictPatch (c : CoordPatch n M) (U : Opens (E n)) (hU : U ≤ c.U)
    (h0 : (0 : E n) ∈ U) : CoordPatch n M where
  U := U
  zero_mem := h0
  φ := c.φ
  ψ := c.ψ
  smooth := c.smooth.mono hU
  inv_smooth := c.inv_smooth.mono (image_mono hU)
  left_inv := fun x hx => c.left_inv x (hU hx)
  isOpen_image := by
    have he : c.φ '' (U : Set (E n)) = c.φ '' (c.U : Set (E n)) ∩ c.ψ ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hU hy, rfl⟩, by rwa [mem_preimage, c.left_inv y (hU hy)]⟩
      · rintro ⟨⟨y, hy, rfl⟩, hxy⟩
        exact ⟨y, by simpa only [mem_preimage, c.left_inv y hy] using hxy, rfl⟩
    rw [he]
    exact c.inv_smooth.continuousOn.isOpen_inter_preimage c.isOpen_image U.isOpen
  image_interior := (image_mono hU).trans c.image_interior

end LocalCalderon.Global
