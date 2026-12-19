module

public import Proof.LocalCalderon.GlobalN4Density
import Proof.LocalCalderon.GlobalPatchG5
import Proof.LocalCalderon.GlobalG11Step2
import Proof.LocalCalderon.GlobalG11Adm
import Proof.LocalCalderon.GlobalG11JetIBP
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalG6CoreC
import Proof.LocalCalderon.GlobalN3CapConormal
import Proof.LocalCalderon.GlobalN3CapGlue
import Proof.LocalCalderon.GlobalPatchG3Alg
import Proof.LocalCalderon.ProductUCPTranspose

@[expose] public section
noncomputable section

namespace LocalCalderon.Global

open Function Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [MeasurableSpace M] [MeasurableSpace N] [BorelSpace M] [BorelSpace N]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Cc" => 𝓘(ℝ, ℂ)

omit [NeZero n] in
theorem n4_l2Loc_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    {U : Set (E n)} {u : E n → F} (h : ContinuousOn u U) : L2Loc U u :=
  fun _ hKU hK => (h.mono hKU).memLp_restrict_of_subset_isCompact hK hK.isClosed.measurableSet Subset.rfl 2

omit [NeZero n] in
theorem n4_smooth_h2Loc {U : Opens (E n)} {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U) :
    H2Loc U u (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u)) := by
  have h1 := hu.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)
  have h2 := h1.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)
  refine ⟨⟨n4_l2Loc_of_continuousOn hu.continuousOn, n4_l2Loc_of_continuousOn h1.continuousOn,
    hu.of_le (by simp) |>.hasWeakFDerivOn_fderiv (μ := volume)⟩,
    n4_l2Loc_of_continuousOn h2.continuousOn, h1.of_le (by simp) |>.hasWeakFDerivOn_fderiv (μ := volume)⟩

omit [NeZero n] in
theorem n4_app_continuousOn {U : Opens (E n)} {L : Thm21.Op n}
    (hL : L.Admissible U) (hC : ContDiffOn ℝ ∞ L.c U)
    {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U) : ContinuousOn (L.app u) U := by
  have h1 := hu.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)
  have h2 := h1.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)
  unfold Thm21.Op.app Thm21.Op.jet
  exact ((continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ =>
    (hL.1 i k).continuousOn.mul
      ((h2.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const)).neg.add
    (continuousOn_finsetSum _ fun i _ => (hL.2.1 i).continuousOn.mul
      (h1.continuousOn.clm_apply continuousOn_const))).add (hC.continuousOn.mul hu.continuousOn)

theorem n4_veryWeak_of_app {U : Opens (E n)} {L : Thm21.Op n}
    (hL : L.Admissible U) {u f : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U)
    (hf : EqOn (L.app u) f U) : Thm21.VeryWeakSol L U u f := by
  refine ⟨n4_l2Loc_of_continuousOn hu.continuousOn, fun ψ hψ hc hs => ?_⟩
  rw [G11.ibp_jet_appT hL (n4_smooth_h2Loc hu) hψ hc hs]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change L.app u x * ψ x = f x * ψ x
  by_cases hx : x ∈ U
  · exact congrArg (fun k => k * ψ x) (hf hx)
  · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), mul_zero, mul_zero]

theorem n4_app_of_veryWeak {U : Opens (E n)} {L : Thm21.Op n}
    (hL : L.Admissible U) (hC : ContDiffOn ℝ ∞ L.c U)
    {u f : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U) (hf : ContinuousOn f U)
    (h : Thm21.VeryWeakSol L U u f) : EqOn (L.app u) f U := by
  have hLu := n4_app_continuousOn hL hC hu
  have hd : ContinuousOn (fun x => L.app u x - f x) U := hLu.sub hf
  have he : ∀ᵐ x ∂volume, x ∈ (U : Set (E n)) → L.app u x - f x = 0 := by
    apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hd.locallyIntegrableOn U.isOpen.measurableSet)
    intro ψ hψ hc hs
    let χ : E n → ℂ := fun x => ψ x
    have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp hψ
    have hχs : tsupport χ = tsupport ψ := by
      simp [χ, tsupport, Function.support]
    have hI := h.2 χ hχ (by rw [HasCompactSupport, hχs]; exact hc) (hχs.symm ▸ hs)
    rw [G11.ibp_jet_appT hL (n4_smooth_h2Loc hu) hχ
      (by rw [HasCompactSupport, hχs]; exact hc) (hχs.symm ▸ hs)] at hI
    have hint {v : E n → ℂ} (hv : ContinuousOn v U) :
        Integrable (fun x => v x * χ x) := by
      have hc' : ContinuousOn (fun x => v x * χ x) U := hv.mul hχ.continuous.continuousOn
      exact G6.integrable_of_memLp_compact hc.isCompact
        (n4_l2Loc_of_continuousOn hc' (tsupport ψ) hs hc.isCompact)
        (fun x hx => by
          have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (hχs.symm ▸ hx)
          simp [hz])
    change ∫ x, ψ x • (L.app u x - f x) = 0
    change ∫ x, χ x * (L.app u x - f x) = 0
    simp_rw [
      mul_comm (χ _), sub_mul]
    rw [integral_sub (hint hLu) (hint hf)]
    exact sub_eq_zero.mpr hI
  have hz := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (E n)))
    ((ae_restrict_iff' U.isOpen.measurableSet).2 he) U.isOpen hd continuousOn_const
  exact fun x hx => sub_eq_zero.mp (hz hx)


theorem n4_strong_response_patch {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A)
    {q u F : M → ℂ} (hq : ContMDiff J Cc ∞ q) (hu : ContMDiff J Cc ∞ u) (hF : ContMDiff J Cc ∞ F)
    (hW : WeakDirichlet g μ A q u (dform u) F) (c : CoordPatch n M) :
    EqOn ((patchOp c g A q).app (u ∘ c.φ))
      (fun z => (Thm21.Jg (pullMetric g c.φ) z : ℂ) * F (c.φ z)) c.U := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ := Thm21.contDiffOn_Jg (pullMetric_smoothElliptic g c)
  apply n4_app_of_veryWeak (G11.patchOp_admissible hμ c hA hqLp) (patchOp_contDiffOn_c c g hA hq)
  · exact (hu.comp_contMDiffOn c.smooth).contDiffOn
  · exact (Complex.ofRealCLM.continuous.comp_continuousOn hJ.continuousOn).mul
      (hF.continuous.comp_continuousOn c.smooth.continuousOn)
  · exact veryWeakSol_patch hμ hA hqLp (G11.weakEqOn_univ hW) c (subset_univ _)

theorem n4_patch_ucp {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A)
    {q w : M → ℂ} (hq : ContMDiff J Cc ∞ q) {W V : Set M} (hW : IsOpen W)
    (hWc : IsConnected W) (hWi : W ⊆ (J).interior M) (hV : IsOpen V) (hVne : V.Nonempty)
    (hVW : V ⊆ W) (hw : ContMDiffOn J Cc ∞ w W) (hVzero : EqOn w 0 V)
    (hpatch : ∀ c : CoordPatch n M, c.φ '' c.U ⊆ W →
      Thm21.VeryWeakSol (patchOp c g A q) c.U (w ∘ c.φ) 0) :
    EqOn w 0 W := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Z := interior {x | w x = 0}
  have hVZ : V ⊆ Z := interior_maximal hVzero hV
  have hWZ : W ⊆ Z := by
    apply hWc.isPreconnected.subset_of_closure_inter_subset isOpen_interior
      (hVne.mono (subset_inter hVW hVZ))
    rintro x ⟨hxc, hxW⟩
    obtain ⟨c, hc0, hcc, hcW⟩ := GP.exists_patch (hWi hxW) hW hxW
    have hxC : x ∈ c.φ '' (c.U : Set (E n)) := ⟨0, c.zero_mem, hc0⟩
    obtain ⟨p, ⟨z, hz, rfl⟩, hpZ⟩ :=
      mem_closure_iff.1 hxc _ c.isOpen_image hxC
    let B := (c.U : Set (E n)) ∩ c.φ ⁻¹' Z
    have hB : IsOpen B := c.smooth.continuousOn.isOpen_inter_preimage c.U.isOpen isOpen_interior
    have hBW : B ⊆ (c.U : Set (E n)) := inter_subset_left
    have hzero : (w ∘ c.φ) =ᵐ[volume.restrict B] 0 := by
      filter_upwards [ae_restrict_mem hB.measurableSet] with t ht
      exact interior_subset ht.2
    have hv := hpatch c hcW
    have hae := GP.ucp_op c.U hcc _ (G11.patchOp_admissible hμ c hA hqLp) _
      hv.1 (fun ψ hψ hψc hs => by simpa using hv.2 ψ hψ hψc hs) B hB
      ⟨z, hz, hpZ⟩ hBW hzero
    have hz := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (E n))) hae c.U.isOpen
      (hw.continuousOn.comp c.smooth.continuousOn (fun y hy => hcW (mem_image_of_mem _ hy)))
      continuousOn_const
    refine interior_maximal ?_ c.isOpen_image hxC
    rintro p ⟨t, ht, rfl⟩
    exact hz ht
  exact fun x hx => interior_subset (hWZ hx)


variable {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
  {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}

omit [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [BorelSpace M] [BorelSpace N] in
/-- The pushforward of a coordinate patch through the match. -/
def n4_imagePatch {S : PreEnlarged n g g' Γ Δ ι A A' q q'}
    (C : N4Candidate S) (c : CoordPatch n M) (hc : c.φ '' c.U ⊆ C.W) : CoordPatch n N := by
  let Ψ := C.matchOn.inv.choose
  have hΨ : ContMDiffOn J J ∞ Ψ (C.map '' C.W) ∧ LeftInvOn Ψ C.map C.W :=
    C.matchOn.inv.choose_spec
  let e : OpenPartialHomeomorph M N :=
    { toFun := C.map
      invFun := Ψ
      source := C.W
      target := C.map '' C.W
      map_source' := fun x hx => mem_image_of_mem _ hx
      map_target' := by rintro _ ⟨x, hx, rfl⟩; simpa only [hΨ.2 hx] using hx
      left_inv' := hΨ.2
      right_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [hΨ.2 hx]
      open_source := C.matchOn.isOpen
      open_target := C.matchOn.isOpen_image
      continuousOn_toFun := C.matchOn.smooth.1.continuousOn
      continuousOn_invFun := hΨ.1.continuousOn }
  refine ⟨c.U, c.zero_mem, C.map ∘ c.φ, c.ψ ∘ Ψ,
    C.matchOn.smooth.1.comp c.smooth (fun _ hz => hc (mem_image_of_mem _ hz)),
    ?_, ?_, ?_, ?_⟩
  · rw [image_comp]
    refine c.inv_smooth.comp (hΨ.1.mono (image_mono hc)) ?_
    rintro _ ⟨x, hx, rfl⟩
    rwa [mem_preimage, hΨ.2 (hc hx)]
  · intro z hz
    change c.ψ (Ψ (C.map (c.φ z))) = z
    rw [hΨ.2 (hc (mem_image_of_mem _ hz)), c.left_inv z hz]
  · rw [image_comp]
    exact e.isOpen_image_of_subset_source c.isOpen_image hc
  · rw [image_comp]
    exact (image_mono hc).trans C.matchOn.image

omit [NeZero n] in
theorem n4_exists_smooth_test_of_mul {U : Opens (E n)} {a ψ : E n → ℂ}
    (ha : ContDiffOn ℝ ∞ a U) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hU : tsupport ψ ⊆ U) :
    ∃ χ : E n → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ tsupport ψ ∧
      EqOn χ (fun x => a x * ψ x) U := by
  obtain ⟨hχ, hχc, hχs⟩ := GP.contDiff_indicator U.isOpen hc hU (ha.mul hψ.contDiffOn)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])
  exact ⟨_, hχ, hχc, hχs, fun x hx => indicator_of_mem hx _⟩

omit [NeZero n] in
theorem n4_exists_smooth_germ {U : Opens (E n)} {u : E n → ℂ}
    (hu : ContDiffOn ℝ ∞ u U) {y : E n} (hy : y ∈ U) :
    ∃ v : E n → ℂ, ContDiff ℝ ∞ v ∧ v =ᶠ[𝓝 y] u := by
  obtain ⟨χ, hχ, -, hχ1, hχc, hχU⟩ := (isCompact_singleton (x := y)).exists_contDiff_cutoff_eventuallyEq_one
    U.isOpen (singleton_subset_iff.mpr hy)
  have hχC : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hχCs : tsupport (fun z => (χ z : ℂ)) = tsupport χ := by
    simp [tsupport, Function.support]
  obtain ⟨v, hv, -, -, he⟩ := n4_exists_smooth_test_of_mul hu hχC (by rw [HasCompactSupport, hχCs]; exact hχc) (hχCs.symm ▸ hχU)
  refine ⟨v, hv, ?_⟩
  filter_upwards [U.isOpen.mem_nhds hy, hχ1 y (mem_singleton y)] with z hz hχz
  change χ z = 1 at hχz
  rw [he hz]
  change u z * (χ z : ℂ) = u z
  rw [hχz, Complex.ofReal_one, mul_one]

omit [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [BorelSpace M] [BorelSpace N] in
theorem n4_density_for_local_functions {S : PreEnlarged n g g' Γ Δ ι A A' q q'}
    (C : N4Candidate S) (c : CoordPatch n M) (hc : c.φ '' c.U ⊆ C.W)
    {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u c.U) {y : E n} (hy : y ∈ c.U) :
    (patchOp (n4_imagePatch C c hc) S.g₂ S.A₂ S.q₂).app u y =
      C.b (c.φ y) * (patchOp c S.g₁ S.A₁ S.q₁).app (fun z => C.a (c.φ z) * u z) y := by
  obtain ⟨v, hv, h⟩ := n4_exists_smooth_germ hu hy
  have h' : (fun z => C.a (c.φ z) * v z) =ᶠ[𝓝 y] (fun z => C.a (c.φ z) * u z) :=
    EventuallyEq.rfl.mul h (f := fun z => C.a (c.φ z))
  unfold patchOp
  rw [n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl h.symm,
    n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl h'.symm]
  exact C.matchOn.density c hc v hv y hy


omit [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [BorelSpace M] [BorelSpace N] in
theorem n4_match_cap_iff {S : PreEnlarged n g g' Γ Δ ι A A' q q'}
    (C : N4Candidate S) {x : M} (hx : x ∈ C.W) :
    C.map x ∈ S.c₂.E ↔ x ∈ S.c₁.E := by
  obtain ⟨Ω, hΩ, hE, hθ, hi, hI, hψ, hl, hR, hCap⟩ := S.θ_nbhd
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := hCap.symm ▸ h
    have hxy := C.matchOn.injOn hx (C.matchOn.cap_sub hy)
      (he.symm.trans (C.matchOn.on_cap y hy).1.symm)
    exact hxy.symm ▸ hy
  · intro h
    rw [(C.matchOn.on_cap x h).1, ← hCap]
    exact mem_image_of_mem _ h

omit [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [BorelSpace M] [BorelSpace N] in
theorem n4_matching_source_density {S : PreEnlarged n g g' Γ Δ ι A A' q q'}
    (C : N4Candidate S) (c : CoordPatch n M) (hc : c.φ '' c.U ⊆ C.W)
    {F₁ : M → ℂ} {F₂ : N → ℂ} (hF₁ : support F₁ ⊆ S.c₁.E) (hF₂ : support F₂ ⊆ S.c₂.E)
    (hF : EqOn (F₂ ∘ S.θ) F₁ S.c₁.E) {y : E n} (hy : y ∈ c.U) :
    let d := n4_imagePatch C c hc
    let f₁ := (Thm21.Jg (pullMetric S.g₁ c.φ) y : ℂ) * F₁ (c.φ y)
    let f₂ := (Thm21.Jg (pullMetric S.g₂ d.φ) y : ℂ) * F₂ (d.φ y)
    f₂ = C.b (c.φ y) * f₁ ∧ f₂ = C.a (c.φ y) * f₁ := by
  dsimp only
  have hx := hc (mem_image_of_mem c.φ hy)
  by_cases hCap : c.φ y ∈ S.c₁.E
  · have hcap := C.matchOn.on_cap (c.φ y) hCap
    have hW : ∀ᶠ z in 𝓝 y, c.φ z ∈ S.c₁.E :=
      (c.smooth.continuousOn.continuousAt (c.U.isOpen.mem_nhds hy)).eventually_mem
        (S.c₁.isOpen_E.mem_nhds hCap)
    have hm : C.map ∘ c.φ =ᶠ[𝓝 y] S.θ ∘ c.φ := by
      filter_upwards [hW] with z hz
      exact (C.matchOn.on_cap _ hz).1
    obtain ⟨Ω, hΩ, hE, hθ, _, _, _, _, _, _⟩ := S.θ_nbhd
    have hyΩ := hE (subset_closure hCap)
    have hθy := (hθ.contMDiffAt (hΩ.mem_nhds hyΩ)).mdifferentiableAt (by simp)
    have hcy := (c.smooth.contMDiffAt (c.U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
    have hmet : pullMetric S.g₂ (S.θ ∘ c.φ) y = pullMetric S.g₁ c.φ y := by
      funext i j
      unfold pullMetric
      rw [mfderiv_comp y hθy hcy]
      exact S.cap_metric (c.φ y) hCap _ _
    have hmet' := (n4_pullMetric_congr hm S.g₂).eq_of_nhds.trans hmet
    have hf' : F₂ (C.map (c.φ y)) = F₁ (c.φ y) := hcap.1 ▸ hF hCap
    change (Thm21.Jg (pullMetric S.g₂ (C.map ∘ c.φ)) y : ℂ) * F₂ (C.map (c.φ y)) =
      C.b (c.φ y) * ((Thm21.Jg (pullMetric S.g₁ c.φ) y : ℂ) * F₁ (c.φ y)) ∧
      (Thm21.Jg (pullMetric S.g₂ (C.map ∘ c.φ)) y : ℂ) * F₂ (C.map (c.φ y)) =
        C.a (c.φ y) * ((Thm21.Jg (pullMetric S.g₁ c.φ) y : ℂ) * F₁ (c.φ y))
    simp only [Thm21.Jg, hmet', hf', hcap.2.1, hcap.2.2, one_mul, and_self]
  · have h₂ : C.map (c.φ y) ∉ S.c₂.E := fun h => hCap ((n4_match_cap_iff C hx).mp h)
    have hf₁ : F₁ (c.φ y) = 0 := notMem_support.mp (fun h => hCap (hF₁ h))
    have hf₂ : F₂ (C.map (c.φ y)) = 0 := notMem_support.mp (fun h => h₂ (hF₂ h))
    change (Thm21.Jg (pullMetric S.g₂ (C.map ∘ c.φ)) y : ℂ) * F₂ (C.map (c.φ y)) =
      C.b (c.φ y) * ((Thm21.Jg (pullMetric S.g₁ c.φ) y : ℂ) * F₁ (c.φ y)) ∧
      (Thm21.Jg (pullMetric S.g₂ (C.map ∘ c.φ)) y : ℂ) * F₂ (C.map (c.φ y)) =
        C.a (c.φ y) * ((Thm21.Jg (pullMetric S.g₁ c.φ) y : ℂ) * F₁ (c.φ y))
    simp only [hf₁, hf₂, mul_zero, and_self]

omit [NeZero n] in
theorem n4_app_sub_of_smoothOn {U : Opens (E n)} (L : Thm21.Op n) {u v : E n → ℂ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) {z : E n} (hz : z ∈ U) :
    L.app (u - v) z = L.app u z - L.app v z := by
  have hdiff {x : E n} (hx : x ∈ U) :
      fderiv ℝ (u - v) x = fderiv ℝ u x - fderiv ℝ v x :=
    fderiv_sub ((hu.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp))
      ((hv.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp))
  have he : fderiv ℝ (u - v) =ᶠ[𝓝 z] fderiv ℝ u - fderiv ℝ v := by
    filter_upwards [U.isOpen.mem_nhds hz] with x hx
    exact hdiff hx
  have hu' := hu.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)
  have hv' := hv.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)
  have hd2 := fderiv_sub ((hu'.contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp))
    ((hv'.contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp))
  unfold Thm21.Op.app Thm21.Op.jet
  rw [he.fderiv_eq, hd2, hdiff hz]
  simp [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The forward match identity follows from the density equality, pointwise source
transport, and unique continuation from the cap. -/
theorem n4_match_forward {S : PreEnlarged n g g' Γ Δ ι A A' q q'}
    (C : N4Candidate S) {F₁ u₁ : M → ℂ} {F₂ u₂ : N → ℂ}
    (hF₁ : ContMDiff J Cc ∞ F₁) (hF₂ : ContMDiff J Cc ∞ F₂)
    (hu₁ : ContMDiff J Cc ∞ u₁) (hu₂ : ContMDiff J Cc ∞ u₂)
    (hW₁ : WeakDirichlet S.g₁ S.μ₁ S.A₁ S.q₁ u₁ (dform u₁) F₁)
    (hW₂ : WeakDirichlet S.g₂ S.μ₂ S.A₂ S.q₂ u₂ (dform u₂) F₂)
    (hs₁ : support F₁ ⊆ S.c₁.E) (hs₂ : support F₂ ⊆ S.c₂.E)
    (hF : EqOn (F₂ ∘ S.θ) F₁ S.c₁.E) (hu : EqOn (u₂ ∘ S.θ) u₁ S.c₁.E) :
    EqOn u₁ (fun x => C.a x * u₂ (C.map x)) C.W := by
  let w := fun x => u₁ x - C.a x * u₂ (C.map x)
  have hw : ContMDiffOn J Cc ∞ w C.W :=
    hu₁.contMDiffOn.sub
      ((contDiff_mul (𝕜 := ℝ) (n := ∞) (𝔸 := ℂ)).contMDiff.comp_contMDiffOn
        (C.matchOn.smooth.2.1.prodMk_space (hu₂.comp_contMDiffOn C.matchOn.smooth.1)))
  have hzero : EqOn w 0 S.c₁.E := by
    intro x hx
    obtain ⟨hm, ha, hb⟩ := C.matchOn.on_cap x hx
    change u₁ x - C.a x * u₂ (C.map x) = 0
    rw [hm, ha, one_mul, show u₂ (S.θ x) = u₁ x from hu hx, sub_self]
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  have hqLp : MemLp S.q₁ ⊤ S.μ₁ :=
    S.smooth.2.2.1.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm := n4_patch_ucp S.vol₁ S.smooth.1 S.smooth.2.2.1 C.matchOn.isOpen
    C.matchOn.isConnected C.matchOn.sub S.c₁.isOpen_E S.c₁.isConnected_E.nonempty
    C.matchOn.cap_sub hw hzero ?_
  · exact fun x hx => sub_eq_zero.mp (hm hx)
  · intro c hc
    let d := n4_imagePatch C c hc
    let L := patchOp c S.g₁ S.A₁ S.q₁
    have hu₂' := (hu₂.comp_contMDiffOn d.smooth).contDiffOn
    have ha := (C.matchOn.smooth.2.1.comp c.smooth (fun y hy => hc (mem_image_of_mem _ hy))).contDiffOn
    apply n4_veryWeak_of_app (G11.patchOp_admissible S.vol₁ c S.smooth.1 hqLp)
      ((hw.comp c.smooth (fun y hy => hc (mem_image_of_mem _ hy))).contDiffOn)
    intro y hy
    have he₁ := n4_strong_response_patch S.vol₁ S.smooth.1 S.smooth.2.2.1 hu₁ hF₁ hW₁ c hy
    have he₂ := n4_strong_response_patch S.vol₂ S.smooth.2.1 S.smooth.2.2.2 hu₂ hF₂ hW₂ d hy
    have heD := n4_density_for_local_functions C c hc hu₂' hy
    have heS := (n4_matching_source_density C c hc hs₁ hs₂ hF hy).1
    have heB := mul_left_cancel₀ (C.matchOn.pos _ (hc (mem_image_of_mem _ hy))).2.1
      (heD.symm.trans (he₂.trans heS))
    change L.app ((u₁ ∘ c.φ) - fun z => C.a (c.φ z) * (u₂ ∘ d.φ) z) y = 0
    have hProd : ContDiffOn ℝ ∞ (fun z => C.a (c.φ z) * (u₂ ∘ d.φ) z) c.U := ha.mul hu₂'
    rw [n4_app_sub_of_smoothOn L (hu₁.comp_contMDiffOn c.smooth).contDiffOn hProd hy]
    exact sub_eq_zero.mpr (he₁.trans heB.symm)


theorem n4_patch_appT_neg_eq_app {g : Metric n M} {A : Form n M} (hA : SmoothForm A)
    {q : M → ℂ} (c : CoordPatch n M) {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hψU : tsupport ψ ⊆ c.U) (z : E n) :
    (patchOp c g (-A) q).appT ψ z = (patchOp c g A q).app ψ z := by
  by_cases hz : z ∈ c.U
  · have hAn : SmoothForm (-A) := fun p i => (hA p i).neg
    have hneg : (fun x i => -pullForm (-A) c.φ x i) = pullForm A c.φ := by
      funext x i
      simp [pullForm]
    unfold patchOp
    rw [GP.appT_magOp c.U.isOpen (pullMetric_smoothElliptic g c)
      (fun i => GP.pullForm_contDiffOn c hAn i) _ hψ hz, hneg]
  · have ht : z ∉ tsupport ψ := fun h => hz (hψU h)
    rw [(Thm21.PU.app_appT_zero _ ht).2, (Thm21.PU.app_appT_zero _ ht).1]

theorem n4_transpose_test {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q v F : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hW : WeakDirichlet g μ (-A) q v (dform v) F)
    (c : CoordPatch n M) {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ c.U) :
    (∫ z, v (c.φ z) * (patchOp c g A q).app ψ z) =
      ∫ z, ((Thm21.Jg (pullMetric g c.φ) z : ℂ) * F (c.φ z)) * ψ z := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAn : SmoothForm (-A) := fun p i => (hA p i).neg
  have he := (veryWeakSol_patch hμ hAn hqLp (G11.weakEqOn_univ hW) c (subset_univ _)).2
    ψ hψ hψc hψU
  simpa only [Function.comp_apply, n4_patch_appT_neg_eq_app hA c hψ hψU] using he

theorem n4_integrable_mul_app {U : Opens (E n)} {L : Thm21.Op n}
    (hL : L.Admissible U) (hc : ContDiffOn ℝ ∞ L.c U) {v ψ : E n → ℂ}
    (hv : ContinuousOn v U) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) : Integrable (fun x => v x * L.app ψ x) := by
  exact G6.integrable_of_memLp_compact hψc.isCompact
    (n4_l2Loc_of_continuousOn (hv.mul (n4_app_continuousOn hL hc hψ.contDiffOn))
      _ hψU hψc.isCompact)
    (fun x hx => by rw [(Thm21.PU.app_appT_zero L hx).1, mul_zero])

/-- Test the transpose response against the primal density identity, dividing
the transported test by the forward gauge before applying that identity. -/
theorem n4_match_transpose {S : PreEnlarged n g g' Γ Δ ι A A' q q'}
    (C : N4Candidate S) {F₁ v₁ : M → ℂ} {F₂ v₂ : N → ℂ}
    (hv₁ : ContMDiff J Cc ∞ v₁) (hv₂ : ContMDiff J Cc ∞ v₂)
    (hW₁ : WeakDirichlet S.g₁ S.μ₁ (-S.A₁) S.q₁ v₁ (dform v₁) F₁)
    (hW₂ : WeakDirichlet S.g₂ S.μ₂ (-S.A₂) S.q₂ v₂ (dform v₂) F₂)
    (hs₁ : support F₁ ⊆ S.c₁.E) (hs₂ : support F₂ ⊆ S.c₂.E)
    (hF : EqOn (F₂ ∘ S.θ) F₁ S.c₁.E) (hv : EqOn (v₂ ∘ S.θ) v₁ S.c₁.E) :
    EqOn v₁ (fun x => C.b x * v₂ (C.map x)) C.W := by
  let w := fun x => v₁ x - C.b x * v₂ (C.map x)
  have hw : ContMDiffOn J Cc ∞ w C.W :=
    hv₁.contMDiffOn.sub
      ((contDiff_mul (𝕜 := ℝ) (n := ∞) (𝔸 := ℂ)).contMDiff.comp_contMDiffOn
        (C.matchOn.smooth.2.2.prodMk_space (hv₂.comp_contMDiffOn C.matchOn.smooth.1)))
  have hzero : EqOn w 0 S.c₁.E := by
    intro x hx
    obtain ⟨hm, ha, hb⟩ := C.matchOn.on_cap x hx
    change v₁ x - C.b x * v₂ (C.map x) = 0
    rw [hm, hb, one_mul, show v₂ (S.θ x) = v₁ x from hv hx, sub_self]
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  have hqLp : MemLp S.q₁ ⊤ S.μ₁ :=
    S.smooth.2.2.1.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAn : SmoothForm (-S.A₁) := fun p i => (S.smooth.1 p i).neg
  have hm := n4_patch_ucp S.vol₁ hAn S.smooth.2.2.1 C.matchOn.isOpen
    C.matchOn.isConnected C.matchOn.sub S.c₁.isOpen_E S.c₁.isConnected_E.nonempty
    C.matchOn.cap_sub hw hzero ?_
  · exact fun x hx => sub_eq_zero.mp (hm hx)
  · intro c hc
    let d := n4_imagePatch C c hc
    let L := patchOp c S.g₁ S.A₁ S.q₁
    let K := patchOp d S.g₂ S.A₂ S.q₂
    let a := C.a ∘ c.φ
    let b := C.b ∘ c.φ
    have hdW : MapsTo c.φ c.U C.W := fun y hy => hc (mem_image_of_mem _ hy)
    have ha : ContDiffOn ℝ ∞ a c.U := (C.matchOn.smooth.2.1.comp c.smooth hdW).contDiffOn
    have hb : ContDiffOn ℝ ∞ b c.U := (C.matchOn.smooth.2.2.comp c.smooth hdW).contDiffOn
    have ha0 : ∀ y ∈ c.U, a y ≠ 0 := fun y hy => (C.matchOn.pos _ (hdW hy)).1
    refine ⟨n4_l2Loc_of_continuousOn (hw.continuousOn.comp c.smooth.continuousOn hdW), ?_⟩
    intro ψ hψ hψc hψU
    obtain ⟨χ, hχ, hχc, hχψ, hχeq⟩ := n4_exists_smooth_test_of_mul (ha.inv ha0) hψ hψc hψU
    have hχU := hχψ.trans hψU
    have hψa : EqOn (fun z => a z * χ z) ψ c.U := by
      intro z hz
      change a z * χ z = ψ z
      rw [hχeq hz]
      change a z * ((a z)⁻¹ * ψ z) = ψ z
      rw [← mul_assoc, mul_inv_cancel₀ (ha0 z hz), one_mul]
    have hK : ∀ z, K.app χ z = b z * L.app ψ z := by
      intro z
      by_cases hz : z ∈ c.U
      · have he : (fun x => a x * χ x) =ᶠ[𝓝 z] ψ := by
          filter_upwards [c.U.isOpen.mem_nhds hz] with x hx
          exact hψa hx
        exact (n4_density_for_local_functions C c hc hχ.contDiffOn hz).trans
          (congrArg (b z * ·) (n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl he))
      · rw [(Thm21.PU.app_appT_zero K (fun h => hz (hχU h))).1,
          (Thm21.PU.app_appT_zero L (fun h => hz (hψU h))).1, mul_zero]
    have hSource : ∀ z, ((Thm21.Jg (pullMetric S.g₂ d.φ) z : ℂ) * F₂ (d.φ z)) * χ z =
        ((Thm21.Jg (pullMetric S.g₁ c.φ) z : ℂ) * F₁ (c.φ z)) * ψ z := by
      intro z
      by_cases hz : z ∈ c.U
      · rw [(n4_matching_source_density C c hc hs₁ hs₂ hF hz).2]
        change (a z * _) * χ z = _
        rw [mul_comm (a z), mul_assoc, show a z * χ z = ψ z from hψa hz]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hχU h)),
          image_eq_zero_of_notMem_tsupport (fun h => hz (hψU h)), mul_zero, mul_zero]
    have h₁ := n4_transpose_test S.vol₁ S.smooth.1 S.smooth.2.2.1 hW₁ c hψ hψc hψU
    have h₂ := n4_transpose_test S.vol₂ S.smooth.2.1 S.smooth.2.2.2 hW₂ d hχ hχc hχU
    have hi := G11.patchOp_admissible S.vol₁ c S.smooth.1 hqLp
    have hC := patchOp_contDiffOn_c c S.g₁ S.smooth.1 S.smooth.2.2.1
    have hI₁ : Integrable (fun z => v₁ (c.φ z) * L.app ψ z) :=
      n4_integrable_mul_app hi hC (hv₁.continuous.comp_continuousOn c.smooth.continuousOn) hψ hψc hψU
    have hI₂ : Integrable (fun z => (b z * v₂ (d.φ z)) * L.app ψ z) :=
      n4_integrable_mul_app hi hC
        (hb.continuousOn.mul (hv₂.continuous.comp_continuousOn d.smooth.continuousOn)) hψ hψc hψU
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    calc
      _ = ∫ z, (v₁ (c.φ z) - b z * v₂ (d.φ z)) * L.app ψ z := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          change _ * _ = _ * L.app ψ z
          rw [n4_patch_appT_neg_eq_app S.smooth.1 c hψ hψU z]
          rfl
      _ = (∫ z, v₁ (c.φ z) * L.app ψ z) -
          ∫ z, (b z * v₂ (d.φ z)) * L.app ψ z := by
        simp_rw [sub_mul]
        exact integral_sub hI₁ hI₂
      _ = 0 := by
        rw [sub_eq_zero, h₁, ← h₂.trans (integral_congr_ae (Eventually.of_forall hSource))]
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          change v₂ (d.φ z) * K.app χ z = _
          rw [hK z]
          ring


omit [ConnectedSpace M] [ConnectedSpace N] in
theorem n4_cap_integral_change (S : PreEnlarged n g g' Γ Δ ι A A' q q') (F : N → ℂ) :
    (∫ y in S.c₂.E, F y ∂S.μ₂) = ∫ x in S.c₁.E, F (S.θ x) ∂S.μ₁ := by
  obtain ⟨Ω, hΩ, hE, hθ, hi, hΩ', hψ, hInv, _, hCap⟩ := S.θ_nbhd
  have hEO : S.c₁.E ⊆ Ω := subset_closure.trans hE
  have hψE : ContMDiffOn J J ∞ S.θinv (S.θ '' S.c₁.E) := hψ.mono (image_mono hEO)
  have hE' : IsOpen (S.θ '' S.c₁.E) := hCap.symm ▸ S.c₂.isOpen_E
  let e := N3.nbhdDiffeomorph S.c₁.isOpen_E (hθ.mono hEO) hE' hψE
    (fun x hx => hInv (hEO hx))
  let i : S.c₁.E → M := Subtype.val
  have hiE : MeasurableEmbedding i := MeasurableEmbedding.subtypeVal S.c₁.isOpen_E.measurableSet
  let T : S.c₁.E → N := S.θ ∘ i
  have hT : MeasurableEmbedding T :=
    (MeasurableEmbedding.subtypeVal hE'.measurableSet).comp
      e.toOpenPartialHomeomorph.toHomeomorphSourceTarget.toMeasurableEquiv.measurableEmbedding
  let ρ := S.μ₁.comap i
  have hm₁ : ρ.map i = S.μ₁.restrict S.c₁.E := by
    simpa only [i, Subtype.range_coe] using hiE.map_comap S.μ₁
  have hm₂ : ρ.map T = S.μ₂.restrict S.c₂.E := by
    have hθm : AEMeasurable S.θ (ρ.map i) :=
      hm₁.symm ▸ (hθ.mono hEO).continuousOn.aemeasurable S.c₁.isOpen_E.measurableSet
    change ρ.map (S.θ ∘ i) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hθm hiE.measurable.aemeasurable, hm₁, ← hCap]
    exact N3.volume_map_of_isometricOn S.vol₁ S.vol₂ S.c₁.isOpen_E
      (hθ.mono hEO) (hi.mono hEO) S.cap_metric
  rw [← hm₁, ← hm₂, hiE.integral_map, hT.integral_map]
  rfl


omit [ConnectedSpace M] [ConnectedSpace N] in
/-- Kernel equality on the cap rectangle gives equality of smooth cap
responses, also when both kernels are read with their variables exchanged. -/
theorem n4_cap_response_from_kernel (S : PreEnlarged n g g' Γ Δ ι A A' q q')
    {K₁ : M × M → ℂ} {K₂ : N × N → ℂ}
    (hcap : ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (S.c₁.E ×ˢ S.c₁.E),
      K₁ z = K₂ (S.θ z.1, S.θ z.2)) {F₁ u₁ : M → ℂ} {F₂ u₂ : N → ℂ}
    (hs₁ : support F₁ ⊆ S.c₁.E) (hs₂ : support F₂ ⊆ S.c₂.E)
    (hF : EqOn (F₂ ∘ S.θ) F₁ S.c₁.E)
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (h₁ : u₁ =ᵐ[S.μ₁] fun x => ∫ y, K₁ (x, y) * F₁ y ∂S.μ₁)
    (h₂ : u₂ =ᵐ[S.μ₂] fun x => ∫ y, K₂ (x, y) * F₂ y ∂S.μ₂) :
    EqOn (u₂ ∘ S.θ) u₁ S.c₁.E := by
  obtain ⟨Ω, hΩ, hE, hθ, hi, _, _, _, _, hCap⟩ := S.θ_nbhd
  have hEO : S.c₁.E ⊆ Ω := subset_closure.trans hE
  have hθE := hθ.mono hEO
  have hθm := hθE.continuousOn.aemeasurable (μ := S.μ₁) S.c₁.isOpen_E.measurableSet
  have hmap := N3.volume_map_of_isometricOn S.vol₁ S.vol₂ S.c₁.isOpen_E hθE (hi.mono hEO) S.cap_metric
  rw [hCap] at hmap
  have hT : Tendsto S.θ (ae (S.μ₁.restrict S.c₁.E)) (ae S.μ₂) :=
    (Measure.tendsto_ae_map hθm).mono_right (hmap.symm ▸ ae_mono Measure.restrict_le_self)
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  have : S.μ₁.IsOpenPosMeasure := ⟨fun U hU hne => (S.vol₁.pos_of_isOpen hU hne).ne'⟩
  have hslice : ∀ᵐ x ∂S.μ₁.restrict S.c₁.E, ∀ᵐ y ∂S.μ₁.restrict S.c₁.E,
      K₁ (x, y) = K₂ (S.θ x, S.θ y) := by
    rw [← Measure.prod_restrict] at hcap
    exact Measure.ae_ae_of_ae_prod hcap
  apply Measure.eqOn_open_of_ae_eq (μ := S.μ₁) _ S.c₁.isOpen_E
    (hu₂.comp_continuousOn hθE.continuousOn) hu₁.continuousOn
  filter_upwards [ae_restrict_of_ae h₁, hT h₂, hslice] with x hx₁ hx₂ hx
  change u₂ (S.θ x) = u₁ x
  change u₂ (S.θ x) = ∫ y, K₂ (S.θ x, y) * F₂ y ∂S.μ₂ at hx₂
  rw [hx₁, hx₂, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => show K₂ (S.θ x, y) * F₂ y = 0 from
      mul_eq_zero_of_right _ (notMem_support.mp (fun h => hy (hs₂ h)))),
    n4_cap_integral_change S (fun y => K₂ (S.θ x, y) * F₂ y),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => show K₁ (x, y) * F₁ y = 0 from
      mul_eq_zero_of_right _ (notMem_support.mp (fun h => hy (hs₁ h))))]
  apply integral_congr_ae
  filter_upwards [hx, ae_restrict_mem S.c₁.isOpen_E.measurableSet] with y hy hyE
  rw [hy, show F₂ (S.θ y) = F₁ y from hF hyE]

omit [ConnectedSpace M] [ConnectedSpace N] [T2Space M] [T2Space N] [CompactSpace N] [BorelSpace N] in
theorem n4_cap_kernel_swap (S : PreEnlarged n g g' Γ Δ ι A A' q q')
    {K₁ : M × M → ℂ} {K₂ : N × N → ℂ}
    (hcap : ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (S.c₁.E ×ˢ S.c₁.E),
      K₁ z = K₂ (S.θ z.1, S.θ z.2)) :
    ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (S.c₁.E ×ˢ S.c₁.E),
      K₁ (z.2, z.1) = K₂ (S.θ z.2, S.θ z.1) := by
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  rw [← Measure.prod_restrict] at hcap ⊢
  have hT : Tendsto Prod.swap (ae ((S.μ₁.restrict S.c₁.E).prod (S.μ₁.restrict S.c₁.E)))
      (ae ((S.μ₁.restrict S.c₁.E).prod (S.μ₁.restrict S.c₁.E))) := by
    nth_rw 2 [← Measure.prod_swap (μ := S.μ₁.restrict S.c₁.E) (ν := S.μ₁.restrict S.c₁.E)]
    exact Measure.tendsto_ae_map measurable_swap.aemeasurable
  exact hT hcap

end LocalCalderon.Global
