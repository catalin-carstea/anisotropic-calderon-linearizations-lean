module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalG11Patch
public import Proof.LocalCalderon.GlobalG11Sol
public import Proof.LocalCalderon.GlobalG11Lin
public import Proof.LocalCalderon.GlobalG11Adm
import Mathlib

/-! # G11, step 2 (conditional on G3 and its converse): the local Green kernel of a patch -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

section

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

variable (n M) in
/-- The converse of G3 (explicit hypothesis of the conditional step 2): a compactly supported
`H²` function of a patch, extended by zero, is a weak Dirichlet solution on `M` with source
`J⁻¹ · (J·P u)`. -/
def greenConverseStmt : Prop :=
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A)
    {q : M → ℂ} (hq : MemLp q ⊤ μ) (c : CoordPatch n M) (u : E n → ℂ)
    (Du : E n → E n →L[ℝ] ℂ) (D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ),
    H2Loc c.U u Du D2u → HasCompactSupport u → tsupport u ⊆ (c.U : Set (E n)) →
    MemLp (Fsrc g c ((patchOp c g A q).jet u ((tsupport u).indicator Du)
      ((tsupport u).indicator D2u))) 2 μ ∧
    ∃ Dt : Form n M, WeakDirichlet g μ A q (patchExt c u) Dt
      (Fsrc g c ((patchOp c g A q).jet u ((tsupport u).indicator Du)
        ((tsupport u).indicator D2u)))

theorem weakEqOn_univ {g : Metric n M} {μ : Measure M} {A : Form n M} {q u : M → ℂ}
    {Du : Form n M} {F : M → ℂ} (h : WeakDirichlet g μ A q u Du F) :
    WeakEqOn g μ A q univ u Du F := by
  refine ⟨fun p => ?_, fun v hv hsupp => ?_⟩
  · have h1 := h.1 p
    simp only [preimage_univ, inter_univ]
    exact ⟨h1.1, h1.2.1⟩
  · refine h.2 v hv (fun x hx => ?_)
    have hxi : x ∉ (𝓡∂ n).interior M := fun hi =>
      (𝓡∂ n).disjoint_interior_boundary.le_bot ⟨hi, hx⟩
    exact image_eq_zero_of_notMem_tsupport (fun ht => hxi (hsupp ht).2)

theorem patch_green_exists (hn : 2 ≤ n) (hG3 : veryWeakSol_patchStmt n M)
    (hconv : greenConverseStmt n M) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q)
    (hsolv : ∀ F : M → ℂ, MemLp F 2 μ → ∃ u Du, WeakDirichlet g μ A q u Du F)
    (c : CoordPatch n M) (hadm : (patchOp c g A q).Admissible (c.U : Set (E n))) :
    ∃ G : Thm21.P n → ℂ, Thm21.GreenKernel (patchOp c g A q) c.U G ∧
      ∀ f : E n → ℂ, MemLp f 2 volume → HasCompactSupport f →
        tsupport f ⊆ (c.U : Set (E n)) → ∀ u Du, WeakDirichlet g μ A q u Du (Fsrc g c f) →
          Thm21.kernelOp (c.U : Set (E n)) G f =ᵐ[volume.restrict (c.U : Set (E n))]
            fun y => u (c.φ y) := by
  classical
  have hUm : MeasurableSet (c.U : Set (E n)) := c.U.isOpen.measurableSet
  obtain ⟨⟨C, hC⟩, hLin⟩ := sol_main hμ hA hq hinj hsolv
  let solu : (M → ℂ) → M → ℂ := fun F =>
    if h : MemLp F 2 μ then Classical.choose (hsolv F h) else 0
  have hsolu : ∀ F, MemLp F 2 μ → ∃ Du, WeakDirichlet g μ A q (solu F) Du F := by
    intro F hF
    simp only [solu, dif_pos hF]
    exact Classical.choose_spec (hsolv F hF)
  -- the submodules
  let S : Submodule ℂ (E n → ℂ) :=
    { carrier := {f | MemLp f 2 volume ∧ HasCompactSupport f ∧
        tsupport f ⊆ (c.U : Set (E n))}
      add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
        (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩
      zero_mem' := ⟨MemLp.zero, HasCompactSupport.zero, by simp⟩
      smul_mem' := fun a f hf => ⟨hf.1.const_smul a, hf.2.1.smul_left,
        (tsupport_smul_subset_right (fun _ => a) f).trans hf.2.2⟩ }
  let N : Submodule ℂ (E n → ℂ) :=
    { carrier := {f | f =ᵐ[volume.restrict (c.U : Set (E n))] 0}
      add_mem' := fun {f g} hf hg => by
        show f + g =ᵐ[volume.restrict (c.U : Set (E n))] 0
        filter_upwards [(hf : f =ᵐ[volume.restrict (c.U : Set (E n))] 0),
          (hg : g =ᵐ[volume.restrict (c.U : Set (E n))] 0)] with y h1 h2
        simp [h1, h2]
      zero_mem' := (Filter.EventuallyEq.refl _ _ : (0 : E n → ℂ) =ᵐ[volume.restrict (c.U : Set (E n))] 0)
      smul_mem' := fun a f hf => by
        show a • f =ᵐ[volume.restrict (c.U : Set (E n))] 0
        filter_upwards [(hf : f =ᵐ[volume.restrict (c.U : Set (E n))] 0)] with y h1
        simp [h1] }
  have hmemN : ∀ f, f ∈ N ↔ f =ᵐ[volume.restrict (c.U : Set (E n))] 0 := fun f => Iff.rfl
  have hmemS : ∀ f, f ∈ S ↔ (MemLp f 2 volume ∧ HasCompactSupport f ∧
      tsupport f ⊆ (c.U : Set (E n))) := fun f => Iff.rfl
  let σ : (E n → ℂ) → E n → ℂ := fun f y => solu (Fsrc g c f) (c.φ y)
  have hF_mem : ∀ f ∈ S, MemLp (Fsrc g c f) 2 μ := fun f hf =>
    Fsrc_memLp hμ c hf.1 hf.2.1 hf.2.2
  have hσlin : ∀ f₁ ∈ S, ∀ f₂ ∈ S, ∀ c₁ c₂ : ℂ,
      σ (fun y => c₁ * f₁ y + c₂ * f₂ y) =ᵐ[volume.restrict (c.U : Set (E n))]
        fun y => c₁ * σ f₁ y + c₂ * σ f₂ y := by
    intro f₁ hf₁ f₂ hf₂ c₁ c₂
    have hcomb : (fun y => c₁ * f₁ y + c₂ * f₂ y) ∈ S := by
      have : (fun y => c₁ * f₁ y + c₂ * f₂ y) = c₁ • f₁ + c₂ • f₂ := by
        funext y; simp
      rw [this]; exact S.add_mem (S.smul_mem c₁ hf₁) (S.smul_mem c₂ hf₂)
    obtain ⟨Du₁, h₁⟩ := hsolu _ (hF_mem f₁ hf₁)
    obtain ⟨Du₂, h₂⟩ := hsolu _ (hF_mem f₂ hf₂)
    obtain ⟨Du, h⟩ := hsolu _ (hF_mem _ hcomb)
    have key := hLin _ _ _ (hF_mem f₁ hf₁) (hF_mem f₂ hf₂) (hF_mem _ hcomb) c₁ c₂
      (by rw [Fsrc_lin]) _ _ _ _ _ _ h₁ h₂ h
    exact (ae_patch n M hμ c (fun x => solu (Fsrc g c fun y => c₁ * f₁ y + c₂ * f₂ y) x =
      c₁ * solu (Fsrc g c f₁) x + c₂ * solu (Fsrc g c f₂) x)).1 (ae_restrict_of_ae key)
  have hσnull : ∀ f ∈ S, f =ᵐ[volume.restrict (c.U : Set (E n))] 0 →
      σ f =ᵐ[volume.restrict (c.U : Set (E n))] 0 := by
    intro f hf h0
    have hz : Fsrc g c f =ᵐ[μ] fun x => (0 : ℂ) * (0 : M → ℂ) x + (0 : ℂ) * (0 : M → ℂ) x := by
      have := Fsrc_ae_congr hμ c h0
      have e0 : Fsrc g c (0 : E n → ℂ) = 0 := by
        funext x; by_cases hx : x ∈ c.φ '' (c.U : Set (E n))
        · obtain ⟨y, hy, rfl⟩ := hx; rw [Fsrc_apply g c _ hy]; simp
        · exact Fsrc_of_notMem g c _ hx
      filter_upwards [this] with x hx
      rw [hx, e0]; simp
    obtain ⟨Du₀, h₀⟩ := hsolu 0 MemLp.zero
    obtain ⟨Du, h⟩ := hsolu _ (hF_mem f hf)
    have key := hLin 0 0 _ MemLp.zero MemLp.zero (hF_mem f hf) 0 0 hz _ _ _ _ _ _ h₀ h₀ h
    have := (ae_patch n M hμ c (fun x => solu (Fsrc g c f) x =
      (0 : ℂ) * solu 0 x + (0 : ℂ) * solu 0 x)).1 (ae_restrict_of_ae key)
    filter_upwards [this] with y hy
    simpa using hy
  let Φ : S →ₗ[ℂ] ((E n → ℂ) ⧸ N) :=
    { toFun := fun f => Submodule.Quotient.mk (σ f.1)
      map_add' := fun f₁ f₂ => by
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, hmemN]
        have h1 := hσlin f₁.1 f₁.2 f₂.1 f₂.2 1 1
        have e : ((f₁ + f₂ : S) : E n → ℂ) = fun y => 1 * f₁.1 y + 1 * f₂.1 y := by
          funext y; simp
        have e' : σ ((f₁ + f₂ : S) : E n → ℂ) = σ (fun y => 1 * f₁.1 y + 1 * f₂.1 y) := by
          rw [e]
        rw [e']
        filter_upwards [h1] with y hy
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, hy]
        ring
      map_smul' := fun a f => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hmemN]
        have h1 := hσlin f.1 f.2 f.1 f.2 a 0
        have e : ((a • f : S) : E n → ℂ) = fun y => a * f.1 y + 0 * f.1 y := by
          funext y; simp
        have e' : σ ((a • f : S) : E n → ℂ) = σ (fun y => a * f.1 y + 0 * f.1 y) := by
          rw [e]
        rw [e']
        filter_upwards [h1] with y hy
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hy]
        ring }
  obtain ⟨R, hR1, hR2⟩ := exists_linear_rep S N N Φ (fun s hs => by
    show Submodule.Quotient.mk (σ s.1) = 0
    rw [Submodule.Quotient.mk_eq_zero, hmemN]
    exact hσnull s.1 s.2 ((hmemN _).1 hs))
  have hR1' : ∀ f ∈ S, R f =ᵐ[volume.restrict (c.U : Set (E n))] σ f := by
    intro f hf
    have := (Submodule.Quotient.eq N).1 (hR1 ⟨f, hf⟩)
    have h2 := (hmemN _).1 this
    filter_upwards [h2] with y hy
    simpa [sub_eq_zero] using hy
  have hae : ∀ f₁ f₂ : E n → ℂ, f₁ =ᵐ[volume] f₂ →
      R f₁ =ᵐ[volume.restrict (c.U : Set (E n))] R f₂ := by
    intro f₁ f₂ h
    have h1 : f₁ - f₂ ∈ N := (hmemN _).2 (by
      filter_upwards [ae_restrict_of_ae h] with y hy
      simp [hy])
    have := (hmemN _).1 (hR2 _ h1)
    rw [map_sub] at this
    filter_upwards [this] with y hy
    simpa [sub_eq_zero] using hy
  have hbd : ∀ K ⊆ (c.U : Set (E n)), IsCompact K → ∃ C' : ℝ, ∀ f : E n → ℂ,
      MemLp f 2 volume → (∀ y, y ∉ K → f y = 0) →
        eLpNorm (R f) 2 (volume.restrict K) ≤ ENNReal.ofReal C' * eLpNorm f 2 volume := by
    intro K hKU hK
    obtain ⟨b₂, hb₂, hF⟩ := Fsrc_bound hμ c hK hKU
    obtain ⟨b₁, hb₁, hcomp⟩ := comp_bound hμ c hK hKU
    refine ⟨b₁ * |C| * b₂, fun f hf hf0 => ?_⟩
    have hsupp : Function.support f ⊆ K := fun y hy => by_contra fun hyK => hy (hf0 y hyK)
    have hfS : f ∈ S := ⟨hf, HasCompactSupport.intro hK hf0,
      (closure_minimal hsupp hK.isClosed).trans hKU⟩
    obtain ⟨Du, hW⟩ := hsolu _ (hF_mem f hfS)
    have hu := hC _ (hF_mem f hfS) _ Du hW
    have hFn := hF f hf.aestronglyMeasurable hf0
    have hae' := hR1' f hfS
    have huaesm : AEStronglyMeasurable (solu (Fsrc g c f)) μ :=
      aestronglyMeasurable_of_eLpNorm_lt_top (hu.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hF_mem f hfS).eLpNorm_lt_top))
    calc eLpNorm (R f) 2 (volume.restrict K) = eLpNorm (σ f) 2 (volume.restrict K) :=
          eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hKU hae')
      _ ≤ ENNReal.ofReal b₁ * eLpNorm (solu (Fsrc g c f)) 2 μ := hcomp _ huaesm
      _ ≤ ENNReal.ofReal b₁ * (ENNReal.ofReal C * eLpNorm (Fsrc g c f) 2 μ) := by gcongr
      _ ≤ ENNReal.ofReal b₁ * (ENNReal.ofReal |C| *
            (ENNReal.ofReal b₂ * eLpNorm f 2 volume)) := by
          gcongr
          · exact le_abs_self C
      _ = ENNReal.ofReal (b₁ * |C| * b₂) * eLpNorm f 2 volume := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ring
  have hright : ∀ f : E n → ℂ, MemLp f 2 volume → HasCompactSupport f →
      tsupport f ⊆ (c.U : Set (E n)) → ∀ φ' : E n → ℂ, ContDiff ℝ ∞ φ' → HasCompactSupport φ' →
        tsupport φ' ⊆ (c.U : Set (E n)) →
          ∫ x, R f x * (patchOp c g A q).appT φ' x = ∫ x, f x * φ' x := by
    intro f hf hfc hfs φ' hφ hφc hφs
    have hfS : f ∈ S := ⟨hf, hfc, hfs⟩
    obtain ⟨Du, hW⟩ := hsolu _ (hF_mem f hfS)
    have hvw := hG3 hμ hA hq (weakEqOn_univ hW) c (subset_univ _)
    have h2 := hvw.2 φ' hφ hφc hφs
    have hz : ∀ x ∉ (c.U : Set (E n)), (patchOp c g A q).appT φ' x = 0 := fun x hx =>
      Thm21.appT_eq_zero_of_not_mem_tsupport _ (fun h => hx (hφs h))
    have hz' : ∀ x ∉ (c.U : Set (E n)), φ' x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))
    have e1 : ∫ x, R f x * (patchOp c g A q).appT φ' x =
        ∫ x in (c.U : Set (E n)), R f x * (patchOp c g A q).appT φ' x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz x hx, mul_zero])).symm
    have e2 : ∫ x in (c.U : Set (E n)), R f x * (patchOp c g A q).appT φ' x =
        ∫ x in (c.U : Set (E n)), σ f x * (patchOp c g A q).appT φ' x :=
      integral_congr_ae ((hR1' f hfS).mono fun y hy => by simp only [hy])
    have e3 : ∫ x in (c.U : Set (E n)), σ f x * (patchOp c g A q).appT φ' x =
        ∫ x, σ f x * (patchOp c g A q).appT φ' x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz x hx, mul_zero])
    rw [e1, e2, e3]
    refine Eq.trans h2 (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    by_cases hy : y ∈ (c.U : Set (E n))
    · simp only [Fsrc_apply g c f hy]
      have : (Thm21.Jg (pullMetric g c.φ) y : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (GP.jg_pos g c hy).ne'
      field_simp
    · simp [hz' y hy]
  have hleft : ∀ u Du D2u, H2Loc c.U u Du D2u → HasCompactSupport u →
      tsupport u ⊆ (c.U : Set (E n)) →
        R ((patchOp c g A q).jet u Du D2u) =ᵐ[volume.restrict (c.U : Set (E n))] u := by
    intro u Du D2u hH hc hs
    obtain ⟨-, hJ, hJ0, hJ2⟩ := Thm21.GK0.jet_trunc hadm hH hc hs
    set ft := (patchOp c g A q).jet u ((tsupport u).indicator Du) ((tsupport u).indicator D2u)
      with hft
    have hsupp : Function.support ft ⊆ tsupport u := fun x hx => by_contra fun hn => hx (hJ0 x hn)
    have hftS : ft ∈ S := ⟨hJ2, HasCompactSupport.intro hc hJ0,
      (closure_minimal hsupp (isClosed_tsupport u)).trans hs⟩
    have h1 : (patchOp c g A q).jet u Du D2u - ft ∈ N := (hmemN _).2 (by
      filter_upwards [hJ] with y hy
      simp [hy])
    have h2 := (hmemN _).1 (hR2 _ h1)
    rw [map_sub] at h2
    obtain ⟨hFt, Dt, hWt⟩ := hconv hμ hA hq c u Du D2u hH hc hs
    obtain ⟨Du', h'⟩ := hsolu (Fsrc g c ft) hFt
    have key := hLin (Fsrc g c ft) (Fsrc g c ft) (Fsrc g c ft) hFt hFt hFt 1 0
      (by filter_upwards with x; simp) _ _ _ _ _ _ hWt h' h'
    have h3 := (ae_patch n M hμ c (fun x => solu (Fsrc g c ft) x =
      1 * patchExt c u x + 0 * solu (Fsrc g c ft) x)).1 (ae_restrict_of_ae key)
    filter_upwards [h2, hR1' ft hftS, h3, ae_restrict_mem hUm] with y e2 e3 e4 hy
    have e5 : R ((patchOp c g A q).jet u Du D2u) y = R ft y := by
      simpa [sub_eq_zero] using e2
    rw [e5, e3]
    simp only [σ]
    rw [e4, patchExt_apply c u hy]; simp
  obtain ⟨G, hG, hGR⟩ := Thm21.greenKernel_exists hn hadm R
    (fun f₁ f₂ a => by simp) hae hbd hright hleft
  refine ⟨G, hG, fun f hf hfc hfs u Du hW => ?_⟩
  have hfS : f ∈ S := ⟨hf, hfc, hfs⟩
  obtain ⟨Du', h'⟩ := hsolu (Fsrc g c f) (hF_mem f hfS)
  have key := hLin (Fsrc g c f) (Fsrc g c f) (Fsrc g c f) (hF_mem f hfS) (hF_mem f hfS)
    (hF_mem f hfS) 1 0 (by filter_upwards with x; simp) _ _ _ _ _ _ hW h' h'
  have h3 := (ae_patch n M hμ c (fun x => solu (Fsrc g c f) x =
    1 * u x + 0 * solu (Fsrc g c f) x)).1 (ae_restrict_of_ae key)
  filter_upwards [hGR f hf hfc hfs, hR1' f hfS, h3] with y e1 e2 e3
  rw [e1, e2]
  simp only [σ]
  rw [e3]; simp

/-- Step 2 without the admissibility hypothesis: conditional only on G3 and its converse. -/
theorem patch_green_exists' (hn : 2 ≤ n) (hG3 : veryWeakSol_patchStmt n M)
    (hconv : greenConverseStmt n M) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q)
    (hsolv : ∀ F : M → ℂ, MemLp F 2 μ → ∃ u Du, WeakDirichlet g μ A q u Du F)
    (c : CoordPatch n M) :
    ∃ G : Thm21.P n → ℂ, Thm21.GreenKernel (patchOp c g A q) c.U G ∧
      ∀ f : E n → ℂ, MemLp f 2 volume → HasCompactSupport f →
        tsupport f ⊆ (c.U : Set (E n)) → ∀ u Du, WeakDirichlet g μ A q u Du (Fsrc g c f) →
          Thm21.kernelOp (c.U : Set (E n)) G f =ᵐ[volume.restrict (c.U : Set (E n))]
            fun y => u (c.φ y) :=
  patch_green_exists hn hG3 hconv hμ hA hq hinj hsolv c (patchOp_admissible hμ c hA hq)

end

end LocalCalderon.Global.G11
