module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.H10Assembly
public import Proof.LocalCalderon.GlobalCapPotentialCompact
import Proof.LocalCalderon.H10Inject
public import Proof.LocalCalderon.GlobalCapPotentialRank
import Proof.LocalCalderon.GlobalPatchG5
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Proof.LocalCalderon.GlobalPatchTopology
import Proof.LocalCalderon.GlobalG11Interior
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GreenBdRepresentative
import Proof.LocalCalderon.H10Compact
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.CapPotential
set_option linter.unusedSectionVars false
open Set MeasureTheory Filter FinAtlas
open scoped ContDiff Manifold Topology ENNReal NNReal ComplexConjugate InnerProductSpace Matrix.Norms.Elementwise

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {g : Metric (m + 1) M} {μ : Measure M} [IsFiniteMeasure μ]
  {𝒜 : FinAtlas (m + 1) M} {A : Form (m + 1) M} {q : M → ℂ}

theorem continuous_memLp_top {φ : M → ℝ} (hφ : Continuous φ) :
    MemLp (fun x => (φ x : ℂ)) ⊤ μ := by
  have h : Continuous (fun x => (φ x : ℂ)) := Complex.continuous_ofReal.comp hφ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact memLp_top_of_bound h.aestronglyMeasurable C (Eventually.of_forall fun x => hC x (mem_univ x))

/-- The difference of the forms at `q + φ` and `q` is the value-only potential pairing. -/
theorem form_perturbation {φ : M → ℝ} {Λ Λ' Λ₁ Q Q' Q₁ : ℝ}
    (h : 𝒜.Coeffs g μ A q Λ Q)
    (h' : 𝒜.Coeffs g μ A (fun x => q x + (φ x : ℂ)) Λ' Q')
    (t : ℝ)
    (ht : 𝒜.Coeffs g μ A (fun x => q x + (t : ℂ) * φ x) Λ₁ Q₁)
    (a b : 𝒜.H μ) :
    ht.BH a b = h.BH a b + (t : ℂ) * ((bilinearDifference h'.BH h.BH) a b) := by
  change ht.BH a b = h.BH a b + (t : ℂ) * (h'.BH a b - h.BH a b)
  simp only [Coeffs.BH_apply]
  have hi : Integrable (fun x => (t : ℂ) *
      (𝒜.Epw g A (fun y => q y + (φ y : ℂ)) x (a.1 x) (b.1 x) -
        𝒜.Epw g A q x (a.1 x) (b.1 x))) μ :=
    ((h'.integrable_Epw a.1 b.1).sub (h.integrable_Epw a.1 b.1)).const_mul _
  rw [← integral_sub (h'.integrable_Epw a.1 b.1) (h.integrable_Epw a.1 b.1),
    ← integral_const_mul, ← integral_add (h.integrable_Epw a.1 b.1) hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [Epw]; ring

/-- A nondegenerate cap pairing yields injectivity of the perturbed Dirichlet realization. -/
theorem small_dirichlet_perturbation (hμ : MetricVolume g μ)
    {Λ Λ' Q Q' : ℝ} (h : 𝒜.Coeffs g μ A q Λ Q)
    {φ : M → ℝ} (hφ : Continuous φ)
    (h' : 𝒜.Coeffs g μ A (fun x => q x + (φ x : ℂ)) Λ' Q')
    (hp : ∀ a, (∀ b, h.BH a b = 0) →
      (∀ b, (∀ z, h.BH z b = 0) → (bilinearDifference h'.BH h.BH) a b = 0) → a = 0) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 < t → t < ε →
      DirichletInjective g μ A (fun x => q x + (t : ℂ) * φ x) := by
  have hg : ∀ x i j, |𝒜.Gm g x i j| ≤ Λ := fun x i j => (h.hΛ x i j).2.1
  have hk := 𝒜.isCompactOperator_KH hμ (manifoldRellich g hμ) hg
  have hG : ∀ z : 𝒜.H μ, cG (m := m) Λ * ‖z‖ ^ 2 ≤
      (h.BH z (𝒜.σ μ z)).re + CG (m := m) Λ Q * ‖KH 𝒜 μ z‖ ^ 2 := fun z =>
    h.garding (z : Lp (Jet (m + 1)) 2 μ)
  obtain ⟨ε, hε, helim⟩ :=
    small_bilinear_perturbation (𝒜.σ μ) (𝒜.σ_σ μ) h.BH (bilinearDifference h'.BH h.BH)
      (KH 𝒜 μ) hk h.cG_pos hG hp
  refine ⟨ε, hε, fun t ht htε u Du hu => ?_⟩
  have hq : MemLp q ⊤ μ := memLp_top_of_bound h.hq Q h.hQ
  have hqt : MemLp (fun x => q x + (t : ℂ) * φ x) ⊤ μ :=
    hq.add ((continuous_memLp_top hφ).const_smul (t : ℂ))
  obtain ⟨Λt, hct⟩ := 𝒜.exists_coeffs g h.hA hqt
  obtain ⟨a, ha, hae⟩ := 𝒜.exists_mem_H_of_density hμ (fun x i j => (h.hΛ x i j).1)
    (SmoothDens.smoothDensity g hμ) hu.1
  let j : 𝒜.H μ := ⟨a, ha⟩
  have hj : ∀ b, hct.BH j b = 0 := by
    have he := H_ext 𝒜 μ (hct.BH j).continuous ((continuous_const : Continuous (fun _ : 𝒜.H μ => (0 : ℂ)))) fun v => by
      rw [Coeffs.BH_apply, ← greenPair_of_ae j hae v, hu.2 v v.2.1 v.2.2]
      simp
    exact congrFun he
  have hz : j = 0 := helim t ht htε j fun b => (form_perturbation h h' t hct j b).symm.trans (hj b)
  have ha0 : a = 0 := congrArg Subtype.val hz
  filter_upwards [hae, Lp.coeFn_zero (Jet (m + 1)) 2 μ] with x hx hx0
  rw [ha0, hx0] at hx
  exact (congrArg (fun z : Jet (m + 1) => z none) hx).symm


/-- Real smooth test potentials whose topological support lies in the cap. -/
def capTests (S : Set M) : Submodule ℝ (M → ℝ) where
  carrier := {p | ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ p ∧ tsupport p ⊆ S}
  zero_mem' := ⟨contMDiff_const, by simp⟩
  add_mem' hp hq := ⟨hp.1.add hq.1, (tsupport_add _ _).trans (union_subset hp.2 hq.2)⟩
  smul_mem' t p hp := ⟨contMDiff_const.mul hp.1, fun x hx => hp.2
    ((tsupport_smul_subset_right (fun _ : M => t) p) hx)⟩

theorem value_pair_integrable {q : M → ℂ} {Λ Q : ℝ} (h : 𝒜.Coeffs g μ A q Λ Q)
    {φ : M → ℝ} (hφ : Continuous φ) (a b : 𝒜.H μ) :
    Integrable (fun x => (φ x : ℂ) * uOf a.1 x * uOf b.1 x) μ := by
  have hq : MemLp q ⊤ μ := memLp_top_of_bound h.hq Q h.hQ
  have hq' : MemLp (fun x => q x + (φ x : ℂ)) ⊤ μ := hq.add (continuous_memLp_top hφ)
  obtain ⟨Λ', h'⟩ := 𝒜.exists_coeffs g h.hA hq'
  refine ((h'.integrable_Epw a.1 b.1).sub (h.integrable_Epw a.1 b.1)).congr ?_
  exact Eventually.of_forall fun x => by simp only [Pi.sub_apply, Epw, uOf]; ring

theorem bilinearDifference_eq_pairing {q : M → ℂ} {Λ Λ' Q Q' : ℝ}
    (h : 𝒜.Coeffs g μ A q Λ Q) {φ : M → ℝ}
    (h' : 𝒜.Coeffs g μ A (fun x => q x + (φ x : ℂ)) Λ' Q')
    (a b : 𝒜.H μ) :
    bilinearDifference h'.BH h.BH a b = ∫ x, (φ x : ℂ) * uOf a.1 x * uOf b.1 x ∂μ := by
  rw [bilinearDifference_apply, Coeffs.BH_apply, Coeffs.BH_apply,
    ← integral_sub (h'.integrable_Epw a.1 b.1) (h.integrable_Epw a.1 b.1)]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Epw, uOf]; ring)

/-- Matrix of potential pairings between the two fixed bases, linear over real potentials. -/
def pairingMatrix {q : M → ℂ} {Λ Q : ℝ} (h : 𝒜.Coeffs g μ A q Λ Q)
    {S : Set M} {k : ℕ} (e f : Fin k → 𝒜.H μ) :
    capTests (m := m) S →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ where
  toFun φ := Matrix.of fun i j => ∫ x, (φ.1 x : ℂ) * uOf (e i).1 x * uOf (f j).1 x ∂μ
  map_add' φ ψ := by
    have hφ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ φ.1 := (show _ ∧ _ from φ.2).1
    have hψ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ ψ.1 := (show _ ∧ _ from ψ.2).1
    ext i j
    change ∫ x, ((φ.1 x + ψ.1 x : ℝ) : ℂ) * uOf (e i).1 x * uOf (f j).1 x ∂μ =
      (∫ x, (φ.1 x : ℂ) * uOf (e i).1 x * uOf (f j).1 x ∂μ) +
        (∫ x, (ψ.1 x : ℂ) * uOf (e i).1 x * uOf (f j).1 x ∂μ)
    rw [← integral_add (value_pair_integrable h hφ.continuous (e i) (f j))
      (value_pair_integrable h hψ.continuous (e i) (f j))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by push_cast; ring
  map_smul' t φ := by
    ext i j
    change ∫ x, ((t * φ.1 x : ℝ) : ℂ) * uOf (e i).1 x * uOf (f j).1 x ∂μ =
      t • (∫ x, (φ.1 x : ℂ) * uOf (e i).1 x * uOf (f j).1 x ∂μ)
    rw [Complex.real_smul, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by push_cast; ring


/-- A nonsingular basis pairing detects every element of the forward null space. -/
theorem pairingMatrix_detects {Λ Q : ℝ} (h : 𝒜.Coeffs g μ A q Λ Q)
    {S : Set M} {k : ℕ} {e f : Fin k → 𝒜.H μ}
    (he : ∀ u, (∀ v, h.BH u v = 0) → ∃ c : Fin k → ℂ, u = ∑ i, c i • e i)
    (hf : ∀ j x, h.BH x (f j) = 0)
    (φ : capTests (m := m) S) (hd : (pairingMatrix h e f φ).det ≠ 0)
    {Λ' Q' : ℝ} (h' : 𝒜.Coeffs g μ A (fun x => q x + (φ.1 x : ℂ)) Λ' Q') :
    ∀ u, (∀ v, h.BH u v = 0) →
      (∀ w, (∀ x, h.BH x w = 0) → bilinearDifference h'.BH h.BH u w = 0) → u = 0 := by
  classical
  intro u hu hp
  obtain ⟨c, rfl⟩ := he u hu
  have hh : Matrix.vecMul c (pairingMatrix h e f φ) = 0 := by
    funext j
    have hi := hp (f j) (hf j)
    rw [map_sum] at hi
    change (∑ i, bilinearDifference h'.BH h.BH (c i • e i)) (f j) = 0 at hi
    have ha : ∀ i : Fin k, pairingMatrix h e f φ i j =
        bilinearDifference h'.BH h.BH (e i) (f j) :=
      fun i => (bilinearDifference_eq_pairing h h' _ _).symm
    rw [Matrix.vecMul_apply, dotProduct]
    simpa [Matrix.col, ha, smul_eq_mul] using hi
  have hc : c = 0 := Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
    (hh.trans (Matrix.zero_vecMul _).symm)
  simp [hc]

omit [IsFiniteMeasure μ] in
/-- E1 follows from the individual nonsingular matrix construction for each
operator. The determinant polynomials and small scales are handled jointly. -/
theorem exists_capPotential_of_pairing_matrices
    (hμ : MetricVolume g μ)
    {A₁ A₂ : Form (m + 1) M} {q₁ q₂ : M → ℂ}
    (h₁ : SmoothForm A₁) (h₂ : SmoothForm A₂) (hq₁ : MemLp q₁ ⊤ μ) (hq₂ : MemLp q₂ ⊤ μ)
    {S : Set M}
    (hmat : ∀ [IsFiniteMeasure μ], ∀ {A q Λ Q} (h : (𝒜 : FinAtlas (m + 1) M).Coeffs g μ A q Λ Q)
      {k : ℕ} (e f : Fin k → 𝒜.H μ),
      (∀ i v, h.BH (e i) v = 0) → LinearIndependent ℂ e →
      (∀ i u, h.BH u (f i) = 0) → LinearIndependent ℂ f →
      ∃ φ : capTests (m := m) S, (pairingMatrix h e f φ).det ≠ 0) :
    ∃ η : M → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ η ∧ tsupport η ⊆ S ∧
      DirichletInjective g μ A₁ (fun x => q₁ x + η x) ∧
      DirichletInjective g μ A₂ (fun x => q₂ x + η x) := by
  let : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨Λ₁, c₁⟩ := 𝒜.exists_coeffs g h₁ hq₁
  obtain ⟨Λ₂, c₂⟩ := 𝒜.exists_coeffs g h₂ hq₂
  have bases {A q Λ Q} (h : 𝒜.Coeffs g μ A q Λ Q) :=
    bilinear_fredholm_alternative (𝒜.σ μ) (𝒜.σ_σ μ) h.BH (KH 𝒜 μ)
      (𝒜.isCompactOperator_KH hμ (manifoldRellich g hμ) (fun x i j => (h.hΛ x i j).2.1))
      h.cG_pos h.CG_nonneg (fun z => h.garding (z : Lp (Jet (m + 1)) 2 μ))
  obtain ⟨k, e, f, hej, he, he', hfj, hf, _, _⟩ := bases c₁
  obtain ⟨l, v, w, hvj, hv, hv', hwj, hw, _, _⟩ := bases c₂
  obtain ⟨a, ha⟩ := hmat c₁ e f hej he hfj hf
  obtain ⟨b, hb⟩ := hmat c₂ v w hvj hv hwj hw
  obtain ⟨t, ht₁, ht₂⟩ := common_nonsingular (pairingMatrix c₁ e f) (pairingMatrix c₂ v w) a b ha hb
  let φ := a + t • (b - a)
  have hφ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ φ.1 ∧ tsupport φ.1 ⊆ S := φ.2
  have hφp : MemLp (fun x => (φ.1 x : ℂ)) ⊤ μ := continuous_memLp_top hφ.1.continuous
  have hq₁' : MemLp (fun x => q₁ x + (φ.1 x : ℂ)) ⊤ μ := hq₁.add hφp
  have hq₂' : MemLp (fun x => q₂ x + (φ.1 x : ℂ)) ⊤ μ := hq₂.add hφp
  obtain ⟨_, c₁'⟩ := 𝒜.exists_coeffs g h₁ hq₁'
  obtain ⟨_, c₂'⟩ := 𝒜.exists_coeffs g h₂ hq₂'
  obtain ⟨ε₁, hε₁, hi₁⟩ := small_dirichlet_perturbation hμ c₁ hφ.1.continuous c₁'
    (pairingMatrix_detects c₁ he' hfj φ ht₁ c₁')
  obtain ⟨ε₂, hε₂, hi₂⟩ := small_dirichlet_perturbation hμ c₂ hφ.1.continuous c₂'
    (pairingMatrix_detects c₂ hv' hwj φ ht₂ c₂')
  let ε := min ε₁ ε₂ / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε' : ε < min ε₁ ε₂ := by dsimp [ε]; linarith [lt_min hε₁ hε₂]
  refine ⟨fun x => ε * φ.1 x, contMDiff_const.mul hφ.1,
    (tsupport_mul_subset_right (f := fun _ => ε)).trans hφ.2, ?_, ?_⟩
  · simpa only [Complex.ofReal_mul] using hi₁ ε hε (hε'.trans_le (min_le_left ..))
  · simpa only [Complex.ofReal_mul] using hi₂ ε hε (hε'.trans_le (min_le_right ..))


section LocalRepresentatives
variable [ConnectedSpace M]

theorem weakEqOn_mono {q : M → ℂ} {u F : M → ℂ} {Du : Form (m + 1) M}
    {V W : Set M} (h : WeakEqOn g μ A q W u Du F) (hsub : V ⊆ W) :
    WeakEqOn g μ A q V u Du F := by
  refine ⟨fun p => ?_, fun v hv hs => h.2 v hv (hs.trans (inter_subset_inter_left _ hsub))⟩
  have hP := h.1 p
  have hinc : (extChartAt (𝓡∂ (m + 1)) p).target ∩
      (extChartAt (𝓡∂ (m + 1)) p).symm ⁻¹' V ⊆
      (extChartAt (𝓡∂ (m + 1)) p).target ∩
      (extChartAt (𝓡∂ (m + 1)) p).symm ⁻¹' W :=
    inter_subset_inter_right _ (preimage_mono hsub)
  refine ⟨fun K hK hc => hP.1 K (hK.trans hinc) hc, fun i => ?_⟩
  exact ⟨fun K hK hc => (hP.2 i).1 K (hK.trans hinc) hc, (hP.2 i).2.mono (interior_mono hinc)⟩

theorem dirichlet_ucp (hμ : MetricVolume g μ) (hA : SmoothForm A) (hq : MemLp q ⊤ μ)
    {u : M → ℂ} {Du : Form (m + 1) M} (hu : WeakDirichlet g μ A q u Du 0)
    {W : Set M} (hW : IsOpen W) (hne : W.Nonempty) (hWi : W ⊆ (𝓡∂ (m + 1)).interior M)
    (huW : u =ᵐ[μ.restrict W] 0) : u =ᵐ[μ] 0 := by
  let J := 𝓡∂ (m + 1)
  have ho : IsOpen (J.interior M) := J.isOpen_interior (n := ∞) (by simp)
  have hz := ucp_interior (n := m + 1) (M := M) hμ hA hq ho
    (isConnected_interior (m + 1) M) Subset.rfl
    (weakEqOn_mono (G11.weakEqOn_univ hu) (subset_univ _)) hW hne hWi huW
  have hAE : ∀ᵐ x ∂μ, x ∈ J.interior M := by
    simp only [← J.compl_boundary]
    exact (measure_eq_zero_iff_ae_notMem (μ := μ)).1 (G2.boundary_null hμ)
  filter_upwards [(ae_restrict_iff' ho.measurableSet).1 hz, hAE] with x hx he
  exact hx he

theorem patch_continuous_representative (hn : 2 ≤ m + 1) (hμ : MetricVolume g μ)
    (hA : SmoothForm A) (hq : MemLp q ⊤ μ) (c : CoordPatch (m + 1) M)
    {u : M → ℂ} {Du : Form (m + 1) M} (hu : WeakDirichlet g μ A q u Du 0) :
    ∃ v : M → ℂ, ContinuousOn v (c.φ '' (c.U : Set (E (m + 1)))) ∧
      u =ᵐ[μ.restrict (c.φ '' (c.U : Set (E (m + 1))))] v := by
  let p : ℝ≥0 := (m + 2 : ℕ)
  have hp : 2 ≤ p := by dsimp [p]; exact_mod_cast (show 2 ≤ m + 2 by omega)
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast ((by norm_num : (1 : ℝ≥0) ≤ 2).trans hp)⟩
  have hnp : ((m + 1 : ℕ) : ℝ≥0∞) < p := by dsimp [p]; exact_mod_cast Nat.lt_succ_self (m + 1)
  obtain ⟨hc, hae⟩ := Thm21.GB.prep_contDiffOn hn (G11.patchOp_admissible hμ c hA hq)
    (G11.patch_eq_zero_of_source_zero hμ hA hq c hu (EventuallyEq.rfl))
    (fun _ _ _ => MemLp.zero) (W := c.U) Subset.rfl hp hnp (fun _ _ _ => MemLp.zero)
  refine ⟨Thm21.GK0.prep (u ∘ c.φ) ∘ c.ψ, hc.continuousOn.comp c.inv_smooth.continuousOn ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rwa [c.left_inv y hy]
  · apply (ae_patch (m + 1) M hμ c _).2
    filter_upwards [hae, ae_restrict_mem c.U.isOpen.measurableSet] with y hy hym
    simpa [Function.comp_def, c.left_inv y hym] using hy


/-- Unique continuation forces the basis evaluation vectors on every open subset
of a patch to span their whole coordinate space. -/
theorem kernel_evaluations_span (hμ : MetricVolume g μ) (hA : SmoothForm A)
    (hq : MemLp q ⊤ μ) {Λ : ℝ} (hg : ∀ x i j, |𝒜.Gm g x i j| ≤ Λ)
    {k : ℕ} (e : Fin k → 𝒜.H μ) (he : LinearIndependent ℂ e)
    (hnull : ∀ a : Fin k → ℂ, ∃ Du, WeakDirichlet g μ A q
      (uOf (∑ i, a i • e i : 𝒜.H μ).1) Du 0)
    {P : Set M} (hP : IsOpen P) (hPi : P ⊆ (𝓡∂ (m + 1)).interior M)
    (v : Fin k → M → ℂ) (hv : ∀ i, uOf (e i).1 =ᵐ[μ.restrict P] v i)
    (W : Set P) (hW : IsOpen W) (hne : W.Nonempty) :
    Submodule.span ℂ ((fun x : P => fun i => v i x) '' W) = ⊤ := by
  classical
  by_contra hspan
  obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hspan)
  let c : Fin k → ℂ := fun i => L ((Pi.basisFun ℂ (Fin k)) i)
  have hc (x : Fin k → ℂ) : L x = ∑ i, c i * x i := by
    conv_lhs => rw [← (Pi.basisFun ℂ (Fin k)).sum_repr x]
    simp [Pi.basisFun_repr, c, mul_comm, smul_eq_mul]
  let W' : Set M := Subtype.val '' W
  have hW' : IsOpen W' := hP.isOpenMap_subtypeVal _ hW
  have hWP : W' ⊆ P := fun _ ⟨x, _, hx⟩ => hx ▸ x.2
  have hz : (fun x => ∑ i, c i * v i x) =ᵐ[μ.restrict W'] 0 :=
    ae_restrict_of_forall_mem hW'.measurableSet (fun y hy => by
      obtain ⟨x, hx, hxy⟩ := hy
      subst y
      change (∑ i, c i * v i x) = 0
      rw [← hc (fun i => v i x)]
      exact LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨x, hx, rfl⟩)))
  have ha := ae_restrict_of_ae_restrict_of_subset hWP (ae_all_iff.2 hv)
  have hsum : uOf (∑ i, c i • e i : 𝒜.H μ).1 =ᵐ[μ.restrict W'] 0 := by
    filter_upwards [ae_restrict_of_ae (uOf_sum c e), ha, hz] with x hx hxv hxz
    simpa [hxv, hxz] using hx
  obtain ⟨Du, hDu⟩ := hnull c
  have hvanish := dirichlet_ucp hμ hA hq hDu hW' (hne.image _) (hWP.trans hPi) hsum
  have hcz := 𝒜.eq_zero_of_mem_H hμ hg (∑ i, c i • e i : 𝒜.H μ).2 hvanish
  have hcz' : (∑ i, c i • e i : 𝒜.H μ) = 0 := Subtype.ext hcz
  have hzC := Fintype.linearIndependent_iff.mp he c hcz'
  apply hL
  ext x
  simp [hc, hzC]


theorem exists_normalized_bump (hμ : MetricVolume g μ) {p : M} {W : Set M}
    (hW : IsOpen W) (hp : p ∈ W) :
    ∃ φ : capTests (m := m) W, 0 ≤ φ.1 ∧ Integrable φ.1 μ ∧ ∫ x, φ.1 x ∂μ = 1 := by
  obtain ⟨χ, hχs, hχ1, hχc, hχW, hχI⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset (𝓡∂ (m + 1))
      hW (singleton_subset_iff.mpr hp)
  have hc : Integrable χ μ := hχs.continuous.integrable_of_hasCompactSupport hχc
  have hz : 0 < ∫ x, χ x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hχI x).1) hc).mpr
    have h1 : χ p = 1 := by
      have he : ∀ᶠ (x : M) in 𝓝 p, χ x = 1 := by simpa only [nhdsSet_singleton] using hχ1
      exact Filter.EventuallyEq.eq_of_nhds (g := fun _ : M => (1 : ℝ)) he
    have hpos : IsOpen {x | 0 < χ x} := isOpen_lt continuous_const hχs.continuous
    refine (hμ.pos_of_isOpen hpos ⟨p, by simp [h1]⟩).trans_le (measure_mono ?_)
    exact fun x hx => (show 0 < χ x from hx).ne'
  let a : ℝ := (∫ x, χ x ∂μ)⁻¹
  have ha : 0 < a := inv_pos.mpr hz
  let φ : capTests (m := m) W := a • (⟨χ, hχs, hχW⟩ : capTests (m := m) W)
  refine ⟨φ, fun x => mul_nonneg ha.le (hχI x).1, hc.const_mul a, ?_⟩
  change (∫ x, a * χ x ∂μ) = 1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hz.ne'

/-- Approximating a point mass by normalized real bumps gives an evaluation
outer product in the closed finite-dimensional range of the pairing map. -/
theorem evaluation_in_pairing_range (hμ : MetricVolume g μ)
    {Λ Q : ℝ} (h : 𝒜.Coeffs g μ A q Λ Q)
    {k : ℕ} {e f : Fin k → 𝒜.H μ} {P S : Set M} (hP : IsOpen P) (hPS : P ⊆ S)
    (u v : Fin k → M → ℂ)
    (hu : ∀ i, ContinuousOn (u i) P) (hv : ∀ j, ContinuousOn (v j) P)
    (heu : ∀ i, uOf (e i).1 =ᵐ[μ.restrict P] u i)
    (hfv : ∀ j, uOf (f j).1 =ᵐ[μ.restrict P] v j)
    (p : P) :
    Matrix.of (fun i j => u i p * v j p) ∈ (pairingMatrix (S := S) h e f).range := by
  classical
  let L := pairingMatrix (S := S) h e f
  let B : P → Matrix (Fin k) (Fin k) ℂ := fun y => Matrix.of fun i j => u i y * v j y
  have hcB : Continuous B := by
    change Continuous (fun y : P => fun i j => u i y * v j y)
    exact continuous_pi fun i => continuous_pi fun j => (hu i).domRestrict.mul (hv j).domRestrict
  have hclosed : IsClosed (L.range : Set (Matrix (Fin k) (Fin k) ℂ)) :=
    L.range.isClosed_of_finiteDimensional
  suffices hcl : B p ∈ closure (L.range : Set (Matrix (Fin k) (Fin k) ℂ)) by
    rwa [hclosed.closure_eq] at hcl
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let U : Set P := {y | dist (B p) (B y) < δ}
  have hU : IsOpen U := isOpen_lt (continuous_const.dist hcB) continuous_const
  have hpU : p ∈ U := by change dist (B p) (B p) < δ; simpa
  let W : Set M := Subtype.val '' U
  have hW : IsOpen W := hP.isOpenMap_subtypeVal _ hU
  have hWP : W ⊆ P := fun _ ⟨y, _, hy⟩ => hy ▸ y.2
  obtain ⟨φ₀, hn, hi, hone⟩ := exists_normalized_bump hμ hW (show p.1 ∈ W from ⟨p, hpU, rfl⟩)
  have hφ₀ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ φ₀.1 ∧ tsupport φ₀.1 ⊆ W := φ₀.2
  let φ : capTests (m := m) S := ⟨φ₀.1, hφ₀.1, hφ₀.2.trans (hWP.trans hPS)⟩
  refine ⟨L φ, ⟨φ, rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev, Matrix.norm_def]
  suffices hm : ‖fun i j => (L φ - B p) i j‖ ≤ δ from hm.trans_lt (by dsimp [δ]; linarith)
  apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
  intro j
  let F : M → ℂ := fun x => (φ₀.1 x : ℂ) * uOf (e i).1 x * uOf (f j).1 x
  let C := B p i j
  have hF : Integrable F μ := value_pair_integrable h hφ₀.1.continuous _ _
  have hC : Integrable (fun x => (φ₀.1 x : ℂ) * C) μ := (Complex.ofRealCLM.integrable_comp hi).mul_const _
  have hCI : (∫ x, (φ₀.1 x : ℂ) * C ∂μ) = C := by
    rw [integral_mul_const, integral_complex_ofReal, hone, Complex.ofReal_one, one_mul]
  change ‖(∫ x, F x ∂μ) - C‖ ≤ δ
  rw [← hCI, ← integral_sub hF hC]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, φ₀.1 x * δ ∂μ := by
      apply integral_mono_ae (hF.sub hC).norm (hi.mul_const _)
      have hue := (ae_restrict_iff' hP.measurableSet).mp (heu i)
      have hve := (ae_restrict_iff' hP.measurableSet).mp (hfv j)
      filter_upwards [hue, hve] with x hux hvx
      by_cases hx : x ∈ W
      · obtain ⟨y, hy, hyx⟩ := hx
        subst x
        change dist (B p) (B y) < δ at hy
        have hb : ‖u i y * v j y - C‖ ≤ δ := by
          rw [dist_eq_norm, norm_sub_rev, Matrix.norm_def] at hy
          exact ((norm_le_pi_norm (fun j => (B y - B p) i j) j).trans
            (norm_le_pi_norm (fun i j => (B y - B p) i j) i)).trans hy.le
        dsimp [F]
        rw [hux y.2, hvx y.2, mul_assoc, ← mul_sub, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hn y)]
        exact mul_le_mul_of_nonneg_left hb (hn y)
      · have hz : φ₀.1 x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hφ₀.2 h)
        simp [F, hz]
    _ = δ := by rw [integral_mul_const, hone, one_mul]


/-- The manuscript's single-operator rank argument on a patch inside the cap. -/
theorem exists_pairing_matrix (hn : 2 ≤ m + 1) (hμ : MetricVolume g μ)
    {Λ Q : ℝ} (h : 𝒜.Coeffs g μ A q Λ Q)
    {S : Set M} (hS : IsOpen S) (hne : S.Nonempty) (hSi : S ⊆ (𝓡∂ (m + 1)).interior M)
    {k : ℕ} (e f : Fin k → 𝒜.H μ)
    (he₀ : ∀ i v, h.BH (e i) v = 0) (he : LinearIndependent ℂ e)
    (hf₀ : ∀ i u, h.BH u (f i) = 0) (hf : LinearIndependent ℂ f) :
    ∃ φ : capTests (m := m) S, (pairingMatrix h e f φ).det ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ := hne
  obtain ⟨c, -, -, hcS⟩ := GP.exists_patch (hSi hp) hS hp
  let P : Set M := c.φ '' (c.U : Set (E (m + 1)))
  let : Nonempty P := ⟨⟨c.φ 0, ⟨0, c.zero_mem, rfl⟩⟩⟩
  have hg : ∀ x i j, |𝒜.Gm g x i j| ≤ Λ := fun x i j => (h.hΛ x i j).2.1
  have hq : MemLp q ⊤ μ := memLp_top_of_bound h.hq Q h.hQ
  have hAm : SmoothForm (-A) := fun p i => (h.hA p i).neg
  have hleft (a : 𝒜.H μ) (ha : ∀ b, h.BH a b = 0) :
      WeakDirichlet g μ A q (uOf a.1) (𝒜.DuOf a.1) 0 := by
    refine ⟨𝒜.h1Zero_of_mem_H hμ hg a.2, fun b hb hbs => ?_⟩
    rw [← h.BH_ι a ⟨b, hb, hbs⟩, ha]
    simp
  have hright (b : 𝒜.H μ) (hb : ∀ a, h.BH a b = 0) :
      WeakDirichlet g μ (-A) q (uOf b.1) (𝒜.DuOf b.1) 0 := by
    refine ⟨𝒜.h1Zero_of_mem_H hμ hg b.2, fun a ha has => ?_⟩
    rw [greenPair_neg_H b ⟨a, ha, has⟩]
    have hz := hb (⟨𝒜.ι μ ⟨a, ha, has⟩, 𝒜.ι_mem_H μ _⟩ : 𝒜.H μ)
    rw [Coeffs.BH_apply] at hz
    simpa using hz
  choose u hu heu using fun i => patch_continuous_representative hn hμ h.hA hq c (hleft (e i) (he₀ i))
  choose v hv hfv using fun j => patch_continuous_representative hn hμ hAm hq c (hright (f j) (hf₀ j))
  let F : P → Fin k → ℂ := fun x i => u i x
  let G : P → Fin k → ℂ := fun x j => v j x
  have hFe : Continuous F := continuous_pi fun i => (hu i).domRestrict
  have hls : ∀ a : Fin k → ℂ, ∃ Du, WeakDirichlet g μ A q
      (uOf (∑ i, a i • e i : 𝒜.H μ).1) Du 0 := by
    intro a
    refine ⟨_, hleft _ fun b => ?_⟩
    rw [map_sum]
    simp [he₀]
  have hrs : ∀ a : Fin k → ℂ, ∃ Du, WeakDirichlet g μ (-A) q
      (uOf (∑ i, a i • f i : 𝒜.H μ).1) Du 0 := by
    intro a
    refine ⟨_, hright _ fun b => ?_⟩
    rw [map_sum]
    simp [hf₀]
  obtain ⟨x, hFx, hGx⟩ := simultaneous_nonsingular_evaluations F G hFe
    (kernel_evaluations_span hμ h.hA hq hg e he hls c.isOpen_image c.image_interior u heu)
    (kernel_evaluations_span hμ hAm hq hg f hf hrs c.isOpen_image c.image_interior v hfv)
  let L := pairingMatrix (S := S) h e f
  have hcol (l : Fin k) : Matrix.of (fun i j => u i (x l) * v j (x l)) ∈ L.range :=
    evaluation_in_pairing_range hμ h c.isOpen_image hcS u v hu hv heu hfv (x l)
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun l i => F (x l) i
  let E' : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun l j => G (x l) j
  have hsum : D.transpose * E' ∈ L.range := by
    have hsum' := Submodule.sum_mem L.range (t := Finset.univ) fun l _ => hcol l
    convert hsum' using 1
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply, D, E', F, G]
  obtain ⟨φ, hφ⟩ := hsum
  refine ⟨φ, ?_⟩
  change (L φ).det ≠ 0
  rw [hφ, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hFx hGx

end LocalRepresentatives

variable (n : ℕ) [NeZero n] (N : Type*) [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N]

/-- A common real cap potential gives injective Dirichlet realizations for both operators. -/
theorem exists_capPotential : exists_capPotentialStmt n N := by
  intro _ _ _ _ _ _ hn g μ hμ A₁ A₂ h₁ h₂ q₁ q₂ hq₁ hq₂ S hS hne hSi
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := N)
  refine exists_capPotential_of_pairing_matrices (𝒜 := 𝒜) hμ h₁ h₂ hq₁ hq₂ ?_
  intro _ A q Λ Q h k e f he₀ he hf₀ hf
  exact exists_pairing_matrix hn hμ h hS hne hSi e f he₀ he hf₀ hf

end LocalCalderon.Global.CapPotential

#print axioms LocalCalderon.Global.CapPotential.exists_capPotential
