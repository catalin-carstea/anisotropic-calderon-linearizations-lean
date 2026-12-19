module

public import Proof.LocalCalderon.H10Measure
public import Proof.LocalCalderon.WeakGreenData
import Mathlib

/-! # The jet space of `H¹₀(M; ℂ)`

Jets `(u, Du(f₁), …, Du(fₙ))` in the chart frame of a measurably selected chart of a finite
atlas, the smooth zero-trace test functions, and the closure `H` of their jets in
`L²(M; ℂ^{1+n})`. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

/-- Jets: a value and `n` frame derivatives. -/
abbrev Jet (n : ℕ) := EuclideanSpace ℂ (Option (Fin n))

theorem norm_sq_jet {n : ℕ} (c : Jet n) :
    ‖c‖ ^ 2 = ‖c none‖ ^ 2 + ∑ j : Fin n, ‖c (some j)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]

section General

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)

/-- The jet of `(u, Du)` at `x` in the chart frame of `p`. -/
def jetAt (p : M) (u : M → ℂ) (Du : Form n M) (x : M) : Jet n :=
  WithLp.toLp 2 (fun o : Option (Fin n) => o.elim (u x) (fun j => Du x (fr p x j)))

@[simp] theorem jetAt_none (p : M) (u : M → ℂ) (Du : Form n M) (x : M) :
    jetAt p u Du x none = u x := rfl

@[simp] theorem jetAt_some (p : M) (u : M → ℂ) (Du : Form n M) (x : M) (j : Fin n) :
    jetAt p u Du x (some j) = Du x (fr p x j) := rfl

/-- The differential of a function, as a form. -/
def dform (v : M → ℂ) : Form n M := fun x => by exact mfderiv J 𝓘(ℝ, ℂ) v x

theorem dform_add {v w : M → ℂ} (hv : ContMDiff J 𝓘(ℝ, ℂ) ∞ v)
    (hw : ContMDiff J 𝓘(ℝ, ℂ) ∞ w) (x : M) :
    dform (n := n) (v + w) x = dform v x + dform w x := by
  unfold dform
  exact mfderiv_add (hv.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp))

theorem dform_const_mul {v : M → ℂ} (hv : ContMDiff J 𝓘(ℝ, ℂ) ∞ v) (c : ℂ) (x : M)
    (w : T x) : dform (fun y => c * v y) x w = c * dform v x w := by
  unfold dform
  have h := (hasMFDerivAt_const (I := J) (I' := 𝓘(ℝ, ℂ)) c x).mul
    (hv.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : (fun y => c * v y) = (fun _ : M => c) * v := rfl
  rw [h2, h.mfderiv]
  have e1 : ∀ (L : T x →L[ℝ] ℂ) (a : ℂ), (a • L) w = a * L w := fun L a => rfl
  have e2 : ∀ (a : ℂ), (a • (0 : T x →L[ℝ] ℂ)) w = 0 := fun a => by simp
  exact (congrArg₂ (· + ·) (e1 _ c) (e2 _)).trans (add_zero _)

end General

section Smooth

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "J" => 𝓡∂ (m + 1)

theorem dform_fr_eq_dhk (v : M → ℂ) (p : M) {x : M} (hx : x ∈ (extChartAt J p).source)
    (j : Fin (m + 1)) : dform v x (fr p x j) = dhk v p j (extChartAt J p x) := by
  unfold dform dhk fr
  rw [(extChartAt J p).left_inv hx]
  rfl

theorem continuousOn_dform_fr {v : M → ℂ} (hv : ContMDiff J 𝓘(ℝ, ℂ) ∞ v) (p : M)
    (j : Fin (m + 1)) :
    ContinuousOn (fun x => dform v x (fr p x j)) (extChartAt J p).source := by
  refine ((continuousOn_dhk hv p j).comp (continuousOn_extChartAt p)
    (fun x hx => (extChartAt J p).map_source hx)).congr fun x hx => ?_
  exact dform_fr_eq_dhk v p hx j

theorem continuousOn_jetAt {v : M → ℂ} (hv : ContMDiff J 𝓘(ℝ, ℂ) ∞ v) (p : M) :
    ContinuousOn (jetAt p v (dform (n := m + 1) v)) (extChartAt J p).source := by
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Option (Fin (m + 1)) => ℂ)).comp_continuousOn (continuousOn_pi.2 fun o => ?_)
  cases o with
  | none => exact hv.continuous.continuousOn
  | some j => exact continuousOn_dform_fr hv p j

end Smooth

section Lp

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

variable (m M) in
/-- Smooth functions vanishing on the boundary. -/
def testSub : Submodule ℂ (M → ℂ) where
  carrier := {v | ContMDiff J 𝓘(ℝ, ℂ) ∞ v ∧ EqOn v 0 ((J).boundary M)}
  add_mem' {v w} hv hw := ⟨hv.1.add hw.1, fun x hx => by
    simp [hv.2 hx, hw.2 hx]⟩
  zero_mem' := ⟨contMDiff_const, fun _ _ => rfl⟩
  smul_mem' c v hv := ⟨by
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => c * z) :=
      (contDiff_const.mul contDiff_id).contMDiff
    exact h1.comp hv.1, fun x hx => by simp [hv.2 hx]⟩

namespace FinAtlas

variable (𝒜 : FinAtlas (m + 1) M)

/-- The selected chart point. -/
def sel (x : M) : M := 𝒜.pt (𝒜.idx x)

theorem sel_source (x : M) : x ∈ (extChartAt J (𝒜.sel x)).source := 𝒜.idx_source x

theorem sel_K (x : M) : extChartAt J (𝒜.sel x) x ∈ 𝒜.K (𝒜.idx x) :=
  𝒜.chart_mem_K (𝒜.idx_mem x)

/-- The jet in the selected chart frame. -/
def jet (u : M → ℂ) (Du : Form (m + 1) M) (x : M) : Jet (m + 1) := jetAt (𝒜.sel x) u Du x

theorem exists_bound_sel {F : Type*} [NormedAddCommGroup F] (f : Fin 𝒜.N → M → F)
    (hf : ∀ a, ContinuousOn (f a) (𝒜.S a)) : ∃ C, ∀ x, ‖f (𝒜.idx x) x‖ ≤ C := by
  have : ∀ a, ∃ C, ∀ x ∈ 𝒜.S a, ‖f a x‖ ≤ C := fun a =>
    (𝒜.isCompact_S a).exists_bound_of_continuousOn (hf a)
  choose C hC using this
  exact ⟨∑ a, |C a|, fun x => (hC _ x (𝒜.idx_mem x)).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |C a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)))⟩

theorem memLp_sel {μ : Measure M} [IsFiniteMeasure μ] {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopology F]
    (f : Fin 𝒜.N → M → F) (hf : ∀ a, ContinuousOn (f a) (𝒜.S a)) (p : ℝ≥0∞) :
    MemLp (fun x => f (𝒜.idx x) x) p μ := by
  obtain ⟨C, hC⟩ := 𝒜.exists_bound_sel f hf
  exact MemLp.of_bound (𝒜.aestronglyMeasurable_sel f fun a =>
    (hf a).aestronglyMeasurable (𝒜.measurableSet_S a)) C (Eventually.of_forall hC)

theorem memLp_jet {μ : Measure M} [IsFiniteMeasure μ] {v : M → ℂ}
    (hv : ContMDiff J 𝓘(ℝ, ℂ) ∞ v) : MemLp (𝒜.jet v (dform v)) 2 μ :=
  𝒜.memLp_sel (fun a x => jetAt (𝒜.pt a) v (dform v) x)
    (fun a => (continuousOn_jetAt hv (𝒜.pt a)).mono fun _ hx => 𝒜.S_sub_source hx) 2

theorem jet_add {v w : M → ℂ} (hv : ContMDiff J 𝓘(ℝ, ℂ) ∞ v)
    (hw : ContMDiff J 𝓘(ℝ, ℂ) ∞ w) (x : M) :
    𝒜.jet (v + w) (dform (v + w)) x = 𝒜.jet v (dform v) x + 𝒜.jet w (dform w) x := by
  ext o
  cases o with
  | none => rfl
  | some j =>
    simp only [jet, jetAt_some, PiLp.add_apply]
    rw [dform_add hv hw]
    rfl

theorem jet_smul {v : M → ℂ} (hv : ContMDiff J 𝓘(ℝ, ℂ) ∞ v) (c : ℂ) (x : M) :
    𝒜.jet (c • v) (dform (c • v)) x = c • 𝒜.jet v (dform v) x := by
  ext o
  cases o with
  | none => rfl
  | some j =>
    simp only [jet, jetAt_some, PiLp.smul_apply, smul_eq_mul]
    exact dform_const_mul hv c x _

variable (μ : Measure M) [IsFiniteMeasure μ]

/-- Jets of smooth zero-trace functions in `L²(M; Jet)`. -/
def ι : testSub m M →ₗ[ℂ] Lp (Jet (m + 1)) 2 μ where
  toFun v := (𝒜.memLp_jet (μ := μ) v.2.1).toLp _
  map_add' v w := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => 𝒜.jet_add v.2.1 w.2.1 x)
  map_smul' c v := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => 𝒜.jet_smul v.2.1 c x)

theorem coeFn_ι (v : testSub m M) : (𝒜.ι μ v : M → Jet (m + 1)) =ᵐ[μ] 𝒜.jet v (dform v) :=
  MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) v.2.1)

/-- The Hilbert space `H¹₀`: the closure of the jets of smooth zero-trace functions. -/
def H : Submodule ℂ (Lp (Jet (m + 1)) 2 μ) := (LinearMap.range (𝒜.ι μ)).topologicalClosure

theorem ι_mem_H (v : testSub m M) : 𝒜.ι μ v ∈ 𝒜.H μ :=
  Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ v)

variable {μ}

/-- The value component of a jet field. -/
def uOf (h : Lp (Jet (m + 1)) 2 μ) (x : M) : ℂ := h x none

/-- The form reconstructed from the derivative components of a jet field. -/
def DuOf (h : Lp (Jet (m + 1)) 2 μ) : Form (m + 1) M := fun x =>
  recon (𝒜.sel x) x (fun j => h x (some j))

theorem jet_of (h : Lp (Jet (m + 1)) 2 μ) (x : M) : 𝒜.jet (uOf h) (𝒜.DuOf h) x = h x := by
  ext o
  cases o with
  | none => rfl
  | some j => exact recon_fr _ (𝒜.sel_source x) _ j

end FinAtlas

/-! ### Conjugation -/

/-- Pointwise conjugation of jets, as a semilinear map. -/
def cjL {ι : Type*} [Fintype ι] :
    EuclideanSpace ℂ ι →ₛₗ[starRingEnd ℂ] EuclideanSpace ℂ ι where
  toFun c := WithLp.toLp 2 (fun o => (starRingEnd ℂ) (c o))
  map_add' a b := by ext o; simp
  map_smul' a c := by ext o; simp

@[simp] theorem cjL_apply {ι : Type*} [Fintype ι] (c : EuclideanSpace ℂ ι) (o : ι) :
    cjL c o = (starRingEnd ℂ) (c o) := rfl

theorem norm_cjL {ι : Type*} [Fintype ι] (c : EuclideanSpace ℂ ι) : ‖cjL c‖ = ‖c‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp

/-- Pointwise conjugation of jets. -/
def cj {ι : Type*} [Fintype ι] : EuclideanSpace ℂ ι →SL[starRingEnd ℂ] EuclideanSpace ℂ ι :=
  cjL.mkContinuous 1 fun c => by rw [norm_cjL, one_mul]

@[simp] theorem cj_apply {ι : Type*} [Fintype ι] (c : EuclideanSpace ℂ ι) (o : ι) :
    cj c o = (starRingEnd ℂ) (c o) := rfl

theorem isometry_cj {ι : Type*} [Fintype ι] : Isometry (cj (ι := ι)) :=
  AddMonoidHomClass.isometry_of_norm _ fun c => norm_cjL c

theorem cj_cj {ι : Type*} [Fintype ι] (c : EuclideanSpace ℂ ι) : cj (cj c) = c := by
  ext o; simp

theorem dform_conj {v : M → ℂ} (hv : ContMDiff J 𝓘(ℝ, ℂ) ∞ v) (x : M)
    (w : TangentSpace J x) :
    dform (fun y => (starRingEnd ℂ) (v y)) x w = (starRingEnd ℂ) (dform v x w) := by
  unfold dform
  have hL := (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ).hasMFDerivAt (x := v x)
  have h := hL.comp x (hv.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : (fun y => (starRingEnd ℂ) (v y)) =
      (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) ∘ v := rfl
  rw [h2, h.mfderiv]
  rfl

theorem conj_mem_testSub {v : M → ℂ} (hv : v ∈ testSub m M) :
    (fun y => (starRingEnd ℂ) (v y)) ∈ testSub m M :=
  ⟨Complex.conjCLE.contDiff.contMDiff.comp hv.1, fun x hx => by simp [hv.2 hx]⟩

namespace FinAtlas

variable (𝒜 : FinAtlas (m + 1) M)

theorem jet_conj {v : M → ℂ} (hv : ContMDiff J 𝓘(ℝ, ℂ) ∞ v) (x : M) :
    𝒜.jet (fun y => (starRingEnd ℂ) (v y)) (dform (fun y => (starRingEnd ℂ) (v y))) x =
      cj (𝒜.jet v (dform v) x) := by
  ext o
  cases o with
  | none => rfl
  | some j => exact dform_conj hv x _

variable (μ : Measure M) [IsFiniteMeasure μ]

/-- Conjugation of jet fields. -/
def conjLp : Lp (Jet (m + 1)) 2 μ →SL[starRingEnd ℂ] Lp (Jet (m + 1)) 2 μ :=
  cj.compLpL 2 μ

theorem coeFn_conjLp (h : Lp (Jet (m + 1)) 2 μ) :
    (conjLp μ h : M → Jet (m + 1)) =ᵐ[μ] fun x => cj (h x) := by
  unfold conjLp
  exact ContinuousLinearMap.coeFn_compLpL _ h

theorem conjLp_conjLp (h : Lp (Jet (m + 1)) 2 μ) : conjLp μ (conjLp μ h) = h := by
  ext1
  filter_upwards [coeFn_conjLp μ (conjLp μ h), coeFn_conjLp μ h] with x h1 h2
  rw [h1, h2, cj_cj]

theorem norm_conjLp (h : Lp (Jet (m + 1)) 2 μ) : ‖conjLp μ h‖ = ‖h‖ := by
  unfold conjLp
  exact ContinuousLinearMap.norm_compLp_of_isometry isometry_cj h

theorem conjLp_ι (v : testSub m M) :
    conjLp μ (𝒜.ι μ v) = 𝒜.ι μ ⟨_, conj_mem_testSub v.2⟩ := by
  ext1
  filter_upwards [coeFn_conjLp μ (𝒜.ι μ v), 𝒜.coeFn_ι μ v,
    𝒜.coeFn_ι μ ⟨_, conj_mem_testSub v.2⟩] with x h1 h2 h3
  rw [h1, h3, h2]
  exact (𝒜.jet_conj v.2.1 x).symm

theorem conjLp_mem_H {h : Lp (Jet (m + 1)) 2 μ} (hh : h ∈ 𝒜.H μ) : conjLp μ h ∈ 𝒜.H μ := by
  have hh' : h ∈ closure (LinearMap.range (𝒜.ι μ) : Set (Lp (Jet (m + 1)) 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hh
  show conjLp μ h ∈ ((𝒜.H μ : Submodule ℂ _) : Set _)
  rw [H, Submodule.topologicalClosure_coe]
  refine map_mem_closure (conjLp μ).continuous hh' ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨_, (𝒜.conjLp_ι μ v).symm⟩

/-- Conjugation on `H`. -/
def σ : 𝒜.H μ ≃ₗᵢ⋆[ℂ] 𝒜.H μ where
  toFun h := ⟨conjLp (m := m) μ (h : Lp (Jet (m + 1)) 2 μ), 𝒜.conjLp_mem_H μ h.2⟩
  invFun h := ⟨conjLp (m := m) μ (h : Lp (Jet (m + 1)) 2 μ), 𝒜.conjLp_mem_H μ h.2⟩
  map_add' a b := Subtype.ext (map_add _ _ _)
  map_smul' c a := Subtype.ext (map_smulₛₗ _ _ _)
  left_inv h := Subtype.ext (conjLp_conjLp (m := m) μ (h : Lp (Jet (m + 1)) 2 μ))
  right_inv h := Subtype.ext (conjLp_conjLp (m := m) μ (h : Lp (Jet (m + 1)) 2 μ))
  norm_map' h := by
    rw [← Submodule.norm_coe, ← Submodule.norm_coe h]
    exact norm_conjLp (m := m) μ (h : Lp (Jet (m + 1)) 2 μ)

theorem coe_σ (h : 𝒜.H μ) :
    ((𝒜.σ μ h : 𝒜.H μ) : Lp (Jet (m + 1)) 2 μ) = conjLp μ (h : Lp (Jet (m + 1)) 2 μ) := rfl

theorem σ_σ (h : 𝒜.H μ) : 𝒜.σ μ (𝒜.σ μ h) = h :=
  Subtype.ext (conjLp_conjLp (m := m) μ (h : Lp (Jet (m + 1)) 2 μ))

end FinAtlas

end Lp

end LocalCalderon
