module

public import Proof.LocalCalderon.GlobalDefs
import Mathlib

/-! # T4 (partial): the pushforward tensor `k'`

Defines `k'` by pushforward along `emb` on `range emb` and `0` elsewhere, shows that `d emb`
is invertible, and proves `CapTensor` and symmetry. The `LocalL2` part is isolated as
`exists_capTensor_of_localL2`. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.Cap
open Set Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n

theorem mfderiv_emb_injective {Γ : Set M} (c : Cap n Γ) (x : M) :
    Function.Injective (mfderiv J J c.emb x) := by
  have hemb : MDifferentiableAt J J c.emb x := (c.smooth x).mdifferentiableAt (by simp)
  have hinv : MDifferentiableWithinAt J J c.inv (range c.emb) (c.emb x) :=
    (c.inv_smooth _ ⟨x, rfl⟩).mdifferentiableWithinAt (by simp)
  have h1 := HasMFDerivWithinAt.comp x hinv.hasMFDerivWithinAt
    (hemb.hasMFDerivAt.hasMFDerivWithinAt (s := univ)) (fun y _ => ⟨y, rfl⟩)
  have h2 : HasMFDerivWithinAt J J (c.inv ∘ c.emb) univ x
      (ContinuousLinearMap.id ℝ (TangentSpace J x)) := by
    have : (c.inv ∘ c.emb) = id := funext c.left_inv
    rw [this]
    exact (hasMFDerivAt_id (I := J) x).hasMFDerivWithinAt
  have h3 := (uniqueMDiffWithinAt_univ (I := J) (x := x)).eq h1 h2
  intro v w hvw
  have hv := congrArg (fun L => L v) h3
  have hw := congrArg (fun L => L w) h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
  rw [hvw] at hv
  exact hv.symm.trans hw

/-- Inverse of the differential of `emb` at `x`. -/
def dinvAt {Γ : Set M} (c : Cap n Γ) (x : M) : LocalCalderon.E n →L[ℝ] LocalCalderon.E n :=
  ContinuousLinearMap.inverse (mfderiv J J c.emb x)

theorem dinvAt_apply {Γ : Set M} (c : Cap n Γ) (x : M) (v : LocalCalderon.E n) :
    dinvAt c x (mfderiv J J c.emb x v) = v := by
  have hinj := mfderiv_emb_injective c x
  have hsurj : Function.Surjective (mfderiv J J c.emb x) :=
    LinearMap.surjective_of_injective (f := (mfderiv J J c.emb x : LocalCalderon.E n →L[ℝ] LocalCalderon.E n).toLinearMap) hinj
  let e : LocalCalderon.E n ≃L[ℝ] LocalCalderon.E n :=
    ContinuousLinearEquiv.ofBijective (mfderiv J J c.emb x : LocalCalderon.E n →L[ℝ] LocalCalderon.E n)
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  unfold dinvAt
  have : (mfderiv J J c.emb x : LocalCalderon.E n →L[ℝ] LocalCalderon.E n) = (e : LocalCalderon.E n →L[ℝ] LocalCalderon.E n) := rfl
  rw [this, ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply v

/-- The pulled-back bilinear form at `z`. -/
def bcT {Γ : Set M} (c : Cap n Γ) (k : Tensor n M) (z : M) :
    LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp
    (show LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ from k z) (dinvAt c z) (dinvAt c z)

/-- Pushforward of a tensor along `emb`, in the model vector space. -/
def pushTensorE {Γ : Set M} (c : Cap n Γ) (k : Tensor n M) (y : M) :
    LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ :=
  open Classical in
  if y ∈ range c.emb then bcT c k (c.inv y) else 0

/-- Pushforward of a tensor along `emb`, extended by zero. -/
def pushTensor {Γ : Set M} (c : Cap n Γ) (k : Tensor n M) : Tensor n M := fun y =>
  pushTensorE c k y

theorem pushTensor_capTensor {Γ : Set M} (c : Cap n Γ) (k : Tensor n M) :
    CapTensor c k (pushTensor c k) := by
  refine ⟨fun x v w => ?_, fun x hx => ?_⟩
  · show pushTensorE c k (c.emb x) _ _ = _
    rw [pushTensorE, if_pos (mem_range_self x), c.left_inv x, bcT]
    show (k x) (dinvAt c x (mfderiv J J c.emb x v)) (dinvAt c x (mfderiv J J c.emb x w)) = k x v w
    erw [dinvAt_apply c x v, dinvAt_apply c x w]
  · show pushTensorE c k x = 0
    rw [pushTensorE, if_neg hx]

theorem pushTensor_symm {Γ : Set M} (c : Cap n Γ) {k : Tensor n M}
    (hk : ∀ x v w, k x v w = k x w v) : ∀ x v w, pushTensor c k x v w = pushTensor c k x w v := by
  intro y v w
  by_cases hy : y ∈ range c.emb
  · simp only [pushTensor, pushTensorE, bcT, if_pos hy, ContinuousLinearMap.bilinearComp_apply]
    exact hk (c.inv y) _ _
  · have h0 : pushTensor c k y = 0 := by
      show pushTensorE c k y = 0
      rw [pushTensorE, if_neg hy]
    rw [h0]
    rfl

/-- T4, conditional on the `LocalL2` property of the pushforward (the change-of-variables
step, not yet proved). -/
theorem exists_capTensor_of_localL2 {Γ : Set M} (c : Cap n Γ) {k : Tensor n M}
    (hk : SymmetricL2 k)
    (hL2 : ∀ (p : M) i j, LocalCalderon.LocalL2 (extChartAt J p).target
      (tensorCoeff (pushTensor c k) p i j)) :
    ∃ k' : Tensor n M, CapTensor c k k' ∧ SymmetricL2 k' :=
  ⟨pushTensor c k, pushTensor_capTensor c k, pushTensor_symm c hk.1, hL2⟩

end LocalCalderon.Global.Cap
