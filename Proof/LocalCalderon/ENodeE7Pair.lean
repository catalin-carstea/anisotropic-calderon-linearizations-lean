module

public import Proof.LocalCalderon.ENodeE7Symb
public import Proof.LocalCalderon.ENodeE7Test
import Proof.LocalCalderon.InteriorH2Calc
import Proof.LocalCalderon.InteriorH2Setup
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

/-! # E7: `⟨ℰu, φ⟩ = ∫ gE u · φ` for tests supported in a small ball -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

variable {n : ℕ} {y : E n} {r ρ : ℝ}

theorem integrable_loc (hrρ : r < ρ) {f g : E n → ℂ} (hf : ContinuousOn f (ball y ρ))
    (hg : Continuous g) (hgs : tsupport g ⊆ closedBall y r) :
    Integrable (fun x => f x * g x) := by
  have hc : Continuous (fun x => f x * g x) :=
    ContinuousOn.continuous_of_tsupport_subset (s := ball y ρ) (hf.mul hg.continuousOn)
      isOpen_ball (tsupport_mul_subset_right.trans (hgs.trans (closedBall_subset_ball hrρ)))
  have hgc : HasCompactSupport g :=
    (isCompact_closedBall y r).of_isClosed_subset (isClosed_tsupport g) hgs
  exact hc.integrable_of_hasCompactSupport hgc.mul_left

theorem contDiff_mul_test (hrρ : r < ρ) {a φ : E n → ℂ} (ha : ContDiffOn ℝ ∞ a (ball y ρ))
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ closedBall y r) :
    ContDiff ℝ ∞ (fun z => a z * φ z) :=
  IH.contDiff_of_ts isOpen_ball (ha.mul hφ.contDiffOn)
    (tsupport_mul_subset_right.trans (hφs.trans (closedBall_subset_ball hrρ)))

theorem tsupport_mul_test {a φ : E n → ℂ} (hφs : tsupport φ ⊆ closedBall y r) :
    tsupport (fun z => a z * φ z) ⊆ closedBall y r :=
  tsupport_mul_subset_right.trans hφs

/-- One second-order transposition. -/
theorem int_d2_transpose (hr : 0 < r) (hrρ : r < ρ) {f a φ : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f (ball y ρ)) (ha : ContDiffOn ℝ ∞ a (ball y ρ)) (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ closedBall y r) (i k : Fin n) :
    ∫ x, f x * d2 (fun z => a z * φ z) i k x = ∫ x, a x * d2 f i k x * φ x := by
  have hg := contDiff_mul_test hrρ ha hφ hφs
  have hgs := tsupport_mul_test (a := a) hφs
  have h1 := ibp_loc hr hrρ hf (IH.contDiff_d1_top hg k) ((tsupport_d1_subset _ k).trans hgs) i
  have h2 := ibp_loc hr hrρ (PU.contDiffOn_d1 isOpen_ball hf i) hg hgs k
  rw [show (fun x => f x * d2 (fun z => a z * φ z) i k x) =
    fun x => f x * d1 (d1 (fun z => a z * φ z) k) i x from rfl, h1, h2, neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ball y ρ
  · have hs := PU.d2_symm ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp)) i k
    show d2 f k i x * (a x * φ x) = _
    rw [← hs]; ring
  · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hx (closedBall_subset_ball hrρ (hφs h))
    simp [this]

/-- One first-order transposition. -/
theorem int_d1_transpose (hr : 0 < r) (hrρ : r < ρ) {f a φ : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f (ball y ρ)) (ha : ContDiffOn ℝ ∞ a (ball y ρ)) (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ closedBall y r) (i : Fin n) :
    ∫ x, f x * d1 (fun z => a z * φ z) i x = -∫ x, a x * d1 f i x * φ x := by
  rw [ibp_loc hr hrρ hf (contDiff_mul_test hrρ ha hφ hφs) (tsupport_mul_test hφs) i]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem cont_on {f : E n → ℂ} (hf : ContDiffOn ℝ ∞ f (ball y ρ)) : ContinuousOn f (ball y ρ) :=
  hf.continuousOn

theorem continuous_d1_test {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (i : Fin n) :
    Continuous (d1 φ i) := (IH.contDiff_d1_top hφ i).continuous

/-- Transposition of a second-order operator against a test supported in a small ball. -/
theorem int_transpose (hr : 0 < r) (hrρ : r < ρ) {f φ : E n → ℂ} {A : Fin n → Fin n → E n → ℂ}
    {Bc : Fin n → E n → ℂ} (hf : ContDiffOn ℝ ∞ f (ball y ρ))
    (hA : ∀ i k, ContDiffOn ℝ ∞ (A i k) (ball y ρ)) (hB : ∀ i, ContDiffOn ℝ ∞ (Bc i) (ball y ρ))
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ closedBall y r) :
    ∫ x, f x * (-(∑ i, ∑ k, d2 (fun z => A i k z * φ z) i k x) -
        ∑ i, d1 (fun z => Bc i z * φ z) i x + 0 * φ x) =
      ∫ x, (-(∑ i, ∑ k, A i k x * d2 f i k x) + ∑ i, Bc i x * d1 f i x) * φ x := by
  have hd2 : ∀ i k, Continuous (d2 (fun z => A i k z * φ z) i k) := fun i k =>
    IH.contDiff_d1_top (IH.contDiff_d1_top (contDiff_mul_test hrρ (hA i k) hφ hφs) k) i
      |>.continuous
  have hs2 : ∀ i k, tsupport (d2 (fun z => A i k z * φ z) i k) ⊆ closedBall y r := fun i k =>
    (tsupport_d1_subset _ i).trans ((tsupport_d1_subset _ k).trans (tsupport_mul_test hφs))
  have hd1 : ∀ i, Continuous (d1 (fun z => Bc i z * φ z) i) := fun i =>
    (IH.contDiff_d1_top (contDiff_mul_test hrρ (hB i) hφ hφs) i).continuous
  have hs1 : ∀ i, tsupport (d1 (fun z => Bc i z * φ z) i) ⊆ closedBall y r := fun i =>
    (tsupport_d1_subset _ i).trans (tsupport_mul_test hφs)
  have hI2 : ∀ i k, Integrable (fun x => f x * d2 (fun z => A i k z * φ z) i k x) := fun i k =>
    integrable_loc hrρ hf.continuousOn (hd2 i k) (hs2 i k)
  have hI1 : ∀ i, Integrable (fun x => f x * d1 (fun z => Bc i z * φ z) i x) := fun i =>
    integrable_loc hrρ hf.continuousOn (hd1 i) (hs1 i)
  have hcd2 : ∀ i k, ContinuousOn (fun x => A i k x * d2 f i k x) (ball y ρ) := fun i k =>
    (hA i k).continuousOn.mul
      (PU.contDiffOn_d1 isOpen_ball (PU.contDiffOn_d1 isOpen_ball hf k) i).continuousOn
  have hcd1 : ∀ i, ContinuousOn (fun x => Bc i x * d1 f i x) (ball y ρ) := fun i =>
    (hB i).continuousOn.mul (PU.contDiffOn_d1 isOpen_ball hf i).continuousOn
  have hJ2 : ∀ i k, Integrable (fun x => A i k x * d2 f i k x * φ x) := fun i k =>
    integrable_loc hrρ (hcd2 i k) hφ.continuous hφs
  have hJ1 : ∀ i, Integrable (fun x => Bc i x * d1 f i x * φ x) := fun i =>
    integrable_loc hrρ (hcd1 i) hφ.continuous hφs
  have eL : (fun x => f x * (-(∑ i, ∑ k, d2 (fun z => A i k z * φ z) i k x) -
      ∑ i, d1 (fun z => Bc i z * φ z) i x + 0 * φ x)) = fun x =>
      -(∑ i, ∑ k, f x * d2 (fun z => A i k z * φ z) i k x) -
        ∑ i, f x * d1 (fun z => Bc i z * φ z) i x := by
    funext x; simp only [zero_mul, add_zero, Finset.mul_sum, mul_sub, mul_neg]
  have eR : (fun x => (-(∑ i, ∑ k, A i k x * d2 f i k x) + ∑ i, Bc i x * d1 f i x) * φ x) =
      fun x => -(∑ i, ∑ k, A i k x * d2 f i k x * φ x) + ∑ i, Bc i x * d1 f i x * φ x := by
    funext x; simp only [Finset.sum_mul, add_mul, neg_mul]
  rw [eL, eR]
  have iL2 : Integrable (fun x => ∑ i, ∑ k, f x * d2 (fun z => A i k z * φ z) i k x) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hI2 i k
  have iL1 : Integrable (fun x => ∑ i, f x * d1 (fun z => Bc i z * φ z) i x) :=
    integrable_finsetSum _ fun i _ => hI1 i
  have iR2 : Integrable (fun x => ∑ i, ∑ k, A i k x * d2 f i k x * φ x) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hJ2 i k
  have iR1 : Integrable (fun x => ∑ i, Bc i x * d1 f i x * φ x) :=
    integrable_finsetSum _ fun i _ => hJ1 i
  rw [integral_sub (f := fun x => -(∑ i, ∑ k, f x * d2 (fun z => A i k z * φ z) i k x))
    iL2.neg iL1, integral_add (f := fun x => -(∑ i, ∑ k, A i k x * d2 f i k x * φ x)) iR2.neg iR1,
    integral_neg, integral_neg,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hI2 i k,
    integral_finsetSum _ fun i _ => hI1 i,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hJ2 i k,
    integral_finsetSum _ fun i _ => hJ1 i]
  have e2 : ∀ i, ∫ x, ∑ k, f x * d2 (fun z => A i k z * φ z) i k x =
      ∫ x, ∑ k, A i k x * d2 f i k x * φ x := by
    intro i
    rw [integral_finsetSum _ fun k _ => hI2 i k, integral_finsetSum _ fun k _ => hJ2 i k]
    exact Finset.sum_congr rfl fun k _ => int_d2_transpose hr hrρ hf (hA i k) hφ hφs i k
  have e1 : ∀ i, ∫ x, f x * d1 (fun z => Bc i z * φ z) i x = -∫ x, Bc i x * d1 f i x * φ x :=
    fun i => int_d1_transpose hr hrρ hf (hB i) hφ hφs i
  simp only [e2, e1, Finset.sum_neg_distrib]
  ring

variable {F : CaseI n}

theorem L₂_app (u : E n → ℂ) (x : E n) (hu : ContDiffAt ℝ 2 u x) :
    F.S.L₂.app u x = opA F 1 u x := by
  rw [PU.Op.app_eq_d _ hu, F.L₂_eq]
  simp only [balancedOp, zero_mul, add_zero, opA, pA, bt]

theorem L₁_app (u : E n → ℂ) (x : E n) (hu : ContDiffAt ℝ 2 u x) :
    F.S.L₁.app u x = opA F 0 u x := by
  rw [PU.Op.app_eq_d _ hu, F.L₁_eq]
  simp only [balancedOp, zero_mul, add_zero, opA, pA, bt]

/-- `⟨ℰu, φ⟩ = ∫ (gE u) φ` for tests supported in a ball of the chart. -/
theorem epair_eq (hr : 0 < r) (hrρ : r < ρ) (hball : ball y ρ ⊆ F.S.C.Ω) {u : E n → ℂ}
    (hu : ContDiff ℝ ∞ u) {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ closedBall y r) :
    F.S.Epair F.T F.Sop u φ = ∫ x, gE F u x * φ x := by
  have hO := F.S.C.Ω.isOpen
  have hball' : ∀ {g : E n → ℂ}, ContDiffOn ℝ ∞ g F.S.C.Ω → ContDiffOn ℝ ∞ g (ball y ρ) :=
    fun hg => hg.mono hball
  have hu2 : ∀ x, ContDiffAt ℝ 2 u x := fun x => hu.contDiffAt.of_le (by simp)
  have huO : ContDiffOn ℝ ∞ u F.S.C.Ω := hu.contDiffOn
  have hA1 := smooth_opA (F := F) 1 huO
  have hA0 := smooth_opA (F := F) 0 huO
  have hAT := smooth_opA (F := F) 0 (smooth_T huO)
  have hYA : ∀ l, ContDiffOn ℝ ∞ (fun z => F.Yv l z * opA F 1 u z) F.S.C.Ω := fun l =>
    (F.smooth.2.2.2.2.2 l).mul hA1
  -- term 1
  have h1 : ∫ x, F.S.B u x * φ x = ∫ x, (opA F 1 u x - opA F 0 u x) * φ x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [F.B_eq, L₂_app u x (hu2 x), L₁_app u x (hu2 x)]
  -- term 2
  have h2 : ∫ x, F.T u x * F.S.L₁.appT φ x = ∫ x, opA F 0 (F.T u) x * φ x := by
    rw [F.L₁_eq]
    exact int_transpose hr hrρ (f := F.T u) (A := fun i k z => F.D 0 z i k)
      (Bc := fun i z => bt F 0 z i) (hball' (smooth_T huO)) (fun i k => hball' (smooth_D 0 i k))
      (fun i => hball' (smooth_bt 0 i)) hφ hφs
  -- term 3
  have h3 : ∫ x, F.S.L₂.app u x * F.Sop φ x =
      -∑ l, ∫ x, d1 (fun z => F.Yv l z * opA F 1 u z) l x * φ x := by
    have e : (fun x => F.S.L₂.app u x * F.Sop φ x) =
        fun x => ∑ l, (F.Yv l x * opA F 1 u x) * d1 φ l x := by
      funext x
      simp only [L₂_app u x (hu2 x), CaseI.Sop, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, integral_finsetSum _ fun l _ => integrable_loc hrρ (hball' (hYA l)).continuousOn
      (continuous_d1_test hφ l) ((tsupport_d1_subset φ l).trans hφs), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => ibp_loc hr hrρ (hball' (hYA l)) hφ hφs l
  have hI : ∀ {g : E n → ℂ}, ContDiffOn ℝ ∞ g F.S.C.Ω → Integrable (fun x => g x * φ x) :=
    fun hg => integrable_loc hrρ (hball' hg).continuousOn hφ.continuous hφs
  have eg : (fun x => gE F u x * φ x) = fun x => ((opA F 1 u x - opA F 0 u x) * φ x +
      opA F 0 (F.T u) x * φ x) - ∑ l, d1 (fun z => F.Yv l z * opA F 1 u z) l x * φ x := by
    funext x; simp only [gE, Finset.sum_mul, sub_mul, add_mul]
  unfold Setting.Epair
  rw [h1, h2, h3, eg, integral_sub, integral_add, integral_finsetSum]
  · ring
  · exact fun l _ => hI (so_d1 hO (hYA l) l)
  · exact hI (hA1.sub hA0)
  · exact hI hAT
  · exact (hI (hA1.sub hA0)).add (hI hAT)
  · exact integrable_finsetSum _ fun l _ => hI (so_d1 hO (hYA l) l)

end LocalCalderon.Thm21.Geom.E7
