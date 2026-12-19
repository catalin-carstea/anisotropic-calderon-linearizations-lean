module

public import Proof.LocalCalderon.CollarD4XCalc
import Mathlib

/-! # D4: traces of quadratic-form bounds, `Hess(f²/2)`, and the gradient norm -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4X
open LocalCalderon.Thm21 Set Filter Metric Matrix
open scoped ContDiff Topology ENNReal MatrixOrder
variable {n : ℕ}

/-- Quadratic form of a matrix. -/
def qf (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ := ∑ i, ∑ j, A i j * v i * v j

theorem sqrt_inv_exists (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, Sᵀ = S ∧ S * S = G⁻¹ := by
  have h0 : 0 ≤ G⁻¹ := (Matrix.nonneg_iff_posSemidef).mpr hG.inv.posSemidef
  refine ⟨CFC.sqrt G⁻¹, ?_, CFC.sqrt_mul_sqrt_self _ h0⟩
  have := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G⁻¹)).1
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  exact this

theorem trace_eq_sum_qf (A G S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) (hSS : S * S = G⁻¹) :
    ∑ i, ∑ j, G⁻¹ i j * A i j = ∑ r, qf A (S r) := by
  have hG : ∀ i j, G⁻¹ i j = ∑ r, S r i * S r j := by
    intro i j
    rw [← hSS, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : S i r = S r i := by
      have := congrFun (congrFun hS r) i
      simpa [Matrix.transpose_apply] using this
    rw [this]
  simp only [hG, qf, Finset.sum_mul]
  calc _ = ∑ i, ∑ r, ∑ j, S r i * S r j * A i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, S r i * S r j * A i j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring

theorem trace_self (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    ∑ i, ∑ j, G⁻¹ i j * G i j = n := by
  have hsym : Gᵀ = G := by
    have := hG.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have : ∑ i, ∑ j, G⁻¹ i j * G i j = (G⁻¹ * Gᵀ).trace := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply]
  rw [this, hsym, Matrix.nonsing_inv_mul _ hdet, Matrix.trace_one]
  simp

/-- Trace of a relative quadratic-form bound. -/
theorem trace_bound (A G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (ε : ℝ)
    (hQ : ∀ v : Fin n → ℝ, |qf A v - qf G v| ≤ ε * qf G v) :
    |∑ i, ∑ j, G⁻¹ i j * A i j - n| ≤ n * ε := by
  obtain ⟨S, hS, hSS⟩ := sqrt_inv_exists G hG
  rw [trace_eq_sum_qf A G S hS hSS, ← trace_self G hG, trace_eq_sum_qf G G S hS hSS,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun r _ => hQ (S r)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← trace_eq_sum_qf G G S hS hSS, trace_self G hG, mul_comm]

/-- The Hessian matrix of `covHess`. -/
def hessMat (g : MetricField n) (f : E n → ℝ) (x : E n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => d2 f i j x - ∑ k, christoffel g x k i j * d1 f k x

theorem covHess_eq_qf (g : MetricField n) (f : E n → ℝ) (x : E n) (v : Fin n → ℝ) :
    covHess g f x v v = qf (hessMat g f x) v := rfl

theorem gInner_eq_qf (g : MetricField n) (x : E n) (v : Fin n → ℝ) :
    gInner g x v v = qf (g x) v := rfl

theorem lap_eq (g : MetricField n) (f : E n → ℝ) (x : E n) :
    lap g f x = ∑ i, ∑ j, (g x)⁻¹ i j * hessMat g f x i j := by
  unfold lap covHess hessMat
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp

/-- `Hess(f²/2) = f Hess f + df ⊗ df`. -/
theorem hessMat_sq (g : MetricField n) {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x) :
    hessMat g (fun z => f z ^ 2 / 2) x = fun i j =>
      f x * hessMat g f x i j + d1 f i x * d1 f j x := by
  have hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
    (hf.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hd1 : ∀ z, DifferentiableAt ℝ f z → ∀ k,
      d1 (fun z => f z ^ 2 / 2) k z = f z * d1 f k z := by
    intro z hz k
    unfold d1
    have : HasFDerivAt (fun z => f z ^ 2 / 2) ((1 / 2 : ℝ) • (f z • fderiv ℝ f z +
        f z • fderiv ℝ f z)) z := by
      have := (hz.hasFDerivAt.mul hz.hasFDerivAt).const_mul (1 / 2 : ℝ)
      convert this using 1
      funext w; simp only [Pi.mul_apply]; ring
    rw [this.fderiv]
    simp; ring
  have hG : ∀ j, DifferentiableAt ℝ (fun z => d1 f j z) x := fun j =>
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hfx : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  funext i j
  unfold hessMat
  have h2 : d2 (fun z => f z ^ 2 / 2) i j x = d1 f i x * d1 f j x + f x * d2 f i j x := by
    change fderiv ℝ (fun z => d1 (fun z => f z ^ 2 / 2) j z) x (axis i) = _
    have he : (fun z => d1 (fun z => f z ^ 2 / 2) j z) =ᶠ[𝓝 x] fun z => f z * d1 f j z := by
      filter_upwards [hd] with z hz
      exact hd1 z hz j
    have hm : HasFDerivAt (fun z => f z * d1 f j z)
        (f x • fderiv ℝ (fun z => d1 f j z) x + d1 f j x • fderiv ℝ f x) x :=
      hfx.hasFDerivAt.mul (hG j).hasFDerivAt
    rw [he.fderiv_eq, hm.fderiv]
    simp [d1, d2]
    ring
  rw [h2]
  simp only [hd1 x hfx, mul_sub, Finset.mul_sum]
  have : ∑ k, christoffel g x k i j * (f x * d1 f k x) =
      ∑ k, f x * (christoffel g x k i j * d1 f k x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [this]; ring

theorem gradNorm_eq (g : MetricField n) (f : E n → ℝ) (x : E n) (hg : (g x).PosDef) :
    gInner g x (gradVec g f x) (gradVec g f x) =
      ∑ i, ∑ j, (g x)⁻¹ i j * (d1 f i x * d1 f j x) := by
  set G := g x
  set d : Fin n → ℝ := fun i => d1 f i x
  have hsym : Gᵀ = G := by
    have := hg.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hg.isUnit
  have hgrad : gradVec g f x = G⁻¹ *ᵥ d := by
    funext k; simp [gradVec, Matrix.mulVec, dotProduct, G, d]
  have hL : ∀ u, gInner g x u u = u ⬝ᵥ (G *ᵥ u) := by
    intro u
    simp only [gInner, dotProduct, Matrix.mulVec, Finset.mul_sum, G]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hR : ∑ i, ∑ j, G⁻¹ i j * (d i * d j) = d ⬝ᵥ (G⁻¹ *ᵥ d) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hgrad, hL, hR, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
    dotProduct_comm]

end LocalCalderon.Thm21.Geom.D4X
