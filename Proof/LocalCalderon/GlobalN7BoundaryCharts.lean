module

public import Proof.LocalCalderon.GlobalN7DividedResponses
public import Proof.LocalCalderon.GlobalN7ClosedGraph
public import Proof.LocalCalderon.GlobalN4Response
public import Proof.LocalCalderon.GlobalN4MaximalMatch
import Proof.LocalCalderon.GlobalPatchMetric
import Proof.LocalCalderon.GlobalPatchG5Patch
import Proof.LocalCalderon.Divergence
import Proof.LocalCalderon.GaugeSufficiencyBdry
import Proof.LocalCalderon.GlobalT1Split
import Proof.LocalCalderon.Thm21LeavesMag

import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalPatchTopology

@[expose] public section
noncomputable section

namespace LocalCalderon.Global

open Set Filter Function TopologicalSpace
open scoped ContDiff Manifold Topology

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable {n : ℕ}

private theorem n7_weighted_quadratic_jet {a : E n → ℂ} {y : E n}
    (ha : ContDiffAt ℝ ∞ a y) (l m : E n →L[ℝ] ℂ) :
    let A := fun z => a z * (l (z - y) * m (z - y))
    A y = 0 ∧ fderiv ℝ A y = 0 ∧
      ∀ v w, fderiv ℝ (fderiv ℝ A) y v w = a y * (l v * m w + m v * l w) := by
  let L := fun z => l (z - y)
  let M := fun z => m (z - y)
  let Q := L * M
  let A := a * Q
  have hL (x : E n) : HasFDerivAt L l x := by
    simpa only [L, comp_def, id_eq, ContinuousLinearMap.comp_id] using
      l.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
  have hM (x : E n) : HasFDerivAt M m x := by
    simpa only [M, comp_def, id_eq, ContinuousLinearMap.comp_id] using
      m.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
  have hQ (x : E n) : HasFDerivAt Q (L x • m + M x • l) x := (hL x).mul (hM x)
  have hQ' : fderiv ℝ Q = fun x => L x • m + M x • l := funext (fun x => (hQ x).fderiv)
  have hQy : Q y = 0 := by simp [Q, L, M]
  have hQDy : fderiv ℝ Q y = 0 := by
    rw [hQ']
    ext z
    simp [L, M, smul_apply, add_apply, smul_eq_mul]
  have hA : fderiv ℝ A =ᶠ[𝓝 y] fun x => a x • fderiv ℝ Q x + Q x • fderiv ℝ a x := by
    filter_upwards [(ha.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).eventually (by simp)] with x hx
    exact fderiv_mul (hx.differentiableAt (by simp)) (hQ x).differentiableAt
  have hQ2 : HasFDerivAt (fderiv ℝ Q) (l.smulRight m + m.smulRight l) y := by
    rw [hQ']
    have hl := (hL y).smul (hasFDerivAt_const (c := m) y)
    have hm := (hM y).smul (hasFDerivAt_const (c := l) y)
    change HasFDerivAt ((L • fun _ => m) + M • fun _ => l)
      (l.smulRight m + m.smulRight l) y
    simpa only [smul_zero, zero_add] using hl.add hm
  have hQDa := ha.fderiv_right (m := ∞) (by simp)
  have hA2 := ((ha.differentiableAt (by simp)).hasFDerivAt.smul hQ2).add
    ((hQ y).smul (hQDa.differentiableAt (by simp)).hasFDerivAt)
  have hA2' : fderiv ℝ (fderiv ℝ A) y = a y • (l.smulRight m + m.smulRight l) := by
    rw [hA.fderiv_eq]
    change fderiv ℝ (a • fderiv ℝ Q + Q • fderiv ℝ a) y = _
    rw [hA2.fderiv, hQy, hQDy]
    have hzero : (L y • m + M y • l) = 0 := by rw [hQ'] at hQDy; exact hQDy
    rw [hzero]
    simp only [ContinuousLinearMap.smulRight_zero, ContinuousLinearMap.zero_smulRight, zero_smul, add_zero]
  change A y = 0 ∧ fderiv ℝ A y = 0 ∧ _
  refine ⟨by simp [A, hQy], by rw [hA.eq_of_nhds]; rw [hQy, hQDy]; ext z; simp [smul_apply, add_apply, smul_eq_mul], ?_⟩
  intro v w
  change (fderiv ℝ (fderiv ℝ A) y v) w = _
  rw [hA2']
  simp [ContinuousLinearMap.smulRight_apply, smul_apply, add_apply, smul_eq_mul, mul_add, mul_comm]

/-- A density-gauge equality determines the principal quadratic form at the
point. Testing against an affine product avoids lower-order coefficient terms. -/
theorem n7_principal_bilinear_of_density
    {L K : Thm21.Op n} {a : E n → ℂ} {b : ℂ} {y : E n}
    (ha : ContDiffAt ℝ ∞ a y)
    (h : ∀ u : E n → ℂ, ContDiff ℝ ∞ u → K.app u y = b * L.app (fun z => a z * u z) y)
    (l m : E n →L[ℝ] ℂ) :
    (∑ i, ∑ k, K.a y i k * (l (axis i) * m (axis k) + m (axis i) * l (axis k))) =
      (a y * b) * (∑ i, ∑ k, L.a y i k * (l (axis i) * m (axis k) + m (axis i) * l (axis k))) := by
  let u := fun z => l (z - y) * m (z - y)
  have hu : ContDiff ℝ ∞ u :=
    (l.contDiff.comp (contDiff_id.sub contDiff_const)).mul (m.contDiff.comp (contDiff_id.sub contDiff_const))
  have j := n7_weighted_quadratic_jet ha l m
  have j₁ := n7_weighted_quadratic_jet (a := fun _ => 1) (y := y) contDiffAt_const l m
  simp only [one_mul] at j₁
  have h' := h u hu
  change K.app u y = b * L.app (fun z => a z * u z) y at h'
  have jd : fderiv ℝ (fun z => a z * u z) y = 0 := j.2.1
  have j₂ (v w : E n) : fderiv ℝ (fderiv ℝ (fun z => a z * u z)) y v w =
      a y * (l v * m w + m v * l w) := j.2.2 v w
  have j₁₂ (v w : E n) : fderiv ℝ (fderiv ℝ u) y v w = l v * m w + m v * l w := j₁.2.2 v w
  have ju : u y = 0 := j₁.1
  have jdu : fderiv ℝ u y = 0 := j₁.2.1
  simp only [Thm21.Op.app, Thm21.Op.jet, jd, j₂, ju, jdu, j₁₂,
    zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h'
  simp_rw [mul_left_comm (L.a y _ _) (a y), ← Finset.mul_sum] at h'
  linear_combination -h'


variable [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace M] [MeasurableSpace N] [T2Space M] [T2Space N]
  [CompactSpace M] [CompactSpace N] [ConnectedSpace M] [ConnectedSpace N] [BorelSpace M] [BorelSpace N]

variable {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
  {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}

/-- The two metric densities in the same transported chart differ by the real
positive product of the gauges. -/
theorem n7_principal_Dg_of_match {S : PreEnlarged n g g' Γ Δ ι A A' q q'}
    (C : N4Candidate S) (c : CoordPatch n M) (hc : c.φ '' c.U ⊆ C.W) {y : E n} (hy : y ∈ c.U) :
    Thm21.Dg (pullMetric S.g₂ (C.map ∘ c.φ)) y =
      (C.a (c.φ y) * C.b (c.φ y)).re • Thm21.Dg (pullMetric S.g₁ c.φ) y := by
  let d := n4_imagePatch C c hc
  let L := patchOp c S.g₁ S.A₁ S.q₁
  let K := patchOp d S.g₂ S.A₂ S.q₂
  let a := C.a ∘ c.φ
  have ha : ContDiffAt ℝ ∞ a y :=
    ((C.matchOn.smooth.2.1.comp c.smooth (fun z hz => hc (mem_image_of_mem _ hz))).contDiffOn).contDiffAt
      (c.U.isOpen.mem_nhds hy)
  have hL (i k) : L.a y i k = L.a y k i := by
    change (Thm21.Dg (pullMetric S.g₁ c.φ) y i k : ℂ) =
      (Thm21.Dg (pullMetric S.g₁ c.φ) y k i : ℂ)
    rw [Thm21.Dg_symm (pullMetric_smoothElliptic S.g₁ c) hy]
  have hK (i k) : K.a y i k = K.a y k i := by
    change (Thm21.Dg (pullMetric S.g₂ d.φ) y i k : ℂ) =
      (Thm21.Dg (pullMetric S.g₂ d.φ) y k i : ℂ)
    rw [Thm21.Dg_symm (pullMetric_smoothElliptic S.g₂ d) hy]
  ext i k
  let χ (j : Fin n) := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  have hχ (j j' : Fin n) : χ j (axis j') = if j' = j then (1 : ℂ) else 0 := by
    change (((axis j' : E n) j) : ℂ) = _
    by_cases h : j' = j <;> simp [axis, h]
  have hsum (B : Matrix (Fin n) (Fin n) ℂ) (hB : ∀ i k, B i k = B k i) :
      (∑ s, ∑ t, B s t * (χ i (axis s) * χ k (axis t) + χ k (axis s) * χ i (axis t))) =
        2 * B i k := by
    simp [hχ, mul_add, Finset.sum_add_distrib, mul_ite, hB k i, two_mul]
  have h := n7_principal_bilinear_of_density (L := L) (K := K) (b := C.b (c.φ y))
    ha (C.matchOn.density c hc · · y hy) (χ i) (χ k)
  rw [hsum _ hK, hsum _ hL] at h
  have h' : K.a y i k = (a y * C.b (c.φ y)) * L.a y i k := by linear_combination h / 2
  have hre := congrArg Complex.re h'
  change ((Thm21.Dg (pullMetric S.g₂ (C.map ∘ c.φ)) y i k : ℂ)).re =
    ((C.a (c.φ y) * C.b (c.φ y)) * (Thm21.Dg (pullMetric S.g₁ c.φ) y i k : ℂ)).re at hre
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Matrix.smul_apply,
    smul_eq_mul] using hre


omit [NeZero n] in
/-- Recover the metric scale and the power relating it to the density scale. -/
theorem n7_metric_scale_of_density_scale (hn : 2 ≤ n)
    {G H : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {ρ : ℝ} (hρ : 0 < ρ)
    (h : Real.sqrt H.det • H⁻¹ = ρ • (Real.sqrt G.det • G⁻¹)) :
    ∃ c > (0 : ℝ), H = c • G ∧ c ^ (n - 2) = ρ ^ 2 := by
  let JG := Real.sqrt G.det
  let JH := Real.sqrt H.det
  have hJG : 0 < JG := Real.sqrt_pos.2 hG.det_pos
  have hJH : 0 < JH := Real.sqrt_pos.2 hH.det_pos
  let c := JH / (ρ * JG)
  have hc : 0 < c := div_pos hJH (mul_pos hρ hJG)
  have hJh : JH = c * (ρ * JG) := (div_mul_cancel₀ _ (mul_pos hρ hJG).ne').symm
  have hInv : G⁻¹ = c • H⁻¹ := by
    change JH • H⁻¹ = ρ • (JG • G⁻¹) at h
    have e : (ρ * JG) • (c • H⁻¹) = (ρ * JG) • G⁻¹ := by
      rw [smul_comm (ρ * JG) c, smul_smul, ← hJh, ← smul_smul]
      exact h
    have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => (ρ * JG)⁻¹ • B) e
    simpa only [inv_smul_smul₀ (mul_pos hρ hJG).ne', eq_comm] using he
  have hScale : H = c • G := by
    calc
      H = H * (G⁻¹ * G) := by rw [Matrix.nonsing_inv_mul _ (Ne.isUnit hG.det_pos.ne'), Matrix.mul_one]
      _ = c • G := by
        rw [← Matrix.mul_assoc, hInv, Matrix.mul_smul, Matrix.mul_nonsing_inv _ (Ne.isUnit hH.det_pos.ne'),
          Matrix.smul_mul, Matrix.one_mul]
  refine ⟨c, hc, hScale, ?_⟩
  have hDet := congrArg Matrix.det hScale
  rw [Matrix.det_smul, Fintype.card_fin] at hDet
  have hPow : (c * (ρ * JG)) ^ 2 = c ^ n * JG ^ 2 := by
    rw [← hJh, Real.sq_sqrt hH.det_pos.le, Real.sq_sqrt hG.det_pos.le]
    exact hDet
  have hEq : c ^ (n - 2) * (c ^ 2 * JG ^ 2) = ρ ^ 2 * (c ^ 2 * JG ^ 2) := calc
    _ = c ^ n * JG ^ 2 := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
    _ = _ := by rw [← hPow]; ring
  exact mul_right_cancel₀ (mul_pos (pow_pos hc 2) (pow_pos hJG 2)).ne' hEq


local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Rr" => 𝓘(ℝ, ℝ)

theorem n7_metric_scale_of_match (hn : 2 ≤ n) {S : PreEnlarged n g g' Γ Δ ι A A' q q'}
    (C : N4Candidate S) {x : M} (hx : x ∈ C.W) :
    ∃ c > (0 : ℝ), c ^ (n - 2) = (C.a x * C.b x).re ^ 2 ∧
      ∀ v w : TangentSpace J x,
        S.g₂.inner (C.map x) (mfderiv J J C.map x v) (mfderiv J J C.map x w) =
          c * S.g₁.inner x v w := by
  obtain ⟨p, hp, _, hpW⟩ := GP.exists_patch (C.matchOn.sub hx) C.matchOn.isOpen hx
  rw [← hp] at hx ⊢
  let p' := n4_imagePatch C p hpW
  obtain ⟨c, hc, hSc, hPow⟩ := n7_metric_scale_of_density_scale hn
    (GP.pullMetric_posDef S.g₁ p p.zero_mem) (GP.pullMetric_posDef S.g₂ p' p.zero_mem)
    (C.matchOn.pos _ hx).2.2.1 (n7_principal_Dg_of_match C p hpW p.zero_mem)
  refine ⟨c, hc, hPow, ?_⟩
  let D : E n →L[ℝ] TangentSpace J (p.φ 0) := mfderiv Ie J p.φ 0
  let E' := mfderiv J J C.map (p.φ 0)
  have hDsurj : Function.Surjective D :=
    LinearMap.surjective_of_injective (f := D.toLinearMap) (GP.mfderiv_injective p p.zero_mem)
  have eD : mfderiv Ie J p'.φ 0 = E' ∘SL D := by
    exact mfderiv_comp 0
      ((C.matchOn.smooth.1.contMDiffAt (C.matchOn.isOpen.mem_nhds hx)).mdifferentiableAt (by simp))
      ((p.smooth.contMDiffAt (p.U.isOpen.mem_nhds p.zero_mem)).mdifferentiableAt (by simp))
  have hBasis (i j : Fin n) :
      S.g₂.inner (C.map (p.φ 0)) (E' (D (axis i))) (E' (D (axis j))) =
        c * S.g₁.inner (p.φ 0) (D (axis i)) (D (axis j)) := by
    have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) hSc
    change S.g₂.inner (C.map (p.φ 0))
      (mfderiv Ie J p'.φ 0 (axis i)) (mfderiv Ie J p'.φ 0 (axis j)) = _
      at he
    rw [eD] at he
    exact he
  intro v w
  obtain ⟨v', rfl⟩ := hDsurj v
  obtain ⟨w', rfl⟩ := hDsurj w
  have decomp (z : E n) : z = ∑ i : Fin n, z i • axis i := by
    ext k
    simp [axis, Pi.single_apply]
  let v₀ : E n := v'
  let w₀ : E n := w'
  change S.g₂.inner (C.map (p.φ 0)) (E' (D v₀)) (E' (D w₀)) =
    c * S.g₁.inner (p.φ 0) (D v₀) (D w₀)
  have hvD : D v₀ = ∑ i : Fin n, v₀ i • D (axis i) := by
    calc
      D v₀ = D (∑ i : Fin n, v₀ i • axis i) := congrArg D (decomp v₀)
      _ = _ := by simp only [map_sum, map_smul]
  have hwD : D w₀ = ∑ i : Fin n, w₀ i • D (axis i) := by
    calc
      D w₀ = D (∑ i : Fin n, w₀ i • axis i) := congrArg D (decomp w₀)
      _ = _ := by simp only [map_sum, map_smul]
  rw [hvD, hwD]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hBasis]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_left_comm c (w₀ i)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring


/-- Squared length of a real cotangent vector, read from its metric gradient. -/
def n7GradSq {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace n) P]
    [IsManifold (𝓡∂ n) ∞ P] (g : Metric n P) (r : P → ℝ) (p : P) : ℝ :=
  g.inner p (grad g r p) (grad g r p)

omit [MeasurableSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [BorelSpace M] in
theorem n7_gradSq_smooth (g : Metric n M) {r : M → ℝ} (hr : ContMDiff J Rr ∞ r) :
    ContMDiff J Rr ∞ (n7GradSq g r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact contMDiff_innerGrad g hr hr

omit [MeasurableSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [BorelSpace M] in
theorem n7_gradSq_pos (g : Metric n M) {r : M → ℝ} {p : M} (hr : mfderiv J Rr r p ≠ 0) :
    0 < n7GradSq g r p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  apply g.pos _ _
  intro h
  apply hr
  ext v
  have he := inner_grad_left g r p v
  rw [h, map_zero, zero_apply] at he
  exact he.symm

omit [MeasurableSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [BorelSpace M] in
private theorem n7_inner_grad_left (g : Metric n M) (u : M → ℝ) (x : M) (w : TangentSpace J x) :
    g.inner x (grad g u x) w = mfderiv J Rr u x w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact inner_grad_left g u x w

theorem n7_gradSq_scale_of_match (hn : 2 ≤ n) {S : PreEnlarged n g g' Γ Δ ι A A' q q'}
    (C : N4Candidate S) {x : M} (hx : x ∈ C.W) {r₁ : M → ℝ} {r₂ : N → ℝ}
    (_hr₁ : ContMDiffAt J Rr ∞ r₁ x) (hr₂ : ContMDiffAt J Rr ∞ r₂ (C.map x))
    (hR : r₁ =ᶠ[𝓝 x] r₂ ∘ C.map) :
    ∃ c > (0 : ℝ), c ^ (n - 2) = (C.a x * C.b x).re ^ 2 ∧
      n7GradSq S.g₁ r₁ x = c * n7GradSq S.g₂ r₂ (C.map x) := by
  obtain ⟨c, hc, hcp, hmet⟩ := n7_metric_scale_of_match hn C hx
  let D := mfderiv J J C.map x
  have hDg (v : TangentSpace J x) : D v = 0 → v = 0 := by
    intro hv
    by_contra hv'
    have he := hmet v v
    change S.g₂.inner (C.map x) (D v) (D v) = _ at he
    rw [hv, map_zero] at he
    exact (mul_pos hc (S.g₁.pos x v hv')).ne' he.symm
  have hDinj : Injective D := fun v w he => sub_eq_zero.mp (hDg (v - w) (by rw [map_sub, he, sub_self]))
  have hDsurj : Surjective D :=
    LinearMap.surjective_of_injective (f := D.toLinearMap) hDinj
  have hDer : mfderiv J Rr r₁ x = mfderiv J Rr r₂ (C.map x) ∘SL D := by
    rw [hR.mfderiv_eq (I := J) (I' := Rr), mfderiv_comp x (hr₂.mdifferentiableAt (by simp))
      ((C.matchOn.smooth.1.contMDiffAt (C.matchOn.isOpen.mem_nhds hx)).mdifferentiableAt (by simp))]
    rfl
  let w₁ := grad S.g₁ r₁ x
  let w₂ := grad S.g₂ r₂ (C.map x)
  have hGrad : D w₁ = c • w₂ := by
    suffices he : ∀ z, S.g₂.inner (C.map x) (D w₁ - c • w₂) z = 0 by
      by_contra hne
      exact (S.g₂.pos _ _ (sub_ne_zero.mpr hne)).ne' (he _)
    intro z
    obtain ⟨v, rfl⟩ := hDsurj z
    rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    have h := hmet w₁ v
    change S.g₂.inner (C.map x) (D w₁) (D v) = _ at h
    rw [h, n7_inner_grad_left, n7_inner_grad_left, hDer]
    exact sub_self _
  have he := hmet w₁ w₁
  change S.g₂.inner (C.map x) (D w₁) (D w₁) = c * n7GradSq S.g₁ r₁ x at he
  rw [hGrad] at he
  simp only [map_smul, smul_apply, smul_eq_mul] at he
  refine ⟨c, hc, hcp, mul_left_cancel₀ hc.ne' ?_⟩
  exact he.symm


omit [NeZero n] in
/-- The scale invariant in the manuscript, expressed with square roots and the
integer power (n-2) of squared differential length. -/
def n7NormalRatio (n : ℕ) (t : ℝ) (f h : ℂ) (Q : ℝ) : ℝ :=
  t * Real.sqrt (‖f * h‖ / Real.sqrt (Q ^ (n - 2)))

omit [NeZero n] in
theorem n7_normalRatio_eq_of_scaled (n : ℕ) {t₁ t₂ Q₁ Q₂ c : ℝ}
    {f₁ f₂ v₁ v₂ a b : ℂ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hQ₂ : 0 < Q₂)
    (hc : 0 < c) (hQ : Q₁ = c * Q₂)
    (hρ : 0 < (a * b).re) (hρim : (a * b).im = 0)
    (hpow : c ^ (n - 2) = (a * b).re ^ 2)
    (hf : (t₁ : ℂ) * f₁ = a * ((t₂ : ℂ) * f₂))
    (hv : (t₁ : ℂ) * v₁ = b * ((t₂ : ℂ) * v₂)) :
    n7NormalRatio n t₁ f₁ v₁ Q₁ = n7NormalRatio n t₂ f₂ v₂ Q₂ := by
  have hab : (a * b) = ((a * b).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hρim
  have hNorm : ‖a * b‖ = (a * b).re := by
    conv_lhs => rw [hab]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hN : t₁ ^ 2 * ‖f₁ * v₁‖ = (a * b).re * (t₂ ^ 2 * ‖f₂ * v₂‖) := by
    have h : ((t₁ : ℂ) ^ 2) * (f₁ * v₁) = (a * b) * (((t₂ : ℂ) ^ 2) * (f₂ * v₂)) := by
      linear_combination hv * ((t₁ : ℂ) * f₁) + hf * (b * ((t₂ : ℂ) * v₂))
    have he := congrArg norm h
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₁,
      abs_of_pos ht₂, hNorm] using he
  have hR : Real.sqrt (Q₁ ^ (n - 2)) = (a * b).re * Real.sqrt (Q₂ ^ (n - 2)) := by
    rw [hQ, mul_pow, Real.sqrt_mul (pow_nonneg hc.le _), hpow, Real.sqrt_sq hρ.le]
  have hR₀ : Real.sqrt (Q₂ ^ (n - 2)) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hQ₂ _)).ne'
  have hQ₁ : 0 < Q₁ := hQ.symm ▸ mul_pos hc hQ₂
  have hn₁ : 0 ≤ n7NormalRatio n t₁ f₁ v₁ Q₁ := mul_nonneg ht₁.le (Real.sqrt_nonneg _)
  have hn₂ : 0 ≤ n7NormalRatio n t₂ f₂ v₂ Q₂ := mul_nonneg ht₂.le (Real.sqrt_nonneg _)
  apply (pow_left_inj₀ hn₁ hn₂ (by norm_num : (2 : ℕ) ≠ 0)).mp
  unfold n7NormalRatio
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
    Real.sq_sqrt (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
    ← mul_div_assoc, ← mul_div_assoc, hN, hR]
  field_simp [hρ.ne', hR₀]


omit [NeZero n] in
def n7NormalRatioFactor (n : ℕ) (f h : ℂ) (Q : ℝ) : ℝ :=
  Real.sqrt (‖f * h‖ / Real.sqrt (Q ^ (n - 2)))

omit [NeZero n] in
theorem n7_normalRatioFactor_pos {n : ℕ} {f h : ℂ} {Q : ℝ}
    (hf : f ≠ 0) (hh : h ≠ 0) (hQ : 0 < Q) : 0 < n7NormalRatioFactor n f h Q :=
  Real.sqrt_pos.mpr (div_pos (norm_pos_iff.mpr (mul_ne_zero hf hh)) (Real.sqrt_pos.mpr (pow_pos hQ _)))

omit [MeasurableSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [BorelSpace M] in
theorem n7_normalRatioFactor_smoothAt {u v : M → ℂ} {Q : M → ℝ} {p : M}
    (hu : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ u p) (hv : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ v p)
    (hQ : ContMDiffAt J Rr ∞ Q p) (hu₀ : u p ≠ 0) (hv₀ : v p ≠ 0) (hQ₀ : 0 < Q p) :
    ContMDiffAt J Rr ∞ (fun x => n7NormalRatioFactor n (u x) (v x) (Q x)) p := by
  have hmC : ContDiff ℝ ∞ (fun y : ℂ × ℂ => y.1 * y.2) := contDiff_mul
  have hmR : ContDiff ℝ ∞ (fun y : ℝ × ℝ => y.1 * y.2) := contDiff_mul
  have hU : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun x => u x * v x) p :=
    hmC.contMDiff.contMDiffAt.comp p (hu.prodMk_space hv)
  have hNorm : ContMDiffAt J Rr ∞ (fun x => ‖u x * v x‖) p := by
    change ContMDiffAt J Rr ∞ ((fun z : ℂ => ‖z‖) ∘ (fun x => u x * v x)) p
    exact (contDiffAt_norm ℂ (mul_ne_zero hu₀ hv₀)).comp_contMDiffAt (f := fun x : M => u x * v x) hU
  have hSqrtQ : ContMDiffAt J Rr ∞ (fun x => Real.sqrt (Q x ^ (n - 2))) p := by
    have hs : ContDiffAt ℝ ∞ Real.sqrt (Q p ^ (n - 2)) := contDiffAt_id.sqrt (pow_pos hQ₀ _).ne'
    exact hs.comp_contMDiffAt (f := fun x : M => Q x ^ (n - 2)) (hQ.pow (n - 2))
  have hi : ContMDiffAt J Rr ∞ (fun x => (Real.sqrt (Q x ^ (n - 2)))⁻¹) p :=
    (contDiffAt_inv ℝ (Real.sqrt_pos.mpr (pow_pos hQ₀ (n - 2))).ne').comp_contMDiffAt (f := fun x : M => Real.sqrt (Q x ^ (n - 2))) hSqrtQ
  have hquot : ContMDiffAt J Rr ∞ (fun x => ‖u x * v x‖ / Real.sqrt (Q x ^ (n - 2))) p := by
    simpa only [div_eq_mul_inv, comp_def] using hmR.contMDiff.contMDiffAt.comp p (hNorm.prodMk_space hi)
  have hs : ContDiffAt ℝ ∞ Real.sqrt (‖u p * v p‖ / Real.sqrt (Q p ^ (n - 2))) :=
    contDiffAt_id.sqrt (div_pos (norm_pos_iff.mpr (mul_ne_zero hu₀ hv₀))
      (Real.sqrt_pos.mpr (pow_pos hQ₀ _))).ne'
  exact hs.comp_contMDiffAt (f := fun x : M => ‖u x * v x‖ / Real.sqrt (Q x ^ (n - 2))) hquot


omit [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace M] [MeasurableSpace N] [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ConnectedSpace M] [ConnectedSpace N] [BorelSpace M] [BorelSpace N] in
/-- A continuous map is smooth at a graph point if full-rank target observables
pull back smoothly there. The ambient inverse function theorem applies also
when the graph point lies on the model face. -/
theorem n7_smoothAt_of_observable {Φ : M → N} {p : M} (hΦ : ContinuousAt Φ p)
    {U : N → E n} (hPull : ContMDiffAt J Ie ∞ (U ∘ Φ) p)
    {F : E n → E n} (hF : ContDiffAt ℝ ∞ F (extChartAt J (Φ p) (Φ p)))
    (hAgree : F ∘ extChartAt J (Φ p) =ᶠ[𝓝 (Φ p)] U)
    {D : E n ≃L[ℝ] E n} (hD : HasFDerivAt F (D : E n →L[ℝ] E n) (extChartAt J (Φ p) (Φ p))) :
    ContMDiffAt J J ∞ Φ p := by
  let a := extChartAt J (Φ p) (Φ p)
  let inverse := hF.localInverse hD (by simp)
  have hInv : ContDiffAt ℝ ∞ inverse (F a) := hF.to_localInverse hD (by simp)
  have hEq : ∀ᶠ x in 𝓝 a, inverse (F x) = x :=
    (hF.hasStrictFDerivAt hD (by simp)).eventually_left_inverse
  have hpa : F a = U (Φ p) := hAgree.eq_of_nhds
  have hG : ContMDiffAt J Ie ∞ (inverse ∘ (U ∘ Φ)) p := by
    have hInv' : ContDiffAt ℝ ∞ inverse (U (Φ p)) := hpa ▸ hInv
    exact hInv'.comp_contMDiffAt (f := U ∘ Φ) hPull
  refine contMDiffAt_iff_target.mpr ⟨hΦ, hG.congr_of_eventuallyEq ?_⟩
  have he := (continuousAt_extChartAt (I := J) (Φ p)).comp hΦ
  filter_upwards [hΦ.tendsto hAgree, he.tendsto hEq] with x hx hx'
  change extChartAt J (Φ p) (Φ x) = inverse (U (Φ x))
  change F (extChartAt J (Φ p) (Φ x)) = U (Φ x) at hx
  exact hx ▸ hx'.symm

end LocalCalderon.Global

namespace LocalCalderon.Global

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

variable {n : ℕ} [NeZero n]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

variable {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
  {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
  {S : PreEnlarged n g g' Γ Δ ι A A' q q'}

abbrev N7MatchedTest (S : PreEnlarged n g g' Γ Δ ι A A' q q') :=
  N4SourcePair (n := n) S.c₁.E S.c₂.E S.θ

/-- The forward and transpose responses after division by their respective
manifold defining functions. Both identities use the same defining functions. -/
structure N7MatchedResponses (C : N4Candidate S) where
  t₁ : M → ℝ
  t₂ : N → ℝ
  t₁_smooth : ContMDiff J Rr ∞ t₁
  t₂_smooth : ContMDiff J Rr ∞ t₂
  t₁_zero : EqOn t₁ 0 ((J).boundary M)
  t₂_zero : EqOn t₂ 0 ((J).boundary N)
  t₁_positive : ∀ x ∈ (J).interior M, 0 < t₁ x
  t₂_positive : ∀ x ∈ (J).interior N, 0 < t₂ x
  t₁_simple : ∀ x ∈ (J).boundary M, mfderiv J Rr t₁ x ≠ 0
  t₂_simple : ∀ x ∈ (J).boundary N, mfderiv J Rr t₂ x ≠ 0
  u₁ : N7MatchedTest S → smoothScalars n M
  u₂ : N7MatchedTest S → smoothScalars n N
  v₁ : N7MatchedTest S → smoothScalars n M
  v₂ : N7MatchedTest S → smoothScalars n N
  forward : ∀ f x, x ∈ C.W →
    (t₁ x : ℂ) * (u₁ f : M → ℂ) x =
      C.a x * ((t₂ (C.map x) : ℂ) * (u₂ f : N → ℂ) (C.map x))
  transpose : ∀ f x, x ∈ C.W →
    (t₁ x : ℂ) * (v₁ f : M → ℂ) x =
      C.b x * ((t₂ (C.map x) : ℂ) * (v₂ f : N → ℂ) (C.map x))
  forward₁ : ∃ R : smoothScalars n M →ₗ[ℂ] smoothScalars n M,
    (∀ F, WeakDirichlet S.g₁ S.μ₁ S.A₁ S.q₁ (R F : M → ℂ) (dform (R F : M → ℂ)) F) ∧
    ∀ f x, (R f.F₁ : M → ℂ) x = (t₁ x : ℂ) * (u₁ f : M → ℂ) x
  forward₂ : ∃ R : smoothScalars n N →ₗ[ℂ] smoothScalars n N,
    (∀ F, WeakDirichlet S.g₂ S.μ₂ S.A₂ S.q₂ (R F : N → ℂ) (dform (R F : N → ℂ)) F) ∧
    ∀ f x, (R f.F₂ : N → ℂ) x = (t₂ x : ℂ) * (u₂ f : N → ℂ) x
  transpose₁ : ∃ R : smoothScalars n M →ₗ[ℂ] smoothScalars n M,
    (∀ F, WeakDirichlet S.g₁ S.μ₁ (-S.A₁) S.q₁ (R F : M → ℂ) (dform (R F : M → ℂ)) F) ∧
    ∀ f x, (R f.F₁ : M → ℂ) x = (t₁ x : ℂ) * (v₁ f : M → ℂ) x
  transpose₂ : ∃ R : smoothScalars n N →ₗ[ℂ] smoothScalars n N,
    (∀ F, WeakDirichlet S.g₂ S.μ₂ (-S.A₂) S.q₂ (R F : N → ℂ) (dform (R F : N → ℂ)) F) ∧
    ∀ f x, (R f.F₂ : N → ℂ) x = (t₂ x : ℂ) * (v₂ f : N → ℂ) x

theorem n7_exists_matched_responses (C : N4Candidate S)
    {G₁ : M × M → ℂ} {G₂ : N × N → ℂ}
    (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁) (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂)
    (hcap : ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (S.c₁.E ×ˢ S.c₁.E),
      G₁ z = G₂ (S.θ z.1, S.θ z.2)) : Nonempty (N7MatchedResponses C) := by
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  have : IsFiniteMeasure S.μ₂ := S.vol₂.isFiniteMeasure
  have hq₁ : MemLp S.q₁ ⊤ S.μ₁ :=
    S.smooth.2.2.1.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq₂ : MemLp S.q₂ ⊤ S.μ₂ :=
    S.smooth.2.2.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha₁ : SmoothForm (-S.A₁) := fun p i => (S.smooth.1 p i).neg
  have ha₂ : SmoothForm (-S.A₂) := fun p i => (S.smooth.2.1 p i).neg
  have hinj₁ := (dirichlet_solvable n M S.vol₁ S.smooth.1 hq₁ S.inj₁).1
  have hinj₂ := (dirichlet_solvable n N S.vol₂ S.smooth.2.1 hq₂ S.inj₂).1
  obtain ⟨t₁, ht₁, ht₁₀, ht₁p, ht₁d⟩ := n7_exists_defining_function S.vol₁
    S.c₁.isOpen_E S.c₁.isConnected_E.nonempty S.c₁.E_interior
  obtain ⟨t₂, ht₂, ht₂₀, ht₂p, ht₂d⟩ := n7_exists_defining_function S.vol₂
    S.c₂.isOpen_E S.c₂.isConnected_E.nonempty S.c₂.E_interior
  obtain ⟨R₁, hR₁⟩ := exists_smoothDirichletResponse S.vol₁ S.smooth.1 S.smooth.2.2.1 S.inj₁
  obtain ⟨R₂, hR₂⟩ := exists_smoothDirichletResponse S.vol₂ S.smooth.2.1 S.smooth.2.2.2 S.inj₂
  obtain ⟨Q₁, hQ₁⟩ := exists_smoothDirichletResponse S.vol₁ ha₁ S.smooth.2.2.1 hinj₁
  obtain ⟨Q₂, hQ₂⟩ := exists_smoothDirichletResponse S.vol₂ ha₂ S.smooth.2.2.2 hinj₂
  obtain ⟨I₁, hI₁, _⟩ := n7_exists_divided_response_family S.vol₁ S.smooth.1 S.smooth.2.2.1
    R₁ hR₁ ht₁ ht₁₀ ht₁p ht₁d
  obtain ⟨I₂, hI₂, _⟩ := n7_exists_divided_response_family S.vol₂ S.smooth.2.1 S.smooth.2.2.2
    R₂ hR₂ ht₂ ht₂₀ ht₂p ht₂d
  obtain ⟨J₁, hJ₁, _⟩ := n7_exists_divided_response_family S.vol₁ ha₁ S.smooth.2.2.1
    Q₁ hQ₁ ht₁ ht₁₀ ht₁p ht₁d
  obtain ⟨J₂, hJ₂, _⟩ := n7_exists_divided_response_family S.vol₂ ha₂ S.smooth.2.2.2
    Q₂ hQ₂ ht₂ ht₂₀ ht₂p ht₂d
  have hs₁ (f : N7MatchedTest S) : support (f.F₁ : M → ℂ) ⊆ S.c₁.E := (subset_tsupport _).trans f.supp₁
  have hs₂ (f : N7MatchedTest S) : support (f.F₂ : N → ℂ) ⊆ S.c₂.E := (subset_tsupport _).trans f.supp₂
  have hF₁ (f : N7MatchedTest S) : MemLp (f.F₁ : M → ℂ) 2 S.μ₁ :=
    f.F₁.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF₂ (f : N7MatchedTest S) : MemLp (f.F₂ : N → ℂ) 2 S.μ₂ :=
    f.F₂.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨⟨t₁, t₂, ht₁, ht₂, ht₁₀, ht₂₀, ht₁p, ht₂p, ht₁d, ht₂d,
    fun f => I₁ f.F₁, fun f => I₂ f.F₂, fun f => J₁ f.F₁, fun f => J₂ f.F₂, ?_, ?_,
    ⟨R₁, hR₁, fun f => hI₁ f.F₁⟩, ⟨R₂, hR₂, fun f => hI₂ f.F₂⟩,
    ⟨Q₁, hQ₁, fun f => hJ₁ f.F₁⟩, ⟨Q₂, hQ₂, fun f => hJ₂ f.F₂⟩⟩⟩
  · intro f x hx
    have he := n4_cap_response_from_kernel S hcap (hs₁ f) (hs₂ f) f.agree
      (R₁ f.F₁).2.continuous (R₂ f.F₂).2.continuous
      (h₁.forward _ (hF₁ f) _ _ (hR₁ f.F₁)) (h₂.forward _ (hF₂ f) _ _ (hR₂ f.F₂))
    have hm := n4_match_forward C f.F₁.2 f.F₂.2 (R₁ f.F₁).2 (R₂ f.F₂).2
      (hR₁ f.F₁) (hR₂ f.F₂) (hs₁ f) (hs₂ f) f.agree he hx
    exact (hI₁ f.F₁ x).symm.trans (hm.trans (congrArg (C.a x * ·) (hI₂ f.F₂ (C.map x))))
  · intro f x hx
    have he := n4_cap_response_from_kernel S
      (K₁ := fun z => G₁ (z.2, z.1)) (K₂ := fun z => G₂ (z.2, z.1))
      (n4_cap_kernel_swap S hcap) (hs₁ f) (hs₂ f) f.agree
      (Q₁ f.F₁).2.continuous (Q₂ f.F₂).2.continuous
      (h₁.transpose _ (hF₁ f) _ _ (hQ₁ f.F₁)) (h₂.transpose _ (hF₂ f) _ _ (hQ₂ f.F₂))
    have hm := n4_match_transpose C (Q₁ f.F₁).2 (Q₂ f.F₂).2
      (hQ₁ f.F₁) (hQ₂ f.F₂) (hs₁ f) (hs₂ f) f.agree he hx
    exact (hJ₁ f.F₁ x).symm.trans (hm.trans (congrArg (C.b x * ·) (hJ₂ f.F₂ (C.map x))))


/-- Local positive factors multiplying the defining functions to give the
same observable on the closed graph. -/
structure N7LocalLevels {C : N4Candidate S} (D : N7MatchedResponses C) (z : M × N) where
  U : Set M
  V : Set N
  P : M → ℝ
  Q : N → ℝ
  openU : IsOpen U
  openV : IsOpen V
  memU : z.1 ∈ U
  memV : z.2 ∈ V
  smoothP : ContMDiffOn J Rr ∞ P U
  smoothQ : ContMDiffOn J Rr ∞ Q V
  posP : ∀ x ∈ U, 0 < P x
  posQ : ∀ y ∈ V, 0 < Q y
  level_agree : ∀ w ∈ closure (n7Graph C.W C.map), w.1 ∈ U → w.2 ∈ V →
    D.t₁ w.1 * P w.1 = D.t₂ w.2 * Q w.2

/-- A matched noncritical ratio and two nonzero reference responses yield
the manuscript's common normal observable. -/
theorem n7_local_levels_of_ratio {C : N4Candidate S} (D : N7MatchedResponses C)
    (hn : 2 ≤ n) {z : M × N} (f h : N7MatchedTest S)
    (hf₁ : (D.u₁ f : M → ℂ) z.1 ≠ 0) (hf₂ : (D.u₂ f : N → ℂ) z.2 ≠ 0)
    (hh₁ : (D.v₁ h : M → ℂ) z.1 ≠ 0) (hh₂ : (D.v₂ h : N → ℂ) z.2 ≠ 0)
    {r₁ : M → ℝ} {r₂ : N → ℝ} (hr₁ : ContMDiff J Rr ∞ r₁) (hr₂ : ContMDiff J Rr ∞ r₂)
    (hg₁ : 0 < n7GradSq S.g₁ r₁ z.1) (hg₂ : 0 < n7GradSq S.g₂ r₂ z.2)
    {U₀ : Set M} {V₀ : Set N} (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀)
    (hu₀ : z.1 ∈ U₀) (hv₀ : z.2 ∈ V₀)
    (he : ∀ x ∈ C.W, x ∈ U₀ → C.map x ∈ V₀ → r₁ x = r₂ (C.map x)) :
    Nonempty (N7LocalLevels D z) := by
  let f₁ : M → ℂ := D.u₁ f
  let f₂ : N → ℂ := D.u₂ f
  let v₁ : M → ℂ := D.v₁ h
  let v₂ : N → ℂ := D.v₂ h
  let Q₁ := n7GradSq S.g₁ r₁
  let Q₂ := n7GradSq S.g₂ r₂
  let U := U₀ ∩ {x | f₁ x ≠ 0} ∩ {x | v₁ x ≠ 0} ∩ {x | 0 < Q₁ x}
  let V := V₀ ∩ {x | f₂ x ≠ 0} ∩ {x | v₂ x ≠ 0} ∩ {x | 0 < Q₂ x}
  let P := fun x => n7NormalRatioFactor n (f₁ x) (v₁ x) (Q₁ x)
  let Q := fun x => n7NormalRatioFactor n (f₂ x) (v₂ x) (Q₂ x)
  have hQ₁ := n7_gradSq_smooth S.g₁ hr₁
  have hQ₂ := n7_gradSq_smooth S.g₂ hr₂
  have hU : IsOpen U := ((hU₀.inter (isOpen_ne_fun (D.u₁ f).2.continuous continuous_const)).inter
    (isOpen_ne_fun (D.v₁ h).2.continuous continuous_const)).inter (isOpen_lt continuous_const hQ₁.continuous)
  have hV : IsOpen V := ((hV₀.inter (isOpen_ne_fun (D.u₂ f).2.continuous continuous_const)).inter
    (isOpen_ne_fun (D.v₂ h).2.continuous continuous_const)).inter (isOpen_lt continuous_const hQ₂.continuous)
  have hP : ContMDiffOn J Rr ∞ P U := fun x hx =>
    (n7_normalRatioFactor_smoothAt (D.u₁ f).2.contMDiffAt (D.v₁ h).2.contMDiffAt hQ₁.contMDiffAt
      hx.1.1.2 hx.1.2 hx.2).contMDiffWithinAt
  have hQ : ContMDiffOn J Rr ∞ Q V := fun x hx =>
    (n7_normalRatioFactor_smoothAt (D.u₂ f).2.contMDiffAt (D.v₂ h).2.contMDiffAt hQ₂.contMDiffAt
      hx.1.1.2 hx.1.2 hx.2).contMDiffWithinAt
  refine ⟨⟨U, V, P, Q, hU, hV, ⟨⟨⟨hu₀, hf₁⟩, hh₁⟩, hg₁⟩, ⟨⟨⟨hv₀, hf₂⟩, hh₂⟩, hg₂⟩,
    hP, hQ, fun x hx => n7_normalRatioFactor_pos hx.1.1.2 hx.1.2 hx.2,
    fun x hx => n7_normalRatioFactor_pos hx.1.1.2 hx.1.2 hx.2, ?_⟩⟩
  intro w hw hwU hwV
  refine n7_eq_on_closedGraph_of_neighborhood hU hV
    (D.t₁_smooth.continuous.continuousOn.mul hP.continuousOn)
    (D.t₂_smooth.continuous.continuousOn.mul hQ.continuousOn) ?_ hw hwU hwV
  intro x hxW hxU hxV
  have hΦc := C.matchOn.smooth.1.continuousOn.continuousAt (C.matchOn.isOpen.mem_nhds hxW)
  have he' : r₁ =ᶠ[𝓝 x] r₂ ∘ C.map := by
    filter_upwards [C.matchOn.isOpen.mem_nhds hxW, hU.mem_nhds hxU,
      hΦc.eventually_mem (hV.mem_nhds hxV)] with y hyW hyU hyV
    exact he y hyW hyU.1.1.1 hyV.1.1.1
  obtain ⟨c, hc, hp, hg⟩ := n7_gradSq_scale_of_match hn C hxW hr₁.contMDiffAt hr₂.contMDiffAt he'
  exact n7_normalRatio_eq_of_scaled n (D.t₁_positive x (C.matchOn.sub hxW))
    (D.t₂_positive (C.map x) (C.matchOn.image (mem_image_of_mem _ hxW))) hxV.2 hc hg
    (C.matchOn.pos x hxW).2.2.1 (C.matchOn.pos x hxW).2.2.2 hp
    (D.forward f x hxW) (D.transpose h x hxW)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [BorelSpace N] in
theorem N7LocalLevels.interior_iff {C : N4Candidate S} {D : N7MatchedResponses C}
    {z : M × N} (L : N7LocalLevels D z) (hz : z ∈ closure (n7Graph C.W C.map)) :
    z.1 ∈ (J).interior M ↔ z.2 ∈ (J).interior N := by
  have he := L.level_agree z hz L.memU L.memV
  constructor
  · intro hx
    by_contra hy
    have hy' : z.2 ∈ (J).boundary N := (J).compl_interior (M := N) ▸
      (show z.2 ∈ ((J).interior N)ᶜ from hy)
    have hp := mul_pos (D.t₁_positive z.1 hx) (L.posP z.1 L.memU)
    rw [show D.t₂ z.2 = 0 from D.t₂_zero hy', zero_mul] at he
    exact hp.ne' he
  · intro hy
    by_contra hx
    have hx' : z.1 ∈ (J).boundary M := (J).compl_interior (M := M) ▸
      (show z.1 ∈ ((J).interior M)ᶜ from hx)
    have hp := mul_pos (D.t₂_positive z.2 hy) (L.posQ z.2 L.memV)
    rw [show D.t₁ z.1 = 0 from D.t₁_zero hx', zero_mul] at he
    exact hp.ne' he.symm


omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [BorelSpace N] in
open scoped Classical in
/-- Given the smooth compact identification, the common local levels cancel
the vanishing defining functions in a response ratio. -/
theorem n7_extend_gauge_of_levels {C : N4Candidate S} (D : N7MatchedResponses C)
    {e : M ≃ₜ N} (he : ContMDiff J J ∞ e) (heW : EqOn e C.map C.W) (hW : Dense C.W)
    (heG : ∀ x, (x, e x) ∈ closure (n7Graph C.W C.map))
    (hL : ∀ z ∈ closure (n7Graph C.W C.map), Nonempty (N7LocalLevels D z))
    {a : M → ℂ} {r : N7MatchedTest S → smoothScalars n M} {s : N7MatchedTest S → smoothScalars n N}
    (hr : ∀ x, ∃ f, (r f : M → ℂ) x ≠ 0) (hs : ∀ y, ∃ f, (s f : N → ℂ) y ≠ 0)
    (hR : ∀ f x, x ∈ C.W →
      (D.t₁ x : ℂ) * (r f : M → ℂ) x =
        a x * ((D.t₂ (C.map x) : ℂ) * (s f : N → ℂ) (C.map x))) :
    ∃ a' : M → ℂ, ContMDiff J Cc ∞ a' ∧ EqOn a' a C.W ∧ ∀ x, a' x ≠ 0 := by
  have hScaled : ∀ x ∈ C.W, ∀ f,
      (r f : M → ℂ) x = (a x * (D.t₂ (C.map x) : ℂ) / (D.t₁ x : ℂ)) * (s f : N → ℂ) (C.map x) := by
    intro x hx f
    have ht₁ := Complex.ofReal_ne_zero.mpr (D.t₁_positive x (C.matchOn.sub hx)).ne'
    rw [div_mul_eq_mul_div, eq_div_iff ht₁, mul_comm ((r f : M → ℂ) x), hR f x hx]
    ring
  apply n7_extend_nonzero_of_local hW
  intro p
  let z : M × N := (p, e p)
  obtain ⟨L⟩ := hL z (heG p)
  obtain ⟨c, hc, hcs⟩ := n7_closedGraph_scaled
    (fun f => (r f).2.continuous) (fun f => (s f).2.continuous) hr hs hScaled (heG p)
  obtain ⟨f, hf⟩ := hs (e p)
  have hrp : (r f : M → ℂ) p ≠ 0 := by
    change (s f : N → ℂ) (e p) ≠ 0 at hf
    exact (hcs f).trans_ne (mul_ne_zero hc hf)
  let U := L.U ∩ e ⁻¹' L.V ∩ {x | (r f : M → ℂ) x ≠ 0} ∩ {x | (s f : N → ℂ) (e x) ≠ 0}
  have hU : IsOpen U := (((L.openU.inter (L.openV.preimage e.continuous)).inter
    (isOpen_ne_fun (r f).2.continuous continuous_const)).inter
    (isOpen_ne_fun ((s f).2.continuous.comp e.continuous) continuous_const))
  have hpU : p ∈ U := ⟨⟨⟨L.memU, L.memV⟩, hrp⟩, hf⟩
  let a' := fun x => ((L.Q (e x) : ℂ) * (r f : M → ℂ) x) /
    ((L.P x : ℂ) * (s f : N → ℂ) (e x))
  have hP : ContMDiffOn J Cc ∞ (fun x => (L.P x : ℂ)) U :=
    Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn (L.smoothP.mono (fun _ hx => hx.1.1.1))
  have hQ : ContMDiffOn J Cc ∞ (fun x => (L.Q (e x) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn
      (L.smoothQ.comp he.contMDiffOn (fun _ hx => hx.1.1.2))
  refine ⟨U, hU, hpU, a', ?_, ?_, ?_⟩
  · intro x hx
    have hnum := n7_smooth_complex_mul_at (hQ.contMDiffAt (hU.mem_nhds hx)) (r f).2.contMDiffAt
    have hden := n7_smooth_complex_mul_at (hP.contMDiffAt (hU.mem_nhds hx))
      ((s f).2.contMDiffAt.comp x he.contMDiffAt)
    exact (n7_smooth_complex_div_at hnum hden (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (L.posP x hx.1.1.1).ne') hx.2)).contMDiffWithinAt
  · rintro x ⟨hxU, hxW⟩
    have hLoc := L.level_agree (x, e x) (heG x) hxU.1.1.1 hxU.1.1.2
    have hLocC := congrArg Complex.ofReal hLoc
    simp only [Complex.ofReal_mul] at hLocC
    have hRx := hR f x hxW
    have ht₀ := Complex.ofReal_ne_zero.mpr (D.t₁_positive x (C.matchOn.sub hxW)).ne'
    have hden := mul_ne_zero (Complex.ofReal_ne_zero.mpr (L.posP x hxU.1.1.1).ne') hxU.2
    change ((L.Q (e x) : ℂ) * (r f : M → ℂ) x) / ((L.P x : ℂ) * (s f : N → ℂ) (e x)) = a x
    rw [div_eq_iff hden]
    apply mul_left_cancel₀ ht₀
    rw [← heW hxW] at hRx
    linear_combination (L.Q (e x) : ℂ) * hRx - (a x * (s f : N → ℂ) (e x)) * hLocC
  · exact div_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (L.posQ (e p) L.memV).ne') hrp)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (L.posP p L.memU).ne') hf)

local notation "Ie" => 𝓘(ℝ, E n)

/-- Full-rank local observables whose pullback along a continued match is smooth. -/
def N7SmoothObservables (Φ : M → N) (p : M) : Prop :=
  ∃ U : N → E n, ContMDiffAt J Ie ∞ (U ∘ Φ) p ∧
    ∃ F : E n → E n, ContDiffAt ℝ ∞ F (extChartAt J (Φ p) (Φ p)) ∧
      (F ∘ extChartAt J (Φ p) =ᶠ[𝓝 (Φ p)] U) ∧
      ∃ D : E n ≃L[ℝ] E n, HasFDerivAt F (D : E n →L[ℝ] E n) (extChartAt J (Φ p) (Φ p))

theorem N7SmoothObservables.smoothAt {Φ : M → N} {p : M} (h : N7SmoothObservables (n := n) Φ p)
    (hΦ : ContinuousAt Φ p) : ContMDiffAt J J ∞ Φ p := by
  obtain ⟨U, hp, F, hF, he, D, hD⟩ := h
  exact n7_smoothAt_of_observable hΦ hp hF he hD

/-- Topological and geometric completion of an interior match, given the
response separation and the boundary observables. -/
theorem n7_match_boundary_of_response_geometry
    {Φ : M → N} {a b : M → ℂ} (hm : MatchOn S ((J).interior M) Φ a b)
    (D : N7MatchedResponses (⟨_, Φ, a, b, hm⟩ : N4Candidate S))
    (hu₁ : N4Separates univ (fun f => (D.u₁ f : M → ℂ)))
    (hu₂ : N4Separates univ (fun f => (D.u₂ f : N → ℂ)))
    (hv₁ : ∀ x, ∃ f, (D.v₁ f : M → ℂ) x ≠ 0)
    (hv₂ : ∀ x, ∃ f, (D.v₂ f : N → ℂ) x ≠ 0)
    (hLevels : ∀ z ∈ closure (n7Graph ((J).interior M) Φ), Nonempty (N7LocalLevels D z))
    (hCharts : ∀ e : M ≃ₜ N, EqOn e Φ ((J).interior M) →
      (∀ x, (x, e x) ∈ closure (n7Graph ((J).interior M) Φ)) →
      (∀ p ∈ (J).boundary M, N7SmoothObservables (n := n) e p) ∧
      (∀ q ∈ (J).boundary N, N7SmoothObservables (n := n) e.symm q)) :
    ∃ (Φ' : M ≃ₘ⟮J, J⟯ N) (a' b' : M → ℂ), EqOn Φ' Φ ((J).interior M) ∧
      EqOn a' a ((J).interior M) ∧ EqOn b' b ((J).interior M) ∧
      ContMDiff J Cc ∞ a' ∧ ContMDiff J Cc ∞ b' ∧ ∀ x, a' x ≠ 0 ∧ b' x ≠ 0 := by
  let W := (J).interior M
  let V := (J).interior N
  let C : N4Candidate S := ⟨W, Φ, a, b, hm⟩
  have hV : IsConnected V := isConnected_interior n N
  have hDW : Dense W := (J).dense_interior_of_finiteDimensional
  have hDV : Dense V := (J).dense_interior_of_finiteDimensional
  have hScaled : ∀ x ∈ W, ∀ f,
      (D.u₁ f : M → ℂ) x = (a x * (D.t₂ (Φ x) : ℂ) / (D.t₁ x : ℂ)) * (D.u₂ f : N → ℂ) (Φ x) := by
    intro x hx f
    have ht₁ := Complex.ofReal_ne_zero.mpr (D.t₁_positive x hx).ne'
    rw [div_mul_eq_mul_div, eq_div_iff ht₁, mul_comm ((D.u₁ f : M → ℂ) x), D.forward f x hx]
    ring
  obtain ⟨hInj₁, hInj₂⟩ := n7_closedGraph_injective (fun f => (D.u₁ f).2.continuous)
    (fun f => (D.u₂ f).2.continuous) hu₁ hu₂ hScaled
  have hImage : Φ '' W = V := n7_match_image_eq_of_type hm.isConnected.nonempty hV hm.isOpen_image hm.image
    (fun z hz => (hLevels z hz).some.interior_iff hz |>.mpr) hInj₁
  obtain ⟨e, heW, heG⟩ := n7_homeomorph_of_closedGraph hDW (hImage.symm ▸ hDV) hInj₁ hInj₂
  obtain ⟨hCh₁, hCh₂⟩ := hCharts e heW heG
  have hES : ContMDiff J J ∞ e := by
    intro x
    by_cases hx : x ∈ W
    · exact (hm.smooth.1.contMDiffAt (hm.isOpen.mem_nhds hx)).congr_of_eventuallyEq
        (by filter_upwards [hm.isOpen.mem_nhds hx] with y hy; exact heW hy)
    · exact (hCh₁ x (by rwa [← (J).compl_interior])).smoothAt e.continuous.continuousAt
  have hEinv : ContMDiff J J ∞ e.symm := by
    obtain ⟨ψ, hψ, hψL⟩ := hm.inv
    have hψe : EqOn e.symm ψ V := by
      intro y hy
      have hyI : y ∈ Φ '' W := hImage.symm ▸ hy
      obtain ⟨x, hx, rfl⟩ := hyI
      rw [← heW hx, e.symm_apply_apply, heW hx, hψL hx]
    intro y
    by_cases hy : y ∈ V
    · have hvOpen : IsOpen V := hImage ▸ hm.isOpen_image
      have hψ' : ContMDiffOn J J ∞ ψ V := hImage ▸ hψ
      exact (hψ'.contMDiffAt (hvOpen.mem_nhds hy)).congr_of_eventuallyEq
        (by filter_upwards [hvOpen.mem_nhds hy] with x hx; exact hψe hx)
    · exact (hCh₂ y (by rwa [← (J).compl_interior])).smoothAt e.symm.continuous.continuousAt
  obtain ⟨a', ha', haW, ha₀⟩ := n7_extend_gauge_of_levels (C := C) D hES heW hDW heG
    hLevels (fun x => hu₁.1 x (mem_univ _)) (fun y => hu₂.1 y (mem_univ _)) D.forward
  obtain ⟨b', hb', hbW, hb₀⟩ := n7_extend_gauge_of_levels (C := C) D hES heW hDW heG
    hLevels hv₁ hv₂ D.transpose
  let e' : M ≃ₘ⟮J, J⟯ N := ⟨e.toEquiv, hES, hEinv⟩
  exact ⟨e', a', b', heW, haW, hbW, ha', hb', fun x => ⟨ha₀ x, hb₀ x⟩⟩

end LocalCalderon.Global
