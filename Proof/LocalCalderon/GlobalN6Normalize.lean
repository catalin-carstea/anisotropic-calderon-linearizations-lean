module

public import Proof.LocalCalderon.Thm21Defs
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.GlobalN4Response
import Proof.LocalCalderon.GlobalPatchBasic
import Proof.LocalCalderon.ENodeE6Alg
import Proof.LocalCalderon.GlobalN4Density

@[expose] public section
noncomputable section

namespace LocalCalderon.Global

open Set Filter TopologicalSpace MeasureTheory _root_.LocalCalderon.Thm21
open scoped ContDiff Topology

variable {n : ℕ}

/-- The divergence-form drift associated with the nondivergence coefficients. -/
def n6Drift (L : Op n) (x : E n) (k : Fin n) : ℂ :=
  L.b x k + ∑ i, d1 (fun z => L.a z i k) i x

theorem n6_drift_smooth {U : Opens (E n)} {L : Op n}
    (hA : ∀ i k, ContDiffOn ℝ ∞ (fun x => L.a x i k) U)
    (hB : ∀ k, ContDiffOn ℝ ∞ (fun x => L.b x k) U) (k : Fin n) :
    ContDiffOn ℝ ∞ (fun x => n6Drift L x k) U := by
  exact (hB k).add (ContDiffOn.sum fun i _ => PU.contDiffOn_d1 U.isOpen (hA i k) i)

/-- An operator which annihilates constants on both sides has no potential and
its divergence-form drift has zero divergence. -/
theorem n6_balanced_drift {U : Opens (E n)} {L : Op n}
    (hA : ∀ i k, ContDiffOn ℝ ∞ (fun x => L.a x i k) U)
    (hB : ∀ k, ContDiffOn ℝ ∞ (fun x => L.b x k) U)
    {x : E n} (hx : x ∈ U)
    (hc : L.app (fun _ => 1) x = 0) (hT : L.appT (fun _ => 1) x = 0) :
    L.c x = 0 ∧ ∑ k, d1 (fun z => n6Drift L z k) k x = 0 := by
  have hC : L.c x = 0 := by simpa [Op.app, Op.jet] using hc
  refine ⟨hC, ?_⟩
  have hD i k := (hA i k).contDiffAt (U.isOpen.mem_nhds hx)
  have hsum (k : Fin n) :
      d1 (fun z => n6Drift L z k) k x =
        d1 (fun z => L.b z k) k x + ∑ i, d2 (fun z => L.a z i k) i k x := by
    have hdiff (i : Fin n) := ((PU.contDiffOn_d1 U.isOpen (hA i k) i).contDiffAt
      (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
    unfold n6Drift
    rw [IH.d1_add (((hB k).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp))
      (DifferentiableAt.fun_sum fun i _ => hdiff i), PU.d1_finsum _ (fun i _ => hdiff i)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => PU.d2_symm ((hD i k).of_le (by simp)) k i
  simp only [Op.appT, mul_one, hC, add_zero] at hT
  rw [Finset.sum_congr rfl fun k _ => hsum k, Finset.sum_add_distrib, Finset.sum_comm]
  linear_combination -hT

/-- The operator obtained by placing the two nonvanishing reference solutions
on the input and output sides. -/
def n6ReferenceOp (L : Op n) (k l : E n → ℂ) : Op n where
  a x := (l x * k x) • L.a x
  b x i := l x * (k x * L.b x i -
    (∑ j, L.a x i j * d1 k j x) - ∑ j, L.a x j i * d1 k j x)
  c x := l x * L.app k x

theorem n6_reference_app (L : Op n) {k l u : E n → ℂ} {x : E n}
    (hk : ContDiffAt ℝ 2 k x) (hu : ContDiffAt ℝ 2 u x) :
    (n6ReferenceOp L k l).app u x = l x * L.app (fun y => k y * u y) x := by
  rw [PU.Op.app_eq_d _ hu, PU.Op.app_eq_d _ (hk.mul hu)]
  simp only [n6ReferenceOp, PU.Op.app_eq_d _ hk, Matrix.smul_apply, smul_eq_mul, PU.d2_mul hk hu,
    IH.d1_mul (hk.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num)),
    Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg]
  rw [Finset.sum_comm (f := fun i j => l x * (L.a x j i * d1 k j x) * d1 u i x)]
  simp only [mul_assoc, mul_left_comm (k x)]
  ring_nf
  have e (f g : Fin n → Fin n → ℂ) (h : ∀ i j, f i j = g i j) :
      (∑ i, ∑ j, f i j) = ∑ i, ∑ j, g i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
  rw [e (fun i j => l x * L.a x i j * k x * d2 u i j x)
    (fun i j => l x * k x * L.a x i j * d2 u i j x) (fun _ _ => by ring),
    e (fun i j => l x * L.a x i j * d2 k i j x * u x)
    (fun i j => l x * u x * L.a x i j * d2 k i j x) (fun _ _ => by ring)]
  ring

/-- Scaling a real metric by the reference-product weight scales its density
matrix by the absolute value of the reference product. -/
theorem n6_scaled_density (hn : 3 ≤ n) {g : E n → Matrix (Fin n) (Fin n) ℝ}
    {s : E n → ℝ} {x : E n} (hs : 0 < s x) (hg : (g x).PosDef) :
    Dg (fun y => s y ^ (2 / ((n : ℝ) - 2)) • g y) x = s x • Dg g x := by
  let t := s x ^ (2 / ((n : ℝ) - 2))
  have ht : 0 < t := Real.rpow_pos_of_pos hs _
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  let _ : Invertible t := invertibleOfNonzero ht.ne'
  have hpower : t ^ ((n : ℝ) / 2) * t⁻¹ = s x := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
    change (s x ^ (2 / ((n : ℝ) - 2))) ^ ((n : ℝ) / 2 + -1) = s x
    rw [← Real.rpow_mul hs.le, show 2 / ((n : ℝ) - 2) * ((n : ℝ) / 2 + -1) = 1 by
      field_simp [sub_ne_zero.mpr hn'.ne']
      ring, Real.rpow_one]
  change Real.sqrt (t • g x).det • (t • g x)⁻¹ =
    s x • (Real.sqrt (g x).det • (g x)⁻¹)
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
    invOf_eq_inv, Real.sqrt_mul (pow_nonneg ht.le _), smul_smul, smul_smul]
  rw [show Real.sqrt (t ^ n) = t ^ ((n : ℝ) / 2) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring]
  rw [mul_right_comm, hpower]

/-- The normalized principal matrix has the manuscript phase and metric. -/
theorem n6_reference_principal (hn : 3 ≤ n) (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (A : E n → Fin n → ℂ) (q k l : E n → ℂ) {x : E n}
    (hk : k x ≠ 0) (hl : l x ≠ 0) (hg : (g x).PosDef) :
    (n6ReferenceOp (magOp g A q) k l).a x =
      Dbal (fun y => k y * l y / (‖k y * l y‖ : ℂ))
        (fun y => ‖k y * l y‖ ^ (2 / ((n : ℝ) - 2)) • g y) x := by
  have hpos := norm_pos_iff.mpr (mul_ne_zero hk hl)
  have hs := n6_scaled_density hn (s := fun y => ‖k y * l y‖) hpos hg
  unfold Dbal
  rw [hs]
  ext i j
  simp only [n6ReferenceOp, magOp, Matrix.smul_apply, smul_eq_mul, cplx, Matrix.map_apply,
    Complex.ofReal_mul]
  have hh : (‖k x * l x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  field_simp


private theorem n6_smooth_app {U : Opens (E n)} {L : Op n}
    (hL : L.Admissible U) (hc : ContDiffOn ℝ ∞ L.c U)
    {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (L.app u) U := by
  have h1 := hu.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)
  have h2 := h1.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)
  unfold Op.app Op.jet
  exact ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (hL.1 i j).mul ((h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const)).neg.add
    (ContDiffOn.sum fun i _ => (hL.2.1 i).mul (h1.clm_apply contDiffOn_const))).add (hc.mul hu)

private theorem n6_smooth_transpose_c {U : Opens (E n)} {L : Op n}
    (hL : L.Admissible U) (hc : ContDiffOn ℝ ∞ L.c U) :
    ContDiffOn ℝ ∞ (PU.Lt L).c U := by
  unfold PU.Lt
  exact (hc.sub (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    PU.contDiffOn_d1 U.isOpen (PU.contDiffOn_d1 U.isOpen (hL.1 i j) j) i)).sub
    (ContDiffOn.sum fun i _ => PU.contDiffOn_d1 U.isOpen (hL.2.1 i) i)

theorem n6_reference_admissible {U : Opens (E n)} {L : Op n}
    (hL : L.Admissible U) (hc : ContDiffOn ℝ ∞ L.c U)
    {k l : E n → ℂ} (hk : ContDiffOn ℝ ∞ k U) (hl : ContDiffOn ℝ ∞ l U)
    (hk₀ : ∀ x ∈ U, k x ≠ 0) (hl₀ : ∀ x ∈ U, l x ≠ 0) :
    (n6ReferenceOp L k l).Admissible U ∧ ContDiffOn ℝ ∞ (n6ReferenceOp L k l).c U := by
  have hC : ContDiffOn ℝ ∞ (n6ReferenceOp L k l).c U := hl.mul (n6_smooth_app hL hc hk)
  refine ⟨⟨fun i j => ?_, fun i => ?_, PU.lInfLoc_of_continuousOn hC.continuousOn, ?_⟩, hC⟩
  · exact (hl.mul hk).mul (hL.1 i j)
  · refine hl.mul (((hk.mul (hL.2.1 i)).sub
      (ContDiffOn.sum fun j _ => (hL.1 i j).mul (PU.contDiffOn_d1 U.isOpen hk j))).sub
      (ContDiffOn.sum fun j _ => (hL.1 j i).mul (PU.contDiffOn_d1 U.isOpen hk j)))
  · obtain ⟨κ, g, hκ, hκ₀, hg, he⟩ := hL.2.2.2
    refine ⟨fun x => (l x * k x) * κ x, g, (hl.mul hk).mul hκ,
      fun x hx => mul_ne_zero (mul_ne_zero (hl₀ x hx) (hk₀ x hx)) (hκ₀ x hx), hg, ?_⟩
    intro x hx
    change (l x * k x) • L.a x = _
    rw [he x hx, smul_smul]

/-- Multiplication by the reference solutions reverses order under the formal
transpose. This follows through the checked weak integration-by-parts interface. -/
theorem n6_reference_appT [NeZero n] {U : Opens (E n)} {L : Op n}
    (hL : L.Admissible U) (hc : ContDiffOn ℝ ∞ L.c U)
    {k l v : E n → ℂ} (hk : ContDiff ℝ ∞ k) (hl : ContDiffOn ℝ ∞ l U)
    (hk₀ : ∀ x ∈ U, k x ≠ 0) (hl₀ : ∀ x ∈ U, l x ≠ 0)
    (hv : ContDiffOn ℝ ∞ v U) (x : E n) (hx : x ∈ U) :
    (n6ReferenceOp L k l).appT v x = k x * L.appT (fun y => l y * v y) x := by
  let R := n6ReferenceOp L k l
  obtain ⟨hR, hRc⟩ := n6_reference_admissible hL hc hk.contDiffOn hl hk₀ hl₀
  have hLt := PU.Lt_admissible U.isOpen hL
  have hRt := PU.Lt_admissible U.isOpen hR
  let f := fun x => k x * L.appT (fun y => l y * v y) x
  have hF : EqOn f (fun x => k x * (PU.Lt L).app (fun y => l y * v y) x) U := by
    intro y hy
    change k y * L.appT (fun y => l y * v y) y = _
    rw [PU.Op.appT_eq L U.isOpen hL.1 hL.2.1
      (((hl.mul hv).contDiffAt (U.isOpen.mem_nhds hy)).of_le (by simp)) hy]
  have hf : ContinuousOn f U :=
    (hk.continuous.continuousOn.mul
      (n6_smooth_app hLt (n6_smooth_transpose_c hL hc) (hl.mul hv)).continuousOn).congr hF
  rw [PU.Op.appT_eq R U.isOpen hR.1 hR.2.1
    ((hv.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp)) hx]
  apply n4_app_of_veryWeak hRt (n6_smooth_transpose_c hR hRc) hv hf _ hx
  refine ⟨n4_l2Loc_of_continuousOn hv.continuousOn, ?_⟩
  intro φ hφ hφc hφU
  let ψ := fun y => k y * φ y
  have hψ : ContDiff ℝ ∞ ψ := hk.mul hφ
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hψU : tsupport ψ ⊆ U := tsupport_mul_subset_right.trans hφU
  have hb := (n4_veryWeak_of_app hLt (hl.mul hv) (fun _ _ => rfl)).2 ψ hψ hψc hψU
  simp_rw [PU.Op.appT_Lt L U.isOpen hL.1 hL.2.1 hψ hψU] at hb
  change (∫ y, v y * (PU.Lt R).appT φ y) = ∫ y, f y * φ y
  simp_rw [PU.Op.appT_Lt R U.isOpen hR.1 hR.2.1 hφ hφU]
  calc
    (∫ y, v y * R.app φ y) = ∫ y, (l y * v y) * L.app ψ y := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change v y * (n6ReferenceOp L k l).app φ y = _
        rw [n6_reference_app L (hk.contDiffAt.of_le (by simp)) (hφ.contDiffAt.of_le (by simp))]
        ring
    _ = _ := by
      rw [hb]
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        by_cases hy : y ∈ U
        · have he := hF hy
          change (PU.Lt L).app (fun y => l y * v y) y * (k y * φ y) = f y * φ y
          rw [he]
          ring
        · change _ * (k y * φ y) = f y * φ y
          have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hφU h))
          rw [hz, mul_zero, mul_zero, mul_zero]


/-- Smoothness and ellipticity of the normalized metric are inherited from the
reference solutions and the original metric. -/
theorem n6_reference_metric {U : Opens (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) {k l : E n → ℂ} (hk : ContDiffOn ℝ ∞ k U)
    (hl : ContDiffOn ℝ ∞ l U) (hk₀ : ∀ x ∈ U, k x ≠ 0) (hl₀ : ∀ x ∈ U, l x ≠ 0) :
    SmoothElliptic U (fun x => ‖k x * l x‖ ^ (2 / ((n : ℝ) - 2)) • g x) ∧
    ContDiffOn ℝ ∞ (fun x => k x * l x / (‖k x * l x‖ : ℂ)) U ∧
    ∀ x ∈ U, ‖k x * l x / (‖k x * l x‖ : ℂ)‖ = 1 := by
  have hp (x : E n) (hx : x ∈ U) : 0 < ‖k x * l x‖ := norm_pos_iff.mpr (mul_ne_zero (hk₀ x hx) (hl₀ x hx))
  have hm := (hk.mul hl).norm ℂ (fun x hx => mul_ne_zero (hk₀ x hx) (hl₀ x hx))
  have hsm : ContDiffOn ℝ ∞ (fun x => ‖k x * l x‖ ^ (2 / ((n : ℝ) - 2))) U := by
    exact (((hm.log (fun x hx => (hp x hx).ne')).mul contDiffOn_const).exp).congr
      (fun x hx => Real.rpow_def_of_pos (hp x hx) _)
  refine ⟨⟨fun i j => ?_, fun x hx => (hg.2 x hx).smul (Real.rpow_pos_of_pos (hp x hx) _)⟩,
    ?_, ?_⟩
  · simpa only [Matrix.smul_apply, smul_eq_mul] using hsm.mul (hg.1 i j)
  · simp only [div_eq_mul_inv]
    exact (hk.mul hl).mul ((Complex.ofRealCLM.contDiff.comp_contDiffOn hm).inv
      (fun x hx => Complex.ofReal_ne_zero.mpr (hp x hx).ne'))
  · intro x hx
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (hp x hx).ne']

/-- At each point of the coordinate domain, the normalized operator has the
balanced coefficients obtained from the zero equations for both reference
solutions. -/
theorem n6_reference_balanced [NeZero n] (hn : 3 ≤ n) {U : Opens (E n)}
    {g : E n → Matrix (Fin n) (Fin n) ℝ} {A : E n → Fin n → ℂ} {q k l : E n → ℂ}
    (hg : SmoothElliptic U g) (hL : (magOp g A q).Admissible U)
    (hc : ContDiffOn ℝ ∞ (magOp g A q).c U)
    (hk : ContDiff ℝ ∞ k) (hl : ContDiffOn ℝ ∞ l U)
    (hk₀ : ∀ x ∈ U, k x ≠ 0) (hl₀ : ∀ x ∈ U, l x ≠ 0)
    (hKeq : ∀ x ∈ U, (magOp g A q).app k x = 0)
    (hLeq : ∀ x ∈ U, (magOp g A q).appT l x = 0) :
    let R := n6ReferenceOp (magOp g A q) k l
    let D := Dbal (fun x => k x * l x / (‖k x * l x‖ : ℂ))
      (fun x => ‖k x * l x‖ ^ (2 / ((n : ℝ) - 2)) • g x)
    let B := balancedOp D (n6Drift R)
    (∀ i, ContDiffOn ℝ ∞ (fun x => n6Drift R x i) U) ∧
    (∀ x ∈ U, ∑ i, d1 (fun y => n6Drift R y i) i x = 0) ∧
    ∀ x ∈ U, R.a x = B.a x ∧ R.b x = B.b x ∧ R.c x = B.c x := by
  dsimp only
  let L := magOp g A q
  let R := n6ReferenceOp L k l
  let D := Dbal (fun x => k x * l x / (‖k x * l x‖ : ℂ))
    (fun x => ‖k x * l x‖ ^ (2 / ((n : ℝ) - 2)) • g x)
  obtain ⟨hR, _⟩ := n6_reference_admissible hL hc hk.contDiffOn hl hk₀ hl₀
  have hD (x : E n) (hx : x ∈ U) : R.a x = D x :=
    n6_reference_principal hn g A q k l (hk₀ x hx) (hl₀ x hx) (hg.2 x hx)
  have hBal (x : E n) (hx : x ∈ U) := by
    apply n6_balanced_drift hR.1 hR.2.1 hx
    · rw [n6_reference_app _ (hk.contDiffAt.of_le (by simp)) contDiffAt_const]
      simpa using mul_eq_zero_of_right (l x) (hKeq x hx)
    · rw [n6_reference_appT hL hc hk hl hk₀ hl₀ contDiffOn_const x hx]
      simpa using mul_eq_zero_of_right (k x) (hLeq x hx)
  refine ⟨n6_drift_smooth hR.1 hR.2.1, fun x hx => (hBal x hx).2, ?_⟩
  intro x hx
  refine ⟨hD x hx, ?_, (hBal x hx).1⟩
  funext i
  have he (j : Fin n) : d1 (fun y => R.a y j i) j x = d1 (fun y => D y j i) j x := by
    apply _root_.LocalCalderon.Global.Thm21.d1_congr_eventually
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    rw [hD y hy]
  change R.b x i = -(∑ j, d1 (fun y => D y j i) j x) + n6Drift R x i
  unfold n6Drift
  rw [Finset.sum_congr rfl fun j _ => he j]
  ring


/-- Polynomial tests determine the coefficients of an operator whose principal
matrix is symmetric. -/
theorem n6_coefficients_of_app {L K : Op n} {x : E n}
    (hL : ∀ i j, L.a x i j = L.a x j i) (hK : ∀ i j, K.a x i j = K.a x j i)
    (he : ∀ u : E n → ℂ, ContDiff ℝ ∞ u → L.app u x = K.app u x) :
    L.a x = K.a x ∧ L.b x = K.b x ∧ L.c x = K.c x := by
  open Geom.ENodeE6 in
  have hC : L.c x = K.c x := by simpa only [app_one] using he (fun _ => 1) contDiff_const
  open Geom.ENodeE6 in
  have hB (i : Fin n) : L.b x i = K.b x i := by
    have hx := he (lin i) (contDiff_lin i)
    rw [app_lin, app_lin, hC] at hx
    exact add_right_cancel hx
  refine ⟨?_, funext hB, hC⟩
  ext i j
  open Geom.ENodeE6 in
  have h := he (quad i j) (contDiff_quad i j)
  rw [Geom.ENodeE6.app_quad, Geom.ENodeE6.app_quad, hB i, hB j, hC,
    ← hL i j, ← hK i j] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- Gauge agreement of the original magnetic operators becomes coefficient
agreement after inserting the matching reference responses. -/
theorem n6_reference_agrees_of_gauge
    {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ} {A₁ A₂ : E n → Fin n → ℂ}
    {q₁ q₂ k₁ k₂ l₁ l₂ a : E n → ℂ} {b : ℂ} {x : E n}
    (hk₁ : ContDiff ℝ ∞ k₁) (hk₂ : ContDiff ℝ ∞ k₂)
    (hG₁ : (g₁ x).PosDef) (hG₂ : (g₂ x).PosDef)
    (hfactor : k₁ =ᶠ[𝓝 x] fun y => a y * k₂ y) (hl : l₁ x = b * l₂ x)
    (hGauge : ∀ u : E n → ℂ, ContDiff ℝ ∞ u →
      (magOp g₂ A₂ q₂).app u x = b * (magOp g₁ A₁ q₁).app (fun y => a y * u y) x) :
    let R₁ := n6ReferenceOp (magOp g₁ A₁ q₁) k₁ l₁
    let R₂ := n6ReferenceOp (magOp g₂ A₂ q₂) k₂ l₂
    R₁.a x = R₂.a x ∧ R₁.b x = R₂.b x ∧ R₁.c x = R₂.c x := by
  dsimp only
  have hsym (g : E n → Matrix (Fin n) (Fin n) ℝ) (hg : (g x).PosDef)
      (A : E n → Fin n → ℂ) (q k l : E n → ℂ) (i j : Fin n) :
      (n6ReferenceOp (magOp g A q) k l).a x i j = (n6ReferenceOp (magOp g A q) k l).a x j i := by
    have he : (g x)⁻¹ i j = (g x)⁻¹ j i := by
      simpa using (hg.isHermitian.inv.apply j i)
    simp only [n6ReferenceOp, magOp, Dg, cplx, Matrix.map_apply, Matrix.smul_apply, he]
  refine n6_coefficients_of_app (hsym g₁ hG₁ A₁ q₁ k₁ l₁) (hsym g₂ hG₂ A₂ q₂ k₂ l₂) ?_
  intro u hu
  rw [n6_reference_app _ (hk₁.contDiffAt.of_le (by simp)) (hu.contDiffAt.of_le (by simp)),
    n6_reference_app _ (hk₂.contDiffAt.of_le (by simp)) (hu.contDiffAt.of_le (by simp)),
    hGauge _ (hk₂.mul hu), hl]
  have he : (fun y => k₁ y * u y) =ᶠ[𝓝 x] fun y => a y * (k₂ y * u y) := by
    filter_upwards [hfactor] with y hy
    rw [hy, mul_assoc]
  rw [n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl he]
  ring


/-- Equality of normalized principal matrices makes the enlarged gauge
product positive real, as follows from a single diagonal component. -/
theorem n6_reference_product_positive [NeZero n]
    {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ} {A₁ A₂ : E n → Fin n → ℂ}
    {q₁ q₂ k₁ k₂ l₁ l₂ : E n → ℂ} {x : E n}
    (hg₁ : (g₁ x).PosDef) (hg₂ : (g₂ x).PosDef)
    (hk₂ : k₂ x ≠ 0) (hl₂ : l₂ x ≠ 0)
    (he : (n6ReferenceOp (magOp g₁ A₁ q₁) k₁ l₁).a x =
      (n6ReferenceOp (magOp g₂ A₂ q₂) k₂ l₂).a x) :
    0 < (k₁ x / k₂ x * (l₁ x / l₂ x)).re ∧
      (k₁ x / k₂ x * (l₁ x / l₂ x)).im = 0 := by
  let i : Fin n := 0
  have hp₁ : 0 < Dg g₁ x i i := by
    have h := hg₁.inv.diag_pos (i := i)
    exact mul_pos (Real.sqrt_pos.mpr hg₁.det_pos) h
  have hp₂ : 0 < Dg g₂ x i i := by
    have h := hg₂.inv.diag_pos (i := i)
    exact mul_pos (Real.sqrt_pos.mpr hg₂.det_pos) h
  have h := congrArg (fun D : Matrix (Fin n) (Fin n) ℂ => D i i) he
  change (l₁ x * k₁ x) * (Dg g₁ x i i : ℂ) = (l₂ x * k₂ x) * (Dg g₂ x i i : ℂ) at h
  have heq : k₁ x / k₂ x * (l₁ x / l₂ x) = ((Dg g₂ x i i / Dg g₁ x i i : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    have hh : (Dg g₁ x i i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp₁.ne'
    field_simp
    linear_combination h
  rw [heq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_pos hp₂ hp₁, rfl⟩


/-- Undo the reference multiplication after the normalized operators agree.
The recovered gauges are exactly the ratios of the local reference solutions. -/
theorem n6_reference_denormalize {U : Opens (E n)}
    {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ}
    {A₁ A₂ : E n → Fin n → ℂ} {q₁ q₂ k₁ k₂ l₁ l₂ : E n → ℂ}
    (hk₁ : ContDiffOn ℝ ∞ k₁ U) (hk₂ : ContDiffOn ℝ ∞ k₂ U)
    (hk₂₀ : ∀ x ∈ U, k₂ x ≠ 0) (hl₂₀ : ∀ x ∈ U, l₂ x ≠ 0)
    {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U) {x : E n} (hx : x ∈ U)
    (h : let R₁ := n6ReferenceOp (magOp g₁ A₁ q₁) k₁ l₁
          let R₂ := n6ReferenceOp (magOp g₂ A₂ q₂) k₂ l₂
          R₁.a x = R₂.a x ∧ R₁.b x = R₂.b x ∧ R₁.c x = R₂.c x) :
    (magOp g₂ A₂ q₂).app u x =
      l₁ x / l₂ x * (magOp g₁ A₁ q₁).app (fun y => k₁ y / k₂ y * u y) x := by
  let w := fun y => u y / k₂ y
  have hws : ContDiffOn ℝ ∞ w U := by
    simp only [w, div_eq_mul_inv]
    exact hu.mul (hk₂.inv hk₂₀)
  have hw₂ : (fun y => k₂ y * w y) =ᶠ[𝓝 x] u := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    change k₂ y * (u y / k₂ y) = _
    field_simp [hk₂₀ y hy]
  have hw₁ : (fun y => k₁ y * w y) = fun y => k₁ y / k₂ y * u y := by
    unfold w
    funext y
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  let R₁ := n6ReferenceOp (magOp g₁ A₁ q₁) k₁ l₁
  let R₂ := n6ReferenceOp (magOp g₂ A₂ q₂) k₂ l₂
  have he : R₁.app w x = R₂.app w x := by
    change R₁.a x = R₂.a x ∧ R₁.b x = R₂.b x ∧ R₁.c x = R₂.c x at h
    unfold Op.app Op.jet
    rw [h.1, h.2.1, h.2.2]
  have e (f : E n → ℂ) (hf : ContDiffOn ℝ ∞ f U) : ContDiffAt ℝ 2 f x :=
    (hf.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp)
  change (n6ReferenceOp (magOp g₁ A₁ q₁) k₁ l₁).app w x =
    (n6ReferenceOp (magOp g₂ A₂ q₂) k₂ l₂).app w x at he
  rw [n6_reference_app _ (e k₁ hk₁) (e w hws), n6_reference_app _ (e k₂ hk₂) (e w hws), hw₁,
    n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl hw₂] at he
  calc
    _ = (l₂ x)⁻¹ * (l₂ x * (magOp g₂ A₂ q₂).app u x) := by
      rw [← mul_assoc, inv_mul_cancel₀ (hl₂₀ x hx), one_mul]
    _ = _ := by rw [← he, div_eq_mul_inv]; ring

end LocalCalderon.Global
