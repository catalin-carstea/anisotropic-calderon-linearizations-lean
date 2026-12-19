module

public import Proof.LocalCalderon.CollarF2MetricFlux
import Proof.LocalCalderon.InteriorH2Calc
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.CollarF2DensityJets
import Proof.LocalCalderon.ENodeE5Ops
import Proof.LocalCalderon.CollarD4Comp
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter LocalCalderon.Thm21
open scoped ContDiff Topology
open LocalCalderon.Thm21.Geom
variable {n : ℕ}
set_option backward.isDefEq.respectTransparency false

/-- The derivative of a density-weighted complex flux in one coordinate. -/
theorem d1_complexFlux (A : E n → Matrix (Fin n) (Fin n) ℝ) {u : E n → ℂ} {x : E n}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (hu : ContDiffAt ℝ 2 u x)
    (i k : Fin n) :
    d1 (complexFlux A u i) k x =
      ∑ j, (((d1 (fun y => A y i j) k x : ℝ) : ℂ) * d1 u j x + (A x i j : ℂ) * d2 u k j x) := by
  let f (j : Fin n) (y : E n) := (A y i j : ℂ) * d1 u j y
  have hdiff (j : Fin n) : DifferentiableAt ℝ (f j) x :=
    (Complex.ofRealCLM.differentiableAt.comp x (hA i j)).mul (PU.differentiableAt_d1 hu j)
  have he := fderiv_fun_sum (u := Finset.univ) (A := f) (fun j _ => hdiff j)
  change (fderiv ℝ (fun y => ∑ j, f j y) x) (axis k) = _
  rw [he]
  change (ContinuousLinearMap.apply ℝ ℂ (axis k)) (∑ j, fderiv ℝ (f j) x) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change d1 (fun y => (A y i j : ℂ) * d1 u j y) k x = _
  have hcast : DifferentiableAt ℝ (fun y => (A y i j : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x (hA i j)
  rw [IH.d1_mul hcast (PU.differentiableAt_d1 hu j), IH.d1_ofReal (hA i j)]
  rfl

/-- Convert the normalized nondivergence operator to a density divergence
with the explicit first-order correction. -/
theorem normalized_divergence (A : E n → Matrix (Fin n) (Fin n) ℝ) (L : Op n)
    {u : E n → ℂ} {x : E n} {ρ : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (hu : ContDiffAt ℝ 2 u x)
    (hprincipal : ∀ i j, (A x i j : ℂ) = (ρ : ℂ) * L.a x i j) :
    -(∑ i, d1 (complexFlux A u i) i x) =
      (ρ : ℂ) * L.app u x -
        ∑ j, ((ρ : ℂ) * L.b x j + ∑ i, ((d1 (fun y => A y i j) i x : ℝ) : ℂ)) * d1 u j x -
        (ρ : ℂ) * L.c x * u x := by
  rw [PU.Op.app_eq_d L hu]
  have hd :
      (∑ i, d1 (complexFlux A u i) i x) =
        ∑ i, ∑ j, (((d1 (fun y => A y i j) i x : ℝ) : ℂ) * d1 u j x +
          ((ρ : ℂ) * L.a x i j) * d2 u i j x) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [d1_complexFlux A hA hu]
    exact Finset.sum_congr rfl fun j _ => by rw [hprincipal i j]
  rw [hd]
  simp only [Finset.sum_add_distrib, add_mul, Finset.sum_mul]
  have hswap :
      (∑ i, ∑ j, ((d1 (fun y => A y i j) i x : ℝ) : ℂ) * d1 u j x) =
        ∑ j, ∑ i, ((d1 (fun y => A y i j) i x : ℝ) : ℂ) * d1 u j x := Finset.sum_comm
  rw [hswap]
  have hb : (∑ j, (ρ : ℂ) * (L.b x j * d1 u j x)) =
      ∑ j, ((ρ : ℂ) * L.b x j) * d1 u j x :=
    Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  have ha : (∑ i, (ρ : ℂ) * ∑ j, L.a x i j * d2 u i j x) =
      ∑ i, ∑ j, ((ρ : ℂ) * L.a x i j) * d2 u i j x := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  simp only [mul_add, mul_neg]
  rw [Finset.mul_sum, Finset.mul_sum, ha, hb]
  ring


/-- Sum of endpoint operators in the concatenated Euclidean coordinates. -/
@[expose] noncomputable def sumFactorOp (L₁ L₂ : Op n) : Op (n + n) where
  a x := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (L₁.a (PU.peInv x).1) 0 0 (L₂.a (PU.peInv x).2))
  b x i := Sum.elim (L₁.b (PU.peInv x).1) (L₂.b (PU.peInv x).2) (finSumFinEquiv.symm i)
  c x := L₁.c (PU.peInv x).1 + L₂.c (PU.peInv x).2

/-- The Euclidean sum operator is the sum of the two manuscript slice
operators. -/
theorem sumFactorOp_app (L₁ L₂ : Op n) {Φ : P n → ℂ} {p : P n}
    (hΦ : ContDiffAt ℝ 2 Φ p) :
    (sumFactorOp L₁ L₂).app (Φ ∘ (PU.pe n).symm) (PU.pe n p) =
      inX L₁.app Φ p + inY L₂.app Φ p := by
  rcases p with ⟨x, y⟩
  have hΦ₁ := hΦ.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hx : ContDiffAt ℝ 2 (fun z => Φ (z,y)) x :=
    hΦ.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hy : ContDiffAt ℝ 2 (fun z => Φ (x,z)) y :=
    hΦ.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hp : ContDiffAt ℝ 2 (Φ ∘ (PU.pe n).symm) (PU.pe n (x,y)) := by
    have hs : ContDiffAt ℝ 2 (PU.pe n).symm (PU.pe n (x,y)) := (PU.pe n).symm.contDiff.contDiffAt
    exact (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hΦ :
      ContDiffAt ℝ 2 Φ ((PU.pe n).symm (PU.pe n (x,y)))).comp _ hs
  unfold inX inY
  rw [PU.Op.app_eq_d _ hp, PU.Op.app_eq_d L₁ hx, PU.Op.app_eq_d L₂ hy]
  let X := PU.pe n (x,y)
  let U := Φ ∘ (PU.pe n).symm
  change -(∑ i, ∑ j, (sumFactorOp L₁ L₂).a X i j * d2 U i j X) +
      (∑ i, (sumFactorOp L₁ L₂).b X i * d1 U i X) + (sumFactorOp L₁ L₂).c X * U X = _
  rw [← finSumFinEquiv.sum_comp (fun i => ∑ j, (sumFactorOp L₁ L₂).a X i j * d2 U i j X),
    ← finSumFinEquiv.sum_comp (fun i => (sumFactorOp L₁ L₂).b X i * d1 U i X)]
  simp_rw [← finSumFinEquiv.sum_comp (fun j => (sumFactorOp L₁ L₂).a X
    (finSumFinEquiv _) j * d2 U (finSumFinEquiv _) j X)]
  have he : PU.peInv X = (x, y) := by
    change (PU.pe n).symm (PU.pe n (x,y)) = (x,y)
    exact (PU.pe n).symm_apply_apply _
  simp only [sumFactorOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    he, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, Sum.elim_inl, Sum.elim_inr]
  dsimp only [X, U]
  simp only [PU.d1_comp_pe_symm hΦ₁, PU.d2_comp_pe_symm hΦ,
    PU.d2_slice_fst hΦ, PU.d2_slice_snd hΦ,
    PU.d1_slice_fst hΦ₁, PU.d1_slice_snd hΦ₁,
    Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  ring

/-- Normalization identifies the pointwise leading coefficient after multiplying
by the original product volume density. -/
theorem sumFactorOp_density (C : Collar n) {Kc : ℝ} {L₁ L₂ : Op n}
    (hL₁ : C.NormOp 0 Kc L₁) (hL₂ : C.NormOp 1 Kc L₂)
    {p : P n} (hx : p.1 ∈ C.Ω) (hy : p.2 ∈ C.Ω) (i j : Fin (n + n)) :
    let ρ := Jg (C.gm 0) p.1 * Jg (C.gm 1) p.2
    (normalizedProductMatrix C p i j : ℂ) =
      (ρ : ℂ) * (sumFactorOp L₁ L₂).a (PU.pe n p) i j := by
  dsimp only
  have he : PU.peInv (PU.pe n p) = p := by
    change (PU.pe n).symm (PU.pe n p) = p
    exact (PU.pe n).symm_apply_apply _
  simp only [sumFactorOp, normalizedProductMatrix, Matrix.reindex_apply, Matrix.smul_apply,
    Matrix.submatrix_apply, he, smul_eq_mul, Complex.ofReal_mul, (hL₁ _ hx).1, (hL₂ _ hy).1]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;>
    simp [cplx]


/-- The normalized separate equations give the divergence forcing used in the
smooth transition test, with the density drift kept explicit. -/
theorem normalized_slice_divergence (C : Collar n) {Kc : ℝ} {L₁ L₂ : Op n}
    (hL₁ : C.NormOp 0 Kc L₁) (hL₂ : C.NormOp 1 Kc L₂)
    {p : P n} (hx : p.1 ∈ C.Ω) (hy : p.2 ∈ C.Ω)
    {Φ : P n → ℂ} (hΦ : ContDiffAt ℝ 2 Φ p) {F₀ : ℂ}
    (hX : inX L₁.app Φ p = 0) (hY : inY L₂.app Φ p = F₀)
    {A : E (n + n) → Matrix (Fin (n + n)) (Fin (n + n)) ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) (PU.pe n p))
    (hAt : A (PU.pe n p) = normalizedProductMatrix C p) :
    let x := PU.pe n p
    let U := Φ ∘ (PU.pe n).symm
    let ρ := Jg (C.gm 0) p.1 * Jg (C.gm 1) p.2
    let L := sumFactorOp L₁ L₂;
    -(∑ i, d1 (complexFlux A U i) i x) =
      (ρ : ℂ) * F₀ -
         (∑ j, ((ρ : ℂ) * L.b x j + ∑ i, ((d1 (fun y => A y i j) i x : ℝ) : ℂ)) * d1 U j x) -
        (ρ : ℂ) * L.c x * U x := by
  dsimp only
  have hΦ' : ContDiffAt ℝ 2 Φ ((PU.pe n).symm (PU.pe n p)) := by simpa
  have hpe : ContDiffAt ℝ 2 (PU.pe n).symm (PU.pe n p) := (PU.pe n).symm.contDiff.contDiffAt
  rw [normalized_divergence A (sumFactorOp L₁ L₂) hA (hΦ'.comp _ hpe), sumFactorOp_app L₁ L₂ hΦ,
    hX, hY, zero_add]
  intro i j
  rw [hAt]
  exact sumFactorOp_density C hL₁ hL₂ hx hy i j


/-- Norm of the divergence forcing for the smooth normalized equations. The
extra first-order coefficient from differentiating the density is uniform in
the collar bounds. -/
theorem normalized_slice_divergence_bound (K : ℕ → ℝ) (Kc : ℝ) (hKc : 0 ≤ Kc) :
    ∃ B ≥ 0, ∀ C : Collar n, C.Bounded K → ∀ L₁ L₂ : Op n,
      C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ p : P n, p.1 ∈ C.Ω → p.2 ∈ C.Ω →
      ∀ (Φ : P n → ℂ), ContDiffAt ℝ 2 Φ p → ∀ F₀ : ℂ,
      inX L₁.app Φ p = 0 → inY L₂.app Φ p = F₀ →
      ∀ (A : E (n + n) → Matrix (Fin (n + n)) (Fin (n + n)) ℝ),
        (∀ i j, DifferentiableAt ℝ (fun y => A y i j) (PU.pe n p)) →
        A =ᶠ[𝓝 (PU.pe n p)] (fun x => normalizedProductMatrix C (PU.peInv x)) →
        let x := PU.pe n p
        let U := Φ ∘ (PU.pe n).symm
        let up := (1 + (n : ℝ) ^ 2 * K 0) ^ n
        ‖-(∑ i, d1 (complexFlux A U i) i x)‖ ≤
          up * ‖F₀‖ + B * coordinateGradientNorm U x + (2 * up * Kc) * ‖U x‖ := by
  obtain ⟨D, hD, hDb⟩ := normalizedProductMatrix_fderiv_bound (n := n) K
  by_cases hK : 0 < K 0
  · let up : ℝ := (1 + (n : ℝ) ^ 2 * K 0) ^ n
    let B : ℝ := ((n + n : ℕ) : ℝ) * (up * Kc + ((n + n : ℕ) : ℝ) * D)
    refine ⟨B, by dsimp [B, up]; positivity,
      fun C hC L₁ L₂ hL₁ hL₂ p hx hy Φ hΦ F₀ hX hY A hA hAeq => ?_⟩
    let x := PU.pe n p
    let U := Φ ∘ (PU.pe n).symm
    let ρ := Jg (C.gm 0) p.1 * Jg (C.gm 1) p.2
    let L := sumFactorOp L₁ L₂
    have he : PU.peInv x = p := (PU.pe n).symm_apply_apply _
    have hAt : A x = normalizedProductMatrix C p := by
      have h : A x = normalizedProductMatrix C (PU.peInv x) := hAeq.self_of_nhds
      rwa [he] at h
    have hρ : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hρup : ρ ≤ up := (normalized_density_bounds C hC hx hy).2.1
    have hb (i : Fin (n + n)) : ‖L.b x i‖ ≤ Kc := by
      dsimp only [L, sumFactorOp]
      rw [he]
      rcases finSumFinEquiv.symm i with i | i
      · exact (hL₁ _ hx).2.1 i
      · exact (hL₂ _ hy).2.1 i
    have hc : ‖L.c x‖ ≤ 2 * Kc := by
      dsimp only [L, sumFactorOp]
      rw [he, two_mul]
      exact (norm_add_le _ _).trans (add_le_add (hL₁ _ hx).2.2 (hL₂ _ hy).2.2)
    have hd (i j : Fin (n + n)) : |d1 (fun y => A y i j) i x| ≤ D := by
      have heq : (fun y => A y i j) =ᶠ[𝓝 x] (fun y => normalizedProductMatrix C (PU.peInv y) i j) :=
        hAeq.mono fun y hy => congrFun (congrFun hy i) j
      unfold d1
      rw [heq.fderiv_eq, ← Real.norm_eq_abs]
      exact ((ContinuousLinearMap.le_opNorm _ (axis i)).trans_eq
        (by rw [E5.e5_norm_axis', mul_one])).trans (hDb C hC p hx hy i j)
    have hdrift (j : Fin (n + n)) :
        ‖((ρ : ℂ) * L.b x j + ∑ i, ((d1 (fun y => A y i j) i x : ℝ) : ℂ))‖ ≤
          up * Kc + ((n + n : ℕ) : ℝ) * D := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ]
        exact mul_le_mul hρup (hb j) (norm_nonneg _) (by dsimp [up]; positivity)
      · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => D) fun i _ => ?_).trans_eq ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact hd i j
        · simp
    have hsum :
        ‖∑ j, ((ρ : ℂ) * L.b x j + ∑ i, ((d1 (fun y => A y i j) i x : ℝ) : ℂ)) * d1 U j x‖ ≤
          B * coordinateGradientNorm U x := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (up * Kc + ((n + n : ℕ) : ℝ) * D) * coordinateGradientNorm U x) fun j _ => ?_).trans_eq ?_)
      · rw [norm_mul]
        exact mul_le_mul (hdrift j) (coordGradientNorm_ge U x j) (norm_nonneg _)
          (by dsimp [up]; positivity)
      · simp [B, mul_assoc]
    have hpot : ‖(ρ : ℂ) * L.c x * U x‖ ≤ (2 * up * Kc) * ‖U x‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ, mul_comm (2 * up) Kc,
        show Kc * (2 * up) = up * (2 * Kc) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hρup hc (norm_nonneg _) (by dsimp [up]; positivity))
        (norm_nonneg _)
    dsimp only
    rw [normalized_slice_divergence C hL₁ hL₂ hx hy hΦ hX hY hA hAt]
    change ‖(ρ : ℂ) * F₀ -
        (∑ j, ((ρ : ℂ) * L.b x j + ∑ i, ((d1 (fun y => A y i j) i x : ℝ) : ℂ)) * d1 U j x) -
        (ρ : ℂ) * L.c x * U x‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ hsum)) hpot)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_right hρup (norm_nonneg _)
  · exact ⟨0, le_rfl, fun C hC => (hK (D4Local.K0_pos C hC)).elim⟩

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.d1_complexFlux
#print axioms LocalCalderon.Thm21.Geom.Trace.normalized_divergence

#print axioms LocalCalderon.Thm21.Geom.Trace.sumFactorOp_app
#print axioms LocalCalderon.Thm21.Geom.Trace.sumFactorOp_density

#print axioms LocalCalderon.Thm21.Geom.Trace.normalized_slice_divergence

#print axioms LocalCalderon.Thm21.Geom.Trace.normalized_slice_divergence_bound
