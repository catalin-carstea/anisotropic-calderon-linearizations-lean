module

public import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1.WeightedJet

open Filter Set
open scoped ContDiff Topology

private def singlePart (n : ℕ) (hn : 0 < n) : OrderedFinpartition n where
  length := 1
  partSize := fun _ => n
  partSize_pos := fun _ => hn
  emb := fun _ => id
  emb_strictMono := fun _ => strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint := fun _ _ _ _ hn => (hn (Subsingleton.elim _ _)).elim
  cover i := ⟨0, i, rfl⟩

private theorem eq_singlePart {n : ℕ} (hn : 0 < n)
    (c : OrderedFinpartition n) (j : Fin c.length) (hj : c.partSize j = n) :
    c = singlePart n hn := by
  have hsurj : Function.Surjective (c.emb j) := by
    have he := (c.emb_strictMono j).injective
    revert he
    generalize c.emb j = e
    revert e
    rw [hj]
    exact fun e => Finite.injective_iff_surjective.mp
  have huniq (i : Fin c.length) : i = j := by
    obtain ⟨z, hz⟩ := hsurj (c.emb i ⟨0, c.partSize_pos i⟩)
    exact congrArg Sigma.fst (c.emb_injective (a₁ := ⟨i, ⟨0, c.partSize_pos i⟩⟩)
      (a₂ := ⟨j, z⟩) hz.symm)
  have hl : c.length = 1 := by
    let : Subsingleton (Fin c.length) := ⟨fun a b => (huniq a).trans (huniq b).symm⟩
    have h := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Fin c.length))
    simp only [Fintype.card_fin] at h
    have := j.isLt
    omega
  have hs : ∀ i, c.partSize i = n := fun i => huniq i ▸ hj
  rcases c with ⟨l, s, spos, e, emono, pmono, disj, cover⟩
  simp only at hl hs
  subst l
  obtain rfl : s = fun _ => n := funext hs
  have he (i : Fin 1) : e i = id := by
    let E : Fin n ≃o Fin n := (emono i).orderIsoOfSurjective _ (by
      rw [show i = j from Subsingleton.elim _ _]
      exact hsurj)
    have : E = OrderIso.refl _ := Subsingleton.elim _ _
    exact congrArg (fun a : Fin n ≃o Fin n => a.toFun) this
  obtain rfl : e = fun _ => id := funext he
  rfl

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- When all lower jets agree, only the first differential contributes to the
highest jet difference of a composition. -/
theorem iteratedDeriv_comp_sub {F : X → Y} {u v : ℝ → X} {x : ℝ} {n : ℕ}
    (hn : 0 < n) (hF : ContDiffAt ℝ n F (u x)) (hu : ContDiffAt ℝ n u x)
    (hv : ContDiffAt ℝ n v x)
    (he : ∀ j < n, iteratedDeriv j u x = iteratedDeriv j v x) :
    iteratedDeriv n (F ∘ u) x - iteratedDeriv n (F ∘ v) x =
      fderiv ℝ F (u x) (iteratedDeriv n u x - iteratedDeriv n v x) := by
  classical
  have hb : u x = v x := by simpa using he 0 hn
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hF hu le_rfl,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition (hb ▸ hF) hv le_rfl, ← hb,
    ← Finset.sum_sub_distrib]
  let c₀ := singlePart n hn
  rw [Finset.sum_eq_single c₀]
  · change iteratedFDeriv ℝ 1 F (u x) (fun _ => iteratedDeriv n u x) -
        iteratedFDeriv ℝ 1 F (u x) (fun _ => iteratedDeriv n v x) = _
    simp only [iteratedFDeriv_one_apply, map_sub]
  · intro c _ hc
    apply sub_eq_zero.mpr
    congr 1
    funext i
    apply he
    have hl := c.partSize_le i
    by_contra! hi
    exact hc (eq_singlePart hn c i (le_antisymm hl hi))
  · simp

/-- Smooth changes of coefficients preserve equality of jets through any finite order. -/
theorem iteratedDeriv_comp_eq {F : X → Y} {u v : ℝ → X} {x : ℝ} {n : ℕ}
    (hF : ContDiffAt ℝ n F (u x)) (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x)
    (he : ∀ j ≤ n, iteratedDeriv j u x = iteratedDeriv j v x) :
    iteratedDeriv n (F ∘ u) x = iteratedDeriv n (F ∘ v) x := by
  cases n with
  | zero => simpa only [iteratedDeriv_zero, Function.comp_apply] using congrArg F (he 0 le_rfl)
  | succ n =>
    apply sub_eq_zero.mp
    rw [iteratedDeriv_comp_sub (Nat.succ_pos _) hF hu hv (fun j hj => he j hj.le),
      he _ le_rfl, sub_self, map_zero]

private theorem iteratedDeriv_pair {a : ℝ → X} {b : ℝ → Y} {x : ℝ} {n : ℕ}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    iteratedDeriv n (fun t => (a t, b t)) x = (iteratedDeriv n a x, iteratedDeriv n b x) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_prodMk ha hb le_rfl]
  rfl

/-- The derivative of the coefficient factor cancels at the highest order where the
fields can differ. This also covers the order-zero magnetic or potential coefficient. -/
theorem weighted_highest_jet {a₁ a₂ : ℝ → X →L[ℝ] Y} {b₁ b₂ : ℝ → X}
    {x : ℝ} {n : ℕ} (ha₁ : ContDiffAt ℝ n a₁ x) (ha₂ : ContDiffAt ℝ n a₂ x)
    (hb₁ : ContDiffAt ℝ n b₁ x) (hb₂ : ContDiffAt ℝ n b₂ x)
    (ha : ∀ j ≤ n, iteratedDeriv j a₁ x = iteratedDeriv j a₂ x)
    (hb : ∀ j < n, iteratedDeriv j b₁ x = iteratedDeriv j b₂ x) :
    iteratedDeriv n (fun t => a₁ t (b₁ t)) x - iteratedDeriv n (fun t => a₂ t (b₂ t)) x =
      a₁ x (iteratedDeriv n b₁ x - iteratedDeriv n b₂ x) := by
  have hax : a₁ x = a₂ x := by simpa only [iteratedDeriv_zero] using ha 0 (Nat.zero_le _)
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, ← hax, map_sub]
  | succ n =>
    let F : ((X →L[ℝ] Y) × X) → Y := fun z => z.1 z.2
    have hF : ContDiff ℝ ∞ F := contDiff_fst.clm_apply contDiff_snd
    change iteratedDeriv (n + 1) (F ∘ fun t => (a₁ t, b₁ t)) x -
      iteratedDeriv (n + 1) (F ∘ fun t => (a₂ t, b₂ t)) x = _
    rw [iteratedDeriv_comp_sub (Nat.succ_pos n) (hF.contDiffAt.of_le (by simp))
      (ha₁.prodMk hb₁) (ha₂.prodMk hb₂) (fun j hj => by
        rw [iteratedDeriv_pair (ha₁.of_le (by exact_mod_cast hj.le))
            (hb₁.of_le (by exact_mod_cast hj.le)),
          iteratedDeriv_pair (ha₂.of_le (by exact_mod_cast hj.le))
            (hb₂.of_le (by exact_mod_cast hj.le)), ha _ hj.le, hb _ hj])]
    rw [iteratedDeriv_pair ha₁ hb₁, iteratedDeriv_pair ha₂ hb₂, ← ha _ le_rfl]
    have hd := ((ContinuousLinearMap.fst ℝ (X →L[ℝ] Y) X).hasFDerivAt (x := (a₁ x, b₁ x))).clm_apply
      (ContinuousLinearMap.snd ℝ (X →L[ℝ] Y) X).hasFDerivAt
    change HasFDerivAt F _ (a₁ x, b₁ x) at hd
    rw [hd.fderiv]
    simp

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_smooth {n : ℕ∞ω} :
    ContDiff ℝ n (Matrix.det : Matrix ι ι ℝ → ℝ) := by
  rw [show (Matrix.det : Matrix ι ι ℝ → ℝ) = fun M =>
    ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i by
      funext M
      exact M.det_apply']
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M (σ i) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff

private theorem det_direction_one (B : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • B).det) B.trace 0 := by
  let P : Polynomial ℝ := (1 + (Polynomial.X : Polynomial ℝ) • B.map (Polynomial.C : ℝ →+* Polynomial ℝ)).det
  have he (t : ℝ) : Polynomial.eval t P = (1 + t • B).det := by
    change Polynomial.evalRingHom t P = _
    dsimp only [P]
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h] <;> ring
  have hd := P.hasDerivAt 0
  simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, Nat.cast_zero,
    zero_add, mul_one, P, Matrix.coeff_det_one_add_X_smul_one] at hd
  exact (funext he) ▸ hd

set_option backward.isDefEq.respectTransparency false in
private theorem det_direction (A B : Matrix ι ι ℝ) (hA : IsUnit A.det) :
    fderiv ℝ Matrix.det A B = A.det * (A⁻¹ * B).trace := by
  let p : ℝ → Matrix ι ι ℝ := fun t => A + t • B
  have hp : HasDerivAt p B 0 := by
    simpa only [id, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A)
  have hf := fderiv_comp_deriv 0 (l := Matrix.det) (f := p)
    ((det_smooth (n := 1)).differentiable (by simp) _) hp.differentiableAt
  have he : (Matrix.det ∘ p) = fun t : ℝ => A.det * (1 + t • (A⁻¹ * B)).det := by
    funext t
    rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]
    rfl
  rw [he, hp.deriv, show p 0 = A by simp [p]] at hf
  rw [← hf]
  exact ((det_direction_one (A⁻¹ * B)).const_mul _).deriv

set_option backward.isDefEq.respectTransparency false in
private theorem sqrt_det_direction (A B : Matrix ι ι ℝ) (hA : 0 < A.det) :
    fderiv ℝ (fun M : Matrix ι ι ℝ => √M.det) A B =
      (√A.det / 2) * (A⁻¹ * B).trace := by
  have hD := (det_smooth (n := 1)).differentiable (by simp) A
  rw [(hD.hasFDerivAt.sqrt hA.ne').fderiv]
  change (1 / (2 * √A.det)) * fderiv ℝ Matrix.det A B = _
  rw [det_direction A B hA.ne'.isUnit]
  have hsq := Real.sq_sqrt hA.le
  have hrt := (Real.sqrt_pos.2 hA).ne'
  field_simp
  linear_combination - (A⁻¹ * B).trace * hsq

/-- The normal and tangential blocks of the principal density in normal coordinates. -/
def normalDensity (A : Matrix ι ι ℝ) : ℝ := √A.det

def tangentialDensity (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := normalDensity A • A⁻¹

set_option backward.isDefEq.respectTransparency false in
private theorem inverse_smooth {n : ℕ∞ω} (A : Matrix ι ι ℝ) (hA : IsUnit A.det) :
    ContDiffAt ℝ n (fun M : Matrix ι ι ℝ => M⁻¹) A := by
  obtain ⟨U, rfl⟩ := A.isUnit_iff_isUnit_det.mpr hA
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using (contDiffAt_ringInverse ℝ (n := n) U)

set_option backward.isDefEq.respectTransparency false in
private theorem tangential_direction (A B : Matrix ι ι ℝ) (hA : 0 < A.det) :
    fderiv ℝ tangentialDensity A B =
      ((normalDensity A / 2) * (A⁻¹ * B).trace) • A⁻¹ -
        normalDensity A • (A⁻¹ * B * A⁻¹) := by
  obtain ⟨U, rfl⟩ := A.isUnit_iff_isUnit_det.mpr hA.ne'.isUnit
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  have hu : (↑U : Matrix ι ι ℝ)⁻¹ = ↑U⁻¹ :=
    (Matrix.nonsing_inv_eq_ringInverse _).trans (Ring.inverse_unit U)
  have hi' : HasFDerivAt (fun M : Matrix ι ι ℝ => M⁻¹)
      (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) ↑U⁻¹ ↑U⁻¹)) (↑U : Matrix ι ι ℝ) := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using hi
  have hd : DifferentiableAt ℝ normalDensity (↑U : Matrix ι ι ℝ) :=
    ((det_smooth (n := 1)).contDiffAt.sqrt hA.ne').differentiableAt (by simp)
  unfold tangentialDensity
  change fderiv ℝ ((normalDensity : Matrix ι ι ℝ → ℝ) • (fun M : Matrix ι ι ℝ => M⁻¹)) (↑U : Matrix ι ι ℝ) B = _
  rw [(hd.hasFDerivAt.smul hi').fderiv]
  have hscalar := sqrt_det_direction (↑U : Matrix ι ι ℝ) B hA
  change fderiv ℝ normalDensity (↑U : Matrix ι ι ℝ) B = _ at hscalar
  change normalDensity (↑U : Matrix ι ι ℝ) •
      (-(ContinuousLinearMap.mulLeftRight ℝ _ ↑U⁻¹ ↑U⁻¹ B)) +
        (fderiv ℝ normalDensity (↑U : Matrix ι ι ℝ) B) •
          (↑U : Matrix ι ι ℝ)⁻¹ = _
  rw [ContinuousLinearMap.mulLeftRight_apply]
  rw [hscalar, hu]
  rw [smul_neg, sub_eq_add_neg, add_comm]
  rfl

/-- The first possibly distinct normal jet of the weighted inverse metric. -/
theorem density_highest_normal_jet {u v : ℝ → Matrix ι ι ℝ} {x : ℝ} {k : ℕ}
    (hk : 0 < k) (hu : ContDiffAt ℝ k u x) (hv : ContDiffAt ℝ k v x)
    (hpos : 0 < (u x).det)
    (he : ∀ j < k, iteratedDeriv j u x = iteratedDeriv j v x) :
    let A := u x
    let H := iteratedDeriv k u x - iteratedDeriv k v x
    let J := normalDensity A
    let T := (A⁻¹ * H).trace
    iteratedDeriv k (normalDensity ∘ u) x - iteratedDeriv k (normalDensity ∘ v) x =
        (J / 2) * T ∧
    iteratedDeriv k (tangentialDensity ∘ u) x -
        iteratedDeriv k (tangentialDensity ∘ v) x =
        ((J / 2) * T) • A⁻¹ - J • (A⁻¹ * H * A⁻¹) := by
  dsimp only
  have hJ : ContDiffAt ℝ k normalDensity (u x) :=
    (det_smooth (n := (k : ℕ∞ω))).contDiffAt.sqrt hpos.ne'
  have hG : ContDiffAt ℝ k tangentialDensity (u x) :=
    hJ.smul (inverse_smooth _ hpos.ne'.isUnit)
  constructor
  · rw [iteratedDeriv_comp_sub hk hJ hu hv he]
    exact sqrt_det_direction _ _ hpos
  · rw [iteratedDeriv_comp_sub hk hG hu hv he]
    exact tangential_direction _ _ hpos

omit [DecidableEq ι] in
/-- The smooth common metric provides the weight through the full order of
the magnetic or electric jet. -/
theorem weighted_comp_highest {F : Matrix ι ι ℝ → X →L[ℝ] Y}
    {u v : ℝ → Matrix ι ι ℝ} {b₁ b₂ : ℝ → X} {x : ℝ} {n : ℕ}
    (hF : ContDiffAt ℝ n F (u x)) (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x)
    (hb₁ : ContDiffAt ℝ n b₁ x) (hb₂ : ContDiffAt ℝ n b₂ x)
    (he : ∀ j ≤ n, iteratedDeriv j u x = iteratedDeriv j v x)
    (hb : ∀ j < n, iteratedDeriv j b₁ x = iteratedDeriv j b₂ x) :
    iteratedDeriv n (fun t => F (u t) (b₁ t)) x -
      iteratedDeriv n (fun t => F (v t) (b₂ t)) x =
      F (u x) (iteratedDeriv n b₁ x - iteratedDeriv n b₂ x) := by
  have hux : u x = v x := by simpa only [iteratedDeriv_zero] using he 0 (Nat.zero_le _)
  exact weighted_highest_jet (hF.comp x hu) ((hux ▸ hF).comp x hv) hb₁ hb₂
    (fun j hj => iteratedDeriv_comp_eq (hF.of_le (by exact_mod_cast hj))
      (hu.of_le (by exact_mod_cast hj)) (hv.of_le (by exact_mod_cast hj))
        (fun i hi => he i (hi.trans hj))) hb

def electricWeight (A : Matrix ι ι ℝ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.lsmul ℝ ℂ (normalDensity A : ℂ)

theorem electric_highest_jet {u v : ℝ → Matrix ι ι ℝ} {q₁ q₂ : ℝ → ℂ} {x : ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) (hpos : 0 < (u x).det)
    (hq₁ : ContDiffAt ℝ n q₁ x) (hq₂ : ContDiffAt ℝ n q₂ x)
    (he : ∀ j ≤ n, iteratedDeriv j u x = iteratedDeriv j v x)
    (hq : ∀ j < n, iteratedDeriv j q₁ x = iteratedDeriv j q₂ x) :
    iteratedDeriv n (fun t => (normalDensity (u t) : ℂ) * q₁ t) x -
      iteratedDeriv n (fun t => (normalDensity (v t) : ℂ) * q₂ t) x =
      (normalDensity (u x) : ℂ) * (iteratedDeriv n q₁ x - iteratedDeriv n q₂ x) := by
  have hJ : ContDiffAt ℝ n normalDensity (u x) :=
    (det_smooth (n := (n : ℕ∞ω))).contDiffAt.sqrt hpos.ne'
  have hF : ContDiffAt ℝ n electricWeight (u x) :=
    (ContinuousLinearMap.lsmul ℝ (E := ℂ) ℂ).contDiff.contDiffAt.comp _ (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hJ)
  exact weighted_comp_highest hF hu hv hq₁ hq₂ he hq

open scoped Matrix

private def matrixPhasePair (ξ : ι → ℝ) : Matrix ι ι ℝ →L[ℝ] (ι → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B => LinearMap.toContinuousLinearMap {
      toFun := fun D => 2 * ∑ i, D i * ((B *ᵥ ξ) i : ℝ)
      map_add' := fun D E => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r D => by
        simp only [RingHom.id_apply, Pi.smul_apply, Complex.real_smul, mul_assoc, ← Finset.mul_sum]
        ring }
    map_add' := fun B C => by
      ext D
      change 2 * (∑ i, D i * (((B + C) *ᵥ ξ) i : ℝ)) =
        2 * (∑ i, D i * ((B *ᵥ ξ) i : ℝ)) + 2 * (∑ i, D i * ((C *ᵥ ξ) i : ℝ))
      simp only [Matrix.add_mulVec, Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
    map_smul' := fun r B => by
      ext D
      change 2 * (∑ i, D i * (((r • B) *ᵥ ξ) i : ℝ)) =
        (r : ℂ) * (2 * (∑ i, D i * ((B *ᵥ ξ) i : ℝ)))
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      simp_rw [mul_left_comm (D _) (r : ℂ), ← Finset.mul_sum]
      ring }

theorem magnetic_highest_jet {u v : ℝ → Matrix ι ι ℝ} {a₁ a₂ : ℝ → ι → ℂ} {x : ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) (hpos : 0 < (u x).det)
    (ha₁ : ContDiffAt ℝ n a₁ x) (ha₂ : ContDiffAt ℝ n a₂ x)
    (he : ∀ j ≤ n, iteratedDeriv j u x = iteratedDeriv j v x)
    (ha : ∀ j < n, iteratedDeriv j a₁ x = iteratedDeriv j a₂ x) (ξ : ι → ℝ) :
    iteratedDeriv n (fun t => 2 * ∑ i, a₁ t i * ((tangentialDensity (u t) *ᵥ ξ) i : ℝ)) x -
      iteratedDeriv n (fun t => 2 * ∑ i, a₂ t i * ((tangentialDensity (v t) *ᵥ ξ) i : ℝ)) x =
      (2 * (normalDensity (u x) : ℂ)) *
        ∑ i, (iteratedDeriv n a₁ x - iteratedDeriv n a₂ x) i * (((u x)⁻¹ *ᵥ ξ) i : ℝ) := by
  have hJ : ContDiffAt ℝ n normalDensity (u x) :=
    (det_smooth (n := (n : ℕ∞ω))).contDiffAt.sqrt hpos.ne'
  have hG : ContDiffAt ℝ n tangentialDensity (u x) :=
    hJ.smul (inverse_smooth _ hpos.ne'.isUnit)
  have hh := weighted_comp_highest ((matrixPhasePair ξ).contDiff.contDiffAt.comp (u x) hG)
    hu hv ha₁ ha₂ he ha
  change iteratedDeriv n (fun t => 2 * ∑ i, a₁ t i * ((tangentialDensity (u t) *ᵥ ξ) i : ℝ)) x -
    iteratedDeriv n (fun t => 2 * ∑ i, a₂ t i * ((tangentialDensity (v t) *ᵥ ξ) i : ℝ)) x =
    2 * ∑ i, (iteratedDeriv n a₁ x - iteratedDeriv n a₂ x) i *
    ((tangentialDensity (u x) *ᵥ ξ) i : ℝ) at hh
  rw [hh]
  simp only [tangentialDensity, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  simp_rw [mul_left_comm _ (normalDensity (u x) : ℂ), ← Finset.mul_sum]
  ring

end LocalCalderon.GlobalN1.WeightedJet
