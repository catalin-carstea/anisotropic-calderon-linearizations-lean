module

public import Proof.LocalCalderon.Thm21Defs
import Mathlib

/-! Node A2 support: the identification `P n = E n × E n ≃ E (n+n)` as a continuous linear
equivalence that preserves Lebesgue measure, and the translation of partial derivatives. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PU
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The concatenation map `(x, y) ↦ (x, y) ∈ ℝ^{n+n}`. -/
def peFun (p : P n) : E (n + n) :=
  WithLp.toLp 2 (fun I => Fin.addCases (fun i => p.1 i) (fun i => p.2 i) I)

/-- Splitting `ℝ^{n+n}` into two blocks. -/
def peInv (z : E (n + n)) : P n :=
  (WithLp.toLp 2 (fun i => z (Fin.castAdd n i)), WithLp.toLp 2 (fun i => z (Fin.natAdd n i)))

theorem peFun_castAdd (p : P n) (i : Fin n) : peFun p (Fin.castAdd n i) = p.1 i := by
  simp only [peFun, Fin.addCases_left]

theorem peFun_natAdd (p : P n) (i : Fin n) : peFun p (Fin.natAdd n i) = p.2 i := by
  simp only [peFun, Fin.addCases_right]

/-- The linear equivalence `P n ≃ₗ E (n+n)`. -/
def peL (n : ℕ) : P n ≃ₗ[ℝ] E (n + n) where
  toFun := peFun
  invFun := peInv
  map_add' p q := by
    ext I
    refine Fin.addCases (fun i => ?_) (fun i => ?_) I
    · show peFun (p + q) (Fin.castAdd n i) = peFun p (Fin.castAdd n i) + peFun q (Fin.castAdd n i)
      rw [peFun_castAdd, peFun_castAdd, peFun_castAdd]; rfl
    · show peFun (p + q) (Fin.natAdd n i) = peFun p (Fin.natAdd n i) + peFun q (Fin.natAdd n i)
      rw [peFun_natAdd, peFun_natAdd, peFun_natAdd]; rfl
  map_smul' c p := by
    ext I
    refine Fin.addCases (fun i => ?_) (fun i => ?_) I
    · show peFun (c • p) (Fin.castAdd n i) = c * peFun p (Fin.castAdd n i)
      rw [peFun_castAdd, peFun_castAdd]; rfl
    · show peFun (c • p) (Fin.natAdd n i) = c * peFun p (Fin.natAdd n i)
      rw [peFun_natAdd, peFun_natAdd]; rfl
  left_inv p := by
    ext i
    · simp only [peInv]; exact peFun_castAdd p i
    · simp only [peInv]; exact peFun_natAdd p i
  right_inv z := by
    ext I
    refine Fin.addCases (fun i => ?_) (fun i => ?_) I
    · show peFun (peInv z) (Fin.castAdd n i) = _
      rw [peFun_castAdd]; rfl
    · show peFun (peInv z) (Fin.natAdd n i) = _
      rw [peFun_natAdd]; rfl

/-- The continuous linear equivalence `P n ≃L E (n+n)`. -/
def pe (n : ℕ) : P n ≃L[ℝ] E (n + n) := (peL n).toContinuousLinearEquiv

theorem pe_apply (p : P n) : pe n p = peFun p := rfl

theorem pe_symm_apply (z : E (n + n)) : (pe n).symm z = peInv z := rfl

theorem pe_castAdd (p : P n) (i : Fin n) : pe n p (Fin.castAdd n i) = p.1 i := peFun_castAdd p i

theorem pe_natAdd (p : P n) (i : Fin n) : pe n p (Fin.natAdd n i) = p.2 i := peFun_natAdd p i

theorem pe_symm_fst (z : E (n + n)) (i : Fin n) : ((pe n).symm z).1 i = z (Fin.castAdd n i) := rfl

theorem pe_symm_snd (z : E (n + n)) (i : Fin n) : ((pe n).symm z).2 i = z (Fin.natAdd n i) := rfl

/-- First projection of `E (n+n)`. -/
def proj1 (z : E (n + n)) : E n := ((pe n).symm z).1

/-- Second projection of `E (n+n)`. -/
def proj2 (z : E (n + n)) : E n := ((pe n).symm z).2

theorem pe_apply_eq_comp : (pe n : P n → E (n + n)) =
    (fun f : Fin (n + n) → ℝ => WithLp.toLp 2 f) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + n) => ℝ) finSumFinEquiv) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).symm ∘
      (Prod.map (fun x : E n => WithLp.ofLp x) (fun x : E n => WithLp.ofLp x)) := by
  funext p
  ext I
  refine Fin.addCases (fun i => ?_) (fun i => ?_) I
  · rw [pe_castAdd]
    simp only [Function.comp_apply]
    have : Fin.castAdd n i = finSumFinEquiv (Sum.inl i) := rfl
    rw [this]
    refine Eq.trans ?_ (Equiv.piCongrLeft_apply_apply (fun _ : Fin (n + n) => ℝ) finSumFinEquiv _ _).symm
    rfl
  · rw [pe_natAdd]
    simp only [Function.comp_apply]
    have : Fin.natAdd n i = finSumFinEquiv (Sum.inr i) := rfl
    rw [this]
    refine Eq.trans ?_ (Equiv.piCongrLeft_apply_apply (fun _ : Fin (n + n) => ℝ) finSumFinEquiv _ _).symm
    rfl

theorem pe_measurePreserving : MeasurePreserving (pe n) volume volume := by
  rw [pe_apply_eq_comp]
  have h1 : MeasurePreserving (fun x : E n => WithLp.ofLp x) volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have h2 : MeasurePreserving (Prod.map (fun x : E n => WithLp.ofLp x)
      (fun x : E n => WithLp.ofLp x)) volume volume := h1.prod h1
  have h3 := (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin n ⊕ Fin n => ℝ)).comp h2
  have h4 := (volume_measurePreserving_piCongrLeft (fun _ : Fin (n + n) => ℝ)
    finSumFinEquiv).comp h3
  have h5 : MeasurePreserving (fun f : Fin (n + n) → ℝ => (WithLp.toLp 2 f : E (n + n)))
      volume volume := PiLp.volume_preserving_toLp (Fin (n + n))
  exact h5.comp h4


/-! ## Partial derivatives on the product -/

/-- The coordinate directions of the product. -/
def dirv : Fin n ⊕ Fin n → P n
  | Sum.inl i => (axis i, 0)
  | Sum.inr i => (0, axis i)

/-- Partial derivative of a function on the product along a coordinate direction. -/
def pd (Φ : P n → ℂ) (s : Fin n ⊕ Fin n) (p : P n) : ℂ := fderiv ℝ Φ p (dirv s)

theorem pe_dirv (s : Fin n ⊕ Fin n) : pe n (dirv s) = axis (finSumFinEquiv s) := by
  rcases s with i | i
  · ext I
    refine Fin.addCases (fun j => ?_) (fun j => ?_) I
    · rw [pe_castAdd]
      simp [dirv, axis]
    · rw [pe_natAdd]
      simp [dirv, axis, Fin.ext_iff]; omega
  · ext I
    refine Fin.addCases (fun j => ?_) (fun j => ?_) I
    · rw [pe_castAdd]
      simp [dirv, axis, Fin.ext_iff]; omega
    · rw [pe_natAdd]
      simp [dirv, axis, Fin.ext_iff]

theorem pe_symm_axis (s : Fin n ⊕ Fin n) : (pe n).symm (axis (finSumFinEquiv s)) = dirv s := by
  rw [← pe_dirv]; exact ContinuousLinearEquiv.symm_apply_apply _ _

theorem d1_comp_pe_symm {Φ : P n → ℂ} {p : P n} (h : DifferentiableAt ℝ Φ p)
    (s : Fin n ⊕ Fin n) : d1 (Φ ∘ (pe n).symm) (finSumFinEquiv s) (pe n p) = pd Φ s p := by
  have e : (pe n).symm (pe n p) = p := ContinuousLinearEquiv.symm_apply_apply _ _
  have h' : DifferentiableAt ℝ Φ ((pe n).symm (pe n p)) := by rw [e]; exact h
  have := ((h'.hasFDerivAt).comp (pe n p) ((pe n).symm.hasFDerivAt)).fderiv
  unfold d1 pd
  rw [this, e]
  simp [pe_symm_axis]

theorem differentiableAt_pd {Φ : P n → ℂ} {p : P n} (h : ContDiffAt ℝ 2 Φ p) (s : Fin n ⊕ Fin n) :
    DifferentiableAt ℝ (pd Φ s) p := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ Φ) p := h.fderiv_right (m := 1) (by norm_num)
  exact (h1.clm_apply contDiffAt_const).differentiableAt one_ne_zero

theorem d2_comp_pe_symm {Φ : P n → ℂ} {p : P n} (h : ContDiffAt ℝ 2 Φ p)
    (s t : Fin n ⊕ Fin n) :
    d2 (Φ ∘ (pe n).symm) (finSumFinEquiv s) (finSumFinEquiv t) (pe n p) =
      pd (pd Φ t) s p := by
  have hev : ∀ᶠ q in nhds p, ContDiffAt ℝ 2 Φ q := h.eventually (by simp)
  have hev' : ∀ᶠ w in nhds (pe n p), ContDiffAt ℝ 2 Φ ((pe n).symm w) := by
    have hc : ContinuousAt (pe n).symm (pe n p) := (pe n).symm.continuous.continuousAt
    have e : (pe n).symm (pe n p) = p := ContinuousLinearEquiv.symm_apply_apply _ _
    exact hc.eventually (by rw [e]; exact hev)
  have h1 : (fun w => fderiv ℝ (Φ ∘ (pe n).symm) w (axis (finSumFinEquiv t))) =ᶠ[nhds (pe n p)]
      (pd Φ t ∘ (pe n).symm) := by
    filter_upwards [hev'] with w hw
    have := d1_comp_pe_symm (Φ := Φ) (p := (pe n).symm w)
      (hw.differentiableAt (by norm_num)) t
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    exact this
  unfold d2
  rw [h1.fderiv_eq]
  exact d1_comp_pe_symm (differentiableAt_pd h t) s


/-! ## Slices -/

theorem d1_slice_fst {Φ : P n → ℂ} {x y : E n} (h : DifferentiableAt ℝ Φ (x, y)) (i : Fin n) :
    d1 (fun x' => Φ (x', y)) i x = pd Φ (Sum.inl i) (x, y) := by
  have := (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)).fderiv
  unfold d1 pd
  simp [Function.comp_def] at this
  rw [this]; simp [dirv]

theorem d1_slice_snd {Φ : P n → ℂ} {x y : E n} (h : DifferentiableAt ℝ Φ (x, y)) (i : Fin n) :
    d1 (fun y' => Φ (x, y')) i y = pd Φ (Sum.inr i) (x, y) := by
  have := (h.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).fderiv
  unfold d1 pd
  simp [Function.comp_def] at this
  rw [this]; simp [dirv]

theorem d2_slice_fst {Φ : P n → ℂ} {x y : E n} (h : ContDiffAt ℝ 2 Φ (x, y)) (i k : Fin n) :
    d2 (fun x' => Φ (x', y)) i k x = pd (pd Φ (Sum.inl k)) (Sum.inl i) (x, y) := by
  have hev : ∀ᶠ q in nhds (x, y), ContDiffAt ℝ 2 Φ q := h.eventually (by simp)
  have hc : ContinuousAt (fun x' : E n => (x', y)) x := by fun_prop
  have hev' : ∀ᶠ x' in nhds x, ContDiffAt ℝ 2 Φ (x', y) := hc.eventually hev
  have h1 : (fun z => fderiv ℝ (fun x' => Φ (x', y)) z (axis k)) =ᶠ[nhds x]
      (fun x' => pd Φ (Sum.inl k) (x', y)) := by
    filter_upwards [hev'] with x' hx'
    exact d1_slice_fst (hx'.differentiableAt (by norm_num)) k
  unfold d2
  rw [h1.fderiv_eq]
  exact d1_slice_fst (differentiableAt_pd h _) i

theorem d2_slice_snd {Φ : P n → ℂ} {x y : E n} (h : ContDiffAt ℝ 2 Φ (x, y)) (i k : Fin n) :
    d2 (fun y' => Φ (x, y')) i k y = pd (pd Φ (Sum.inr k)) (Sum.inr i) (x, y) := by
  have hev : ∀ᶠ q in nhds (x, y), ContDiffAt ℝ 2 Φ q := h.eventually (by simp)
  have hc : ContinuousAt (fun y' : E n => (x, y')) y := by fun_prop
  have hev' : ∀ᶠ y' in nhds y, ContDiffAt ℝ 2 Φ (x, y') := hc.eventually hev
  have h1 : (fun z => fderiv ℝ (fun y' => Φ (x, y')) z (axis k)) =ᶠ[nhds y]
      (fun y' => pd Φ (Sum.inr k) (x, y')) := by
    filter_upwards [hev'] with y' hy'
    exact d1_slice_snd (hy'.differentiableAt (by norm_num)) k
  unfold d2
  rw [h1.fderiv_eq]
  exact d1_slice_snd (differentiableAt_pd h _) i

end LocalCalderon.Thm21.PU
