module

public import Proof.LocalCalderon.GlobalN1FullResidual

public section
noncomputable section
open Polynomial Set Finset
open scoped ContDiff

namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "H" => Y × ℝ

theorem fullProfile_zero_order {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ) (y : Y) (s : ℝ) :
    B.fullProfile hU hK q hq a 0 (y, s) = Real.exp (-B.kappa y * s) • a y := by
  simp [fullProfile, fullLayerPolynomial, triangularLayerPolynomial_zero, polynomialProfile]

theorem fullWave_contDiff {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (h : ℝ) :
    ContDiff ℝ ∞ (B.fullWave hU hK q hq a η M h) := by
  unfold fullWave
  exact ContDiff.sum fun j _ => contDiff_const.mul
    (contDiff_normalCutoffWave η.contDiff
      (contDiff_scaledPlaneWave ξ h (B.fullProfile_contDiff hU hK q hq a hKU ha ha0 j)))

theorem fullWave_tsupport_subset {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (h : ℝ) :
    tsupport (B.fullWave hU hK q hq a η M h) ⊆ K ×ˢ tsupport (η : ℝ → ℝ) := by
  apply closure_minimal _ (hK.prod (isClosed_tsupport _))
  intro p hp
  by_contra hnot
  have hz (j : ℕ) :
      cutoffProfileFamily η B.kappa (B.fullLayerPolynomial hU hK q hq a j) h p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hnot (cutoffProfileFamily_tsupport_subset
      η B.kappa _ h hK (B.fullLayerPolynomial_properties hU hK q hq a ha ha0 j).2.2 hm))
  apply hp
  unfold fullWave
  apply sum_eq_zero
  intro j hj
  calc
    _ = (h ^ j : ℂ) * tangentialWave ξ h p.1 *
        cutoffProfileFamily η B.kappa (B.fullLayerPolynomial hU hK q hq a j) h p := by
      simp only [normalCutoffWave, scaledPlaneWave, fullProfile, cutoffProfileFamily,
        polynomialProfileFamily, polynomialProfile, Complex.real_smul]
      ring
    _ = 0 := by rw [hz j, mul_zero]

theorem fullWave_face {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (h : ℝ) (y : Y) :
    B.fullWave hU hK q hq a η M h (y, 0) = tangentialWave ξ h y * a y := by
  unfold fullWave
  rw [sum_eq_single 0]
  · have hη : η 0 = 1 := η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)
    simp [normalCutoffWave, scaledPlaneWave, B.fullProfile_zero_order, hη]
  · intro j hj hj0
    have hz := triangularLayerPolynomial_face_zero B.transportScale a
      (B.transportSystemWithPotential hU hK q hq).forcing j (Nat.pos_of_ne_zero hj0) y
    simp [normalCutoffWave, scaledPlaneWave, fullProfile, fullLayerPolynomial, polynomialProfile, hz]
  · intro h0
    exact (h0 (mem_range.mpr (Nat.zero_lt_succ M))).elim

theorem fullWave_stretched_value {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (y : Y) (s : ℝ) {h : ℝ} (hh : h ≠ 0) :
    B.fullWave hU hK q hq a η M h (y, h * s) =
      tangentialWave ξ h y * ((η (h * s) : ℂ) *
        ∑ j ∈ range (M + 1), (h ^ j : ℂ) * B.fullProfile hU hK q hq a j (y, s)) := by
  simp only [fullWave, normalCutoffWave, scaledPlaneWave, mul_div_cancel_left₀ _ hh, mul_sum]
  apply sum_congr rfl
  intro j hj
  ring

theorem fullWave_stretched_normal {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (hKU : K ⊆ U) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (y : Y) (s : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (h : ℂ) * splitNormal (B.fullWave hU hK q hq a η M h) y (h * s) =
      tangentialWave ξ h y * ∑ j ∈ range (M + 1), (h ^ j : ℂ) *
        stretchedProfileNormal η (B.fullProfile hU hK q hq a j) y s h := by
  let W (j : ℕ) := normalCutoffWave η (scaledPlaneWave ξ h (B.fullProfile hU hK q hq a j))
  have hW (j : ℕ) : ContDiff ℝ ∞ (W j) :=
    contDiff_normalCutoffWave η.contDiff
      (contDiff_scaledPlaneWave ξ h (B.fullProfile_contDiff hU hK q hq a hKU ha ha0 j))
  have hd (j : ℕ) (_ : j ∈ range (M + 1)) : HasDerivAt
      (fun t : ℝ => (h ^ j : ℂ) * W j (y, t))
      ((h ^ j : ℂ) * splitNormal (W j) y (h * s)) (h * s) :=
    (((hW j).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) (h * s)).hasDerivAt.const_mul _
  have hd' : splitNormal (B.fullWave hU hK q hq a η M h) y (h * s) =
      ∑ j ∈ range (M + 1), (h ^ j : ℂ) * splitNormal (W j) y (h * s) :=
    (HasDerivAt.fun_sum hd).deriv
  rw [hd', mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hr := stretchedProfileNormal_read η.contDiff ξ
    (B.fullProfile_contDiff hU hK q hq a hKU ha ha0 j) y s hh
  change (h : ℂ) * splitNormal (W j) y (h * s) = _ at hr
  rw [mul_left_comm, hr]
  ring

theorem fullWave_stretched_tangent {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (hKU : K ⊆ U) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (y : Y) (s : ℝ) (i : Fin n) {h : ℝ} (hh : h ≠ 0) :
    (h : ℂ) * splitFirst (B.fullWave hU hK q hq a η M h) y (h * s) i =
      tangentialWave ξ h y * ∑ j ∈ range (M + 1), (h ^ j : ℂ) *
        stretchedProfileTangent η ξ (B.fullProfile hU hK q hq a j) y s i h := by
  let W (j : ℕ) := normalCutoffWave η (scaledPlaneWave ξ h (B.fullProfile hU hK q hq a j))
  have hW (j : ℕ) : ContDiff ℝ ∞ (W j) :=
    contDiff_normalCutoffWave η.contDiff
      (contDiff_scaledPlaneWave ξ h (B.fullProfile_contDiff hU hK q hq a hKU ha ha0 j))
  let f (j : ℕ) (z : Y) := (h ^ j : ℂ) * W j (z, h * s)
  have hdiff (j : ℕ) : DifferentiableAt ℝ (fun z => W j (z, h * s)) y :=
    ((hW j).comp (contDiff_id.prodMk (contDiff_const (c := h * s)))).differentiable
      (by simp) y
  have hd (j : ℕ) (_ : j ∈ range (M + 1)) :
      HasFDerivAt (f j) (fderiv ℝ (f j) y) y :=
    ((hdiff j).const_mul (h ^ j : ℂ)).hasFDerivAt
  have hd' : splitFirst (B.fullWave hU hK q hq a η M h) y (h * s) i =
      ∑ j ∈ range (M + 1), (h ^ j : ℂ) * splitFirst (W j) y (h * s) i := by
    have hd'' := congrArg (fun L => L (EuclideanSpace.basisFun (Fin n) ℝ i))
      (HasFDerivAt.fun_sum hd).fderiv
    refine hd''.trans ?_
    rw [_root_.sum_apply]
    apply sum_congr rfl
    intro j hj
    change fderiv ℝ (fun z => (h ^ j : ℂ) * W j (z, h * s)) y
      (EuclideanSpace.basisFun (Fin n) ℝ i) = _
    rw [fderiv_const_mul (hdiff j)]
    rfl
  rw [hd', mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hr := stretchedProfileTangent_read η ξ
    (B.fullProfile_contDiff hU hK q hq a hKU ha ha0 j) y s i hh
  change (h : ℂ) * splitFirst (W j) y (h * s) i = _ at hr
  rw [mul_left_comm, hr]
  ring

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

open CalderonPatch.BoundaryLayer

namespace LocalCalderon.GlobalN1

variable {d : ℕ}
local notation "Y" => E d
local notation "H" => Y × ℝ

/-- A finite physical boundary layer with exact trace, supported amplitude,
and uniform exponentially decaying stretched profile jets. -/
theorem exists_full_boundaryLayer_with_potential
    (T : H → Matrix (Fin d) (Fin d) ℝ)
    (τ : H → ℂ) (c : H → Fin d → ℂ) (Q : H → ℂ)
    {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    {O : Set H} (hO : IsOpen O) {U : Set Y} (hUo : IsOpen U)
    (hU : MapsTo (fun y : Y => (y, (0 : ℝ))) U O)
    (hT : ∀ i j, ContDiffOn ℝ ∞ (fun z => T z i j) O)
    (hτ : ContDiffOn ℝ ∞ τ O) (hc : ∀ i, ContDiffOn ℝ ∞ (fun z => c z i) O)
    (hQ : ContDiffOn ℝ ∞ Q O)
    (hSym : ∀ z ∈ O, ∀ i j, T z i j = T z j i) (hp : ∀ y ∈ U, (T (y, 0)).PosDef)
    {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    (a : Y → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (hrect : K ×ˢ Icc (0 : ℝ) η.rOut ⊆ O) (M : ℕ) :
    let B := boundaryLayerCoeffsOfSplit T τ c hξ hO hU hT hτ hc hSym hp
    let q := normalTaylorCoeff Q
    let hq := normalTaylorCoeff_smooth hO hQ hU
    let V := B.fullProfile hUo hK.isClosed q hq a
    let W := B.fullWave hUo hK.isClosed q hq a η M
    (∀ h : ℝ, ContDiff ℝ ∞ (W h) ∧ tsupport (W h) ⊆ K ×ˢ tsupport (η : ℝ → ℝ) ∧
      ∀ y, W h (y, 0) = tangentialWave ξ h y * a y) ∧
    (∀ y s, V 0 (y, s) = Real.exp (-B.kappa y * s) • a y) ∧
    (∀ m : ℕ, ∃ δ J : ℝ, 0 < δ ∧ 0 ≤ J ∧ ∀ j : ℕ, j ≤ M → ∀ y ∈ K, ∀ s : ℝ, 0 ≤ s →
      s ^ m * ‖V j (y, s)‖ ≤ J * Real.exp (-δ * s) ∧
      s ^ m * ‖splitNormal (V j) y s‖ ≤ J * Real.exp (-δ * s) ∧
      (∀ i, s ^ m * ‖splitFirst (V j) y s i‖ ≤ J * Real.exp (-δ * s)) ∧
      (∀ i l, s ^ m * ‖splitSecond (V j) y s i l‖ ≤ J * Real.exp (-δ * s))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : H, p.1 ∈ K → p.2 ∈ Icc (0 : ℝ) η.rOut →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        ‖(h : ℂ) ^ 2 * (complexSplitOperator ((T p).map (Complex.ofReal : ℝ → ℂ)) (τ p) (c p)
          (W h) p.1 p.2 + Q p * W h p)‖ ≤ C * h ^ (M + 1) := by
  dsimp only
  let B := boundaryLayerCoeffsOfSplit T τ c hξ hO hU hT hτ hc hSym hp
  let q := normalTaylorCoeff Q
  have hq := normalTaylorCoeff_smooth hO hQ hU
  refine ⟨fun h => ⟨B.fullWave_contDiff hUo hK.isClosed hKU q hq a ha ha0 η M h,
      B.fullWave_tsupport_subset hUo hK.isClosed q hq a ha ha0 η M h,
      B.fullWave_face hUo hK.isClosed q hq a η M h⟩,
    B.fullProfile_zero_order hUo hK.isClosed q hq a,
    B.exists_uniform_actual_fullLayerJet_moment_exp_bound hUo hK hKU q hq a ha ha0 M, ?_⟩
  exact exists_cutoff_scalar_residual_with_potential T τ c Q hξ hO hUo hU hT hτ hc hQ hSym hp
    hK hKU a ha ha0 η hrect M

end LocalCalderon.GlobalN1
