module

public import Proof.LocalCalderon.GlobalN1LayerMoment

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set MeasureTheory Filter Finset
open scoped Topology ContDiff
open CalderonPatch.BoundaryLayer

variable {d : ℕ}

@[expose] def layerDerivativeOrder {n : ℕ} (i : Option (Fin n)) : ℕ := i.elim 0 (fun _ => 1)

@[expose] def layerRead (W : E (d + 1) → ℂ) (i : Option (Fin (d + 1))) : E (d + 1) → ℂ :=
  i.elim W (fun i => partialD i W)

theorem layerRead_continuous {W : E (d + 1) → ℂ} (hW : ContDiff ℝ ∞ W)
    (i : Option (Fin (d + 1))) : Continuous (layerRead W i) := by
  cases i with
  | none => exact hW.continuous
  | some i => exact (hW.continuous_fderiv (by simp)).clm_apply continuous_const

theorem layerRead_tsupport_subset (W : E (d + 1) → ℂ) (i : Option (Fin (d + 1))) :
    tsupport (layerRead W i) ⊆ tsupport W := by
  cases i with
  | none => exact Subset.rfl
  | some i =>
    apply closure_minimal _ (isClosed_tsupport W)
    intro p hp
    by_contra h
    exact hp (partialD_eq_zero_of_notMem_tsupport h i)

theorem StretchedLayer.read_eq
    {ξ : Fin d → ℝ} {a : E d → ℂ} {ρ : E d → ℝ} {K : Set (E d)} {R : ℝ}
    (L : StretchedLayer ξ a ρ K R) (k : ℕ) (z : E d) (s : ℝ)
    (i : Option (Fin (d + 1))) :
    (reciprocalFrequency k : ℂ) ^ layerDerivativeOrder i *
      layerRead (L.wave k) i (euclideanCollar d (z, reciprocalFrequency k * s)) =
        tangentialWave ξ (reciprocalFrequency k) z * L.jet k (z, s) i := by
  cases i with
  | none => simpa [layerDerivativeOrder, layerRead] using L.value_read k z s
  | some i => simpa [layerDerivativeOrder, layerRead] using L.first_read k z s i

@[expose] def layerDegree {n : ℕ} (r : ℕ) (i j : Option (Fin n)) : ℕ :=
  r + layerDerivativeOrder i + layerDerivativeOrder j - 2

@[expose] def layerExcess {n : ℕ} (r : ℕ) (i j : Option (Fin n)) : ℕ :=
  2 - (r + layerDerivativeOrder i + layerDerivativeOrder j)

@[expose] def layerMonomial (F : E d × ℝ → ℂ) (U V : E (d + 1) → ℂ)
    (i j : Option (Fin (d + 1))) (y : E (d + 1)) : ℂ :=
  F ((euclideanCollar d).symm y) * layerRead U i y * layerRead V j y

@[expose] def layerMonomialMoment
    (ξ : Fin d → ℝ) (a b : E d → ℂ) (ρ σ : E d → ℝ)
    (F : E d × ℝ → ℂ) (r : ℕ) (i j : Option (Fin (d + 1))) (z : E d) : ℂ :=
  if layerExcess r i j = 0 then
    iteratedDeriv (layerDegree r i j) (fun t => F (z, t)) 0 *
      normalLayerJetLimit ξ a ρ i z * normalLayerJetLimit (-ξ) b σ j z /
      ((ρ z + σ z : ℝ) : ℂ) ^ (layerDegree r i j + 1)
  else 0

theorem layerMonomial_continuous {F : E d × ℝ → ℂ} (hF : Continuous F)
    {U V : E (d + 1) → ℂ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (i j : Option (Fin (d + 1))) : Continuous (layerMonomial F U V i j) :=
  ((hF.comp (euclideanCollar d).symm.continuous).mul (layerRead_continuous hU i)).mul
    (layerRead_continuous hV j)

theorem layerMonomial_tsupport_subset (F : E d × ℝ → ℂ) (U V : E (d + 1) → ℂ)
    (i j : Option (Fin (d + 1))) : tsupport (layerMonomial F U V i j) ⊆ tsupport U := by
  apply closure_minimal _ (isClosed_tsupport U)
  intro p hp
  by_contra h
  have hz : layerRead U i p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hp => h (layerRead_tsupport_subset U i hp))
  exact hp (by simp [layerMonomial, hz])

private theorem layer_scale_factor {c : ℂ} (hc : c ≠ 0) (r w w' : ℕ) :
    (c / c ^ r) * c / (c ^ w * c ^ w') =
      c ^ (2 - (r + w + w')) * (c ^ (r + w + w' - 2))⁻¹ := by
  have h : 2 + (r + w + w' - 2) = r + w + w' + (2 - (r + w + w')) := by omega
  have he := congrArg (fun n : ℕ => c ^ n) h
  simp only [pow_add, pow_two] at he
  field_simp
  linear_combination he

theorem StretchedLayer.scaled_monomial_integral
    {ξ : Fin d → ℝ} {a b : E d → ℂ} {ρ σ : E d → ℝ} {K : Set (E d)} {R : ℝ}
    (L : StretchedLayer ξ a ρ K R) (T : StretchedLayer (-ξ) b σ K R)
    (hK : IsCompact K) (r k : ℕ) (i j : Option (Fin (d + 1)))
    (F : E d × ℝ → ℂ) (hF : Continuous F) :
    let h : ℂ := reciprocalFrequency k
    (h / h ^ r) * (∫ y in G9.up, layerMonomial F (L.wave k) (T.wave k) i j y) =
      h ^ layerExcess r i j *
        ∫ p, stretchScalar F (layerDegree r i j) k p * (L.jet k p i * T.jet k p j)
          ∂(((volume : Measure (E d)).restrict K).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  dsimp only
  let h : ℝ := reciprocalFrequency k
  let c : ℂ := h
  let u := layerMonomial F (L.wave k) (T.wave k) i j
  have hh : 0 < h := reciprocalFrequency_pos k
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hu := layerMonomial_continuous hF (L.smooth k) (T.smooth k) i j
  have hs : tsupport u ⊆ euclideanCollar d '' (K ×ˢ Icc (-R) R) :=
    (layerMonomial_tsupport_subset _ _ _ _ _).trans (L.support k)
  have huc : HasCompactSupport u :=
    ((hK.prod isCompact_Icc).image (euclideanCollar d).continuous).of_isClosed_subset (isClosed_tsupport u) hs
  have hz z (hzK : z ∉ K) t (_ : 0 < t) : u (euclideanCollar d (z, t)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hy
    obtain ⟨p, hp, he⟩ := hs hy
    rw [(euclideanCollar d).injective he] at hp
    exact hzK hp.1
  rw [integral_collar_stretch hK.measurableSet u hu huc hz hh, ← mul_assoc, ← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  let y := euclideanCollar d (p.1, h * p.2)
  let wi := layerDerivativeOrder i
  let wj := layerDerivativeOrder j
  let φ := tangentialWave ξ h p.1
  let ψ := tangentialWave (-ξ) h p.1
  have hφ : φ * ψ = 1 := tangentialWave_neg_mul ξ h p.1
  have e₁ : layerRead (L.wave k) i y = (φ * L.jet k p i) / c ^ wi :=
    (eq_div_iff (pow_ne_zero _ hc)).2 (by
      rw [mul_comm (layerRead (L.wave k) i y)]
      exact L.read_eq k p.1 p.2 i)
  have e₂ : layerRead (T.wave k) j y = (ψ * T.jet k p j) / c ^ wj :=
    (eq_div_iff (pow_ne_zero _ hc)).2 (by
      rw [mul_comm (layerRead (T.wave k) j y)]
      exact T.read_eq k p.1 p.2 j)
  change (c / c^r * c) * (F ((euclideanCollar d).symm y) *
    layerRead (L.wave k) i y * layerRead (T.wave k) j y) =
      c ^ layerExcess r i j *
        (stretchScalar F (layerDegree r i j) k p * (L.jet k p i * T.jet k p j))
  rw [e₁, e₂]
  simp only [y, ContinuousLinearEquiv.symm_apply_apply]
  calc
    _ = ((c / c^r) * c / (c^wi * c^wj)) *
        ((φ * ψ) * (F (p.1, h * p.2) * (L.jet k p i * T.jet k p j))) := by
      field_simp <;> ring
    _ = _ := by
      rw [layer_scale_factor hc, hφ, one_mul]
      unfold layerDegree layerExcess stretchScalar
      change _ = c ^ (2 - (r + wi + wj)) *
        ((c ^ (r + wi + wj - 2))⁻¹ * F (p.1, h * p.2) * (L.jet k p i * T.jet k p j))
      ring


theorem StretchedLayer.tendsto_scaled_monomial
    {ξ : Fin d → ℝ} {a b : E d → ℂ} {ρ σ : E d → ℝ} {K : Set (E d)} {R : ℝ}
    (L : StretchedLayer ξ a ρ K R) (T : StretchedLayer (-ξ) b σ K R)
    (hK : IsCompact K) (hR : 0 < R) (hr : ∀ z ∈ K, 0 < ρ z + σ z)
    (r : ℕ) (i j : Option (Fin (d + 1))) {F : E d × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hvan : ∀ z ∈ K, ∀ l < layerDegree r i j, iteratedDeriv l (fun t => F (z, t)) 0 = 0) :
    let M := layerMonomialMoment ξ a b ρ σ F r i j
    (∀ k, IntegrableOn (layerMonomial F (L.wave k) (T.wave k) i j) G9.up) ∧
    IntegrableOn M K ∧
    Tendsto (fun k => ((reciprocalFrequency k : ℂ) / (reciprocalFrequency k : ℂ)^r) *
      ∫ y in G9.up, layerMonomial F (L.wave k) (T.wave k) i j y) atTop (𝓝 (∫ z in K, M z)) := by
  dsimp only
  let s := layerDegree r i j
  let e := layerExcess r i j
  let D (z : E d) := iteratedDeriv s (fun t => F (z, t)) 0
  obtain ⟨hl, C, hC, hb⟩ := stretchScalar_of_low_jets hK hR s hF hvan
  obtain ⟨_, hInt, hLim⟩ := L.tendsto_jetProductMoment T hK i j s F D hF.continuous hr hC hb hl
  have hi (k : ℕ) : IntegrableOn (layerMonomial F (L.wave k) (T.wave k) i j) G9.up := by
    have hc : HasCompactSupport (layerMonomial F (L.wave k) (T.wave k) i j) :=
      ((hK.prod isCompact_Icc).image (euclideanCollar d).continuous).of_isClosed_subset
        (isClosed_tsupport _) ((layerMonomial_tsupport_subset _ _ _ _ _).trans (L.support k))
    exact ((layerMonomial_continuous hF.continuous (L.smooth k) (T.smooth k) i j
      ).integrable_of_hasCompactSupport hc).integrableOn
  have he₀ : e = 0 ↔ layerExcess r i j = 0 := Iff.rfl
  refine ⟨hi, ?_, ?_⟩
  · by_cases he : e = 0
    · apply hInt.congr
      exact Eventually.of_forall fun z => (if_pos (he₀.mp he)).symm
    · apply (integrable_zero (E d) ℂ (volume.restrict K)).congr
      exact Eventually.of_forall fun z => (if_neg (he₀.not.mp he)).symm
  · have heq (k) := L.scaled_monomial_integral T hK r k i j F hF.continuous
    have hh : Tendsto (fun k => (reciprocalFrequency k : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_reciprocalFrequency
    have hl' := ((hh.pow e).mul hLim).congr (fun k => (heq k).symm)
    by_cases he : e = 0
    · simpa only [he, pow_zero, one_mul, layerMonomialMoment, if_pos (he₀.mp he), D, s] using hl'
    · simpa only [zero_pow he, zero_mul, layerMonomialMoment, if_neg (he₀.not.mp he),
        integral_zero] using hl'


theorem StretchedLayer.tendsto_scaled_monomial_sum
    {ξ : Fin d → ℝ} {a b : E d → ℂ} {ρ σ : E d → ℝ} {K : Set (E d)} {R : ℝ}
    (L : StretchedLayer ξ a ρ K R) (T : StretchedLayer (-ξ) b σ K R)
    (hK : IsCompact K) (hR : 0 < R) (hr : ∀ z ∈ K, 0 < ρ z + σ z)
    (r : ℕ) {I : Type*} [Fintype I]
    (i j : I → Option (Fin (d + 1))) (F : I → E d × ℝ → ℂ)
    (hF : ∀ s, ContDiff ℝ ∞ (F s))
    (hvan : ∀ s z, z ∈ K → ∀ l < layerDegree r (i s) (j s),
      iteratedDeriv l (fun t => F s (z, t)) 0 = 0) :
    Tendsto (fun k => ((reciprocalFrequency k : ℂ) / (reciprocalFrequency k : ℂ)^r) *
      ∫ y in G9.up, ∑ s, layerMonomial (F s) (L.wave k) (T.wave k) (i s) (j s) y) atTop
      (𝓝 (∫ z in K, ∑ s, layerMonomialMoment ξ a b ρ σ (F s) r (i s) (j s) z)) := by
  have h (s : I) := L.tendsto_scaled_monomial T hK hR hr r (i s) (j s) (hF s) (hvan s)
  have ht := tendsto_finsetSum (univ : Finset I) (fun s _ => (h s).2.2)
  have he (k : ℕ) :
      (∫ y in G9.up, ∑ s, layerMonomial (F s) (L.wave k) (T.wave k) (i s) (j s) y) =
        ∑ s, ∫ y in G9.up, layerMonomial (F s) (L.wave k) (T.wave k) (i s) (j s) y := by
    simpa only [_root_.sum_apply] using
      integral_finsetSum (univ : Finset I) (fun s _ => (h s).1 k)
  have he' : (∫ z in K, ∑ s, layerMonomialMoment ξ a b ρ σ (F s) r (i s) (j s) z) =
        ∑ s, ∫ z in K, layerMonomialMoment ξ a b ρ σ (F s) r (i s) (j s) z := by
    simpa only [_root_.sum_apply] using
      integral_finsetSum (univ : Finset I) (fun s _ => (h s).2.1)
  rw [he']
  refine ht.congr (fun k => ?_)
  rw [he, mul_sum]


@[expose] def collarCoefficient (K : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (M : Fin (d + 1) → ℂ) (Q : ℂ) :
    Option (Fin (d + 1)) × Option (Fin (d + 1)) → ℂ
  | (none, none) => Q
  | (none, some j) => Complex.I * M j
  | (some i, none) => -Complex.I * M i
  | (some i, some j) => K i j

theorem collarCoefficient_sub
    (K K' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (M M' : Fin (d + 1) → ℂ) (Q Q' : ℂ)
    (ij : Option (Fin (d + 1)) × Option (Fin (d + 1))) :
    collarCoefficient K M Q ij - collarCoefficient K' M' Q' ij =
      collarCoefficient (K - K') (M - M') (Q - Q') ij := by
  obtain ⟨i,j⟩ := ij
  cases i <;> cases j <;> simp [collarCoefficient, mul_sub]

theorem collarFormDensity_eq_sum
    (K : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (hK : ∀ i j, K i j = K j i)
    (A : Fin (d + 1) → ℂ) (Q u v : ℂ) (du dv : Fin (d + 1) → ℂ) :
    collarFormDensity K A Q u v du dv =
      ∑ ij : Option (Fin (d + 1)) × Option (Fin (d + 1)),
        collarCoefficient K (weightedMagnetic K A) (weightedElectric K A Q) ij *
          ij.1.elim u du * ij.2.elim v dv := by
  rw [collarFormDensity_expansion K hK, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Fintype.sum_option, collarCoefficient, Option.elim, sum_add_distrib]
  have hswap : (∑ i, ∑ j, K i j * du i * dv j) = ∑ j, ∑ i, K i j * du i * dv j := by
    rw [sum_comm]
  rw [hswap]
  have e₁ : (∑ j, Complex.I * weightedMagnetic K A j * u * dv j) =
      ∑ j, weightedMagnetic K A j * (Complex.I * (u * dv j)) := by
    apply sum_congr rfl
    intro j _
    ring
  have e₂ : (∑ i, -Complex.I * weightedMagnetic K A i * du i * v) =
      -∑ i, weightedMagnetic K A i * (Complex.I * (du i * v)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  simp only [mul_sub, sum_sub_distrib, e₁, e₂]
  ring


theorem layerMonomialMoment_amplitude
    (ξ : Fin d → ℝ) (a b : E d → ℂ) (ρ σ : E d → ℝ)
    (F : E d × ℝ → ℂ) (r : ℕ) (i j : Option (Fin (d + 1))) (z : E d) :
    layerMonomialMoment ξ a b ρ σ F r i j z =
      (a z * b z) * layerMonomialMoment ξ 1 1 ρ σ F r i j z := by
  by_cases he : layerExcess r i j = 0
  · simp only [layerMonomialMoment, if_pos he, normalLayerJetLimit, Pi.one_apply, mul_one,
      div_eq_mul_inv]
    ring
  · simp [layerMonomialMoment, if_neg he]

theorem layerMonomialMoment_continuousOn
    (ξ : Fin d → ℝ) {a b : E d → ℂ} {ρ σ : E d → ℝ} {V : Set (E d)}
    (ha : ContinuousOn a V) (hb : ContinuousOn b V)
    (hρ : ContinuousOn ρ V) (hσ : ContinuousOn σ V)
    (hp : ∀ z ∈ V, 0 < ρ z + σ z)
    {F : E d × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (r : ℕ) (i j : Option (Fin (d + 1))) :
    ContinuousOn (layerMonomialMoment ξ a b ρ σ F r i j) V := by
  by_cases he : layerExcess r i j = 0
  · have hdir (ζ : Fin d → ℝ) {τ : E d → ℝ} (hτ : ContinuousOn τ V) (l : Option (Fin (d + 1))) :
        ContinuousOn (fun z => l.elim 1 (leadingLayerDirection ζ (τ z))) V := by
      cases l with
      | none => exact continuousOn_const
      | some i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (Complex.continuous_ofReal.comp_continuousOn hτ).neg
        · exact continuousOn_const
    have hD := (contDiffOn_normalTaylorCoeff isOpen_univ hF.contDiffOn
      (U := V) (fun _ _ => mem_univ _) (layerDegree r i j)).continuousOn
    have hprod := (hD.mul ((hdir ξ hρ i).mul ha)).mul ((hdir (-ξ) hσ j).mul hb)
    have hden := (Complex.continuous_ofReal.comp_continuousOn (hρ.add hσ)).pow (layerDegree r i j + 1)
    exact (hprod.div hden (fun z hz => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hp z hz).ne'))).congr
      (fun z _ => if_pos he)
  · exact continuousOn_const.congr (fun z _ => if_neg he)

end LocalCalderon.GlobalN1
