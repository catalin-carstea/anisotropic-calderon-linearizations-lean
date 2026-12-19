module
public import Proof.LocalCalderon.CollarF2WeakFlux
public import Proof.LocalCalderon.CollarF2EnergyInput
public import Proof.LocalCalderon.CollarF2NormalizedOp
import Proof.LocalCalderon.ENodeE1Reg
import Proof.LocalCalderon.ProductUCPAdm
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import Proof.LocalCalderon.CollarF2DensityJets
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.ENodeE5Ops
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory TauCeti TopologicalSpace LocalCalderon.Thm21
open scoped Topology ContDiff ENNReal BigOperators
set_option maxSynthPendingDepth 4
variable {n : ℕ}

@[expose] noncomputable def fromProductCLM (n : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (P n →L[ℝ] F) →L[ℝ] (E (n + n) →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ (E (n + n)) (P n) F).flip
    ((PU.pe n).symm : E (n + n) →L[ℝ] P n)

@[expose] noncomputable def fromProductD1 (G : P n → P n →L[ℝ] ℂ) (x : E (n + n)) :
    E (n + n) →L[ℝ] ℂ := fromProductCLM n ℂ (G (PU.peInv x))

@[expose] noncomputable def fromProductD2 (D : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (x : E (n + n)) :
    E (n + n) →L[ℝ] E (n + n) →L[ℝ] ℂ :=
  fromProductCLM n (E (n + n) →L[ℝ] ℂ) ((fromProductCLM n ℂ).comp (D (PU.peInv x)))

/-- Weak H² jets and local square integrability transport to the concatenated
Euclidean coordinates used by the density-weighted annulus test. -/
theorem weak_jets_to_euclidean {O : Opens (P n)} {H : P n → ℂ}
    {G : P n → P n →L[ℝ] ℂ} {D : P n → P n →L[ℝ] P n →L[ℝ] ℂ}
    (hH : HasWeakFDerivOn volume O H G) (hD : HasWeakFDerivOn volume O G D)
    (hLp : ∀ (K : Set (P n)), K ⊆ O → IsCompact K → MemLp H 2 (volume.restrict K) ∧
      MemLp G 2 (volume.restrict K) ∧ MemLp D 2 (volume.restrict K)) :
    let O' : Opens (E (n + n)) := ⟨(PU.pe n).symm ⁻¹' O, O.isOpen.preimage (PU.pe n).symm.continuous⟩
    HasWeakFDerivOn volume O' (H ∘ PU.peInv) (fromProductD1 G) ∧
      HasWeakFDerivOn volume O' (fromProductD1 G) (fromProductD2 D) ∧
      ∀ K, IsCompact K → K ⊆ O' → MemLp (H ∘ PU.peInv) 2 (volume.restrict K) ∧
        MemLp (fromProductD1 G) 2 (volume.restrict K) ∧
        MemLp (fromProductD2 D) 2 (volume.restrict K) := by
  let e := (PU.pe n).symm
  let O' : Opens (E (n + n)) := ⟨e ⁻¹' O, O.isOpen.preimage e.continuous⟩
  have he : MeasurePreserving e volume volume := PU.pe_symm_measurePreserving
  have hmap : MapsTo e O' O := fun _ h => h
  refine ⟨hH.comp_continuousLinearEquiv e he hmap,
    (hD.clm_comp (fromProductCLM n ℂ)).comp_continuousLinearEquiv e he hmap, ?_⟩
  intro K hK hKO
  have hK' : IsCompact (e '' K) := hK.image e.continuous
  have hK'O : e '' K ⊆ O := fun _ ⟨x, hx, heq⟩ => heq ▸ hKO hx
  have hmp := he.restrict_preimage_emb e.toHomeomorph.measurableEmbedding (e '' K)
  rw [e.injective.preimage_image] at hmp
  obtain ⟨hHl, hGl, hDl⟩ := hLp _ hK'O hK'
  refine ⟨hHl.comp_measurePreserving hmp,
    (hGl.comp_measurePreserving hmp).continuousLinearMap_comp (fromProductCLM n ℂ), ?_⟩
  let L := (fromProductCLM n (E (n + n) →L[ℝ] ℂ)).comp
    (ContinuousLinearMap.compL ℝ (P n) (P n →L[ℝ] ℂ) (E (n + n) →L[ℝ] ℂ)
      (fromProductCLM n ℂ))
  exact (hDl.comp_measurePreserving hmp).continuousLinearMap_comp L

@[expose] noncomputable def coordinateOpJet {N : ℕ} (L : Op N) (U : E N → ℂ)
    (G : E N → E N →L[ℝ] ℂ) (D : E N → E N →L[ℝ] E N →L[ℝ] ℂ) (x : E N) : ℂ :=
  -(∑ i, ∑ j, L.a x i j * D x (axis i) (axis j)) +
    ∑ i, L.b x i * G x (axis i) + L.c x * U x

/-- The coordinate sum operator on the transported jets is exactly the sum
of the two product factor operators, independently of differentiability. -/
theorem sumFactorOp_jet (L₁ L₂ : Op n) (H : P n → ℂ)
    (G : P n → P n →L[ℝ] ℂ) (D : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (p : P n) :
    coordinateOpJet (sumFactorOp L₁ L₂) (H ∘ PU.peInv) (fromProductD1 G) (fromProductD2 D)
      (PU.pe n p) =
      factorJet L₁ Prod.fst axisLeft H G D p + factorJet L₂ Prod.snd axisRight H G D p := by
  let x := PU.pe n p
  have he : PU.peInv x = p := (PU.pe n).symm_apply_apply _
  unfold coordinateOpJet factorJet
  rw [← finSumFinEquiv.sum_comp (fun i => ∑ j, (sumFactorOp L₁ L₂).a x i j *
    fromProductD2 D x (axis i) (axis j)),
    ← finSumFinEquiv.sum_comp (fun i => (sumFactorOp L₁ L₂).b x i * fromProductD1 G x (axis i))]
  simp_rw [← finSumFinEquiv.sum_comp (fun j => (sumFactorOp L₁ L₂).a x
    (finSumFinEquiv _) j * fromProductD2 D x (axis (finSumFinEquiv _)) (axis j))]
  simp only [sumFactorOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    he, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, Sum.elim_inl, Sum.elim_inr,
    fromProductD1, fromProductD2, fromProductCLM, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, PU.pe_symm_axis, Function.comp_apply]
  simp only [PU.dirv, axisLeft, axisRight, show PU.peInv (PU.pe n p) = p from he]
  ring


/-- Algebraic conversion of a density-weighted weak jet to divergence
coordinates, with the density derivative visible in the drift. -/
theorem weak_normalized_divergence {N : ℕ} (A : E N → Matrix (Fin N) (Fin N) ℝ)
    (L : Op N) (U : E N → ℂ) (G : E N → E N →L[ℝ] ℂ)
    (D : E N → E N →L[ℝ] E N →L[ℝ] ℂ) (x : E N) (ρ : ℝ)
    (hprincipal : ∀ i j, (A x i j : ℂ) = (ρ : ℂ) * L.a x i j) :
    -(∑ i, jetFluxDeriv A G D i i x) =
      (ρ : ℂ) * coordinateOpJet L U G D x -
        ∑ j, ((ρ : ℂ) * L.b x j + ∑ i, ((d1 (fun y => A y i j) i x : ℝ) : ℂ)) * G x (axis j) -
        (ρ : ℂ) * L.c x * U x := by
  simp only [jetFluxDeriv, coordinateOpJet, Complex.real_smul, hprincipal,
    Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, mul_neg, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]
  have he :
      (∑ i, ∑ j, ((d1 (fun y => A y i j) i x : ℝ) : ℂ) * G x (axis j)) =
        ∑ j, ∑ i, ((d1 (fun y => A y i j) i x : ℝ) : ℂ) * G x (axis j) :=
    Finset.sum_comm
  simp only [← Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm] at he
  rw [he]
  ring

theorem jetGradientNorm_ge {N : ℕ} (G : E N → E N →L[ℝ] ℂ) (x : E N) (i : Fin N) :
    ‖G x (axis i)‖ ≤ jetGradientNorm G x := by
  apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).2
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖G x (axis j)‖) (Finset.mem_univ _)

theorem normalized_jet_divergence_bound (K : ℕ → ℝ) (Kc : ℝ) (hKc : 0 ≤ Kc) :
    ∃ B ≥ 0, ∀ C : Collar n, C.Bounded K → ∀ L₁ L₂ : Op n,
      C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ p : P n, p.1 ∈ C.Ω → p.2 ∈ C.Ω →
      ∀ (Φ : P n → ℂ) (G : P n → P n →L[ℝ] ℂ)
        (D2 : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (F₀ : ℂ),
      factorJet L₁ Prod.fst axisLeft Φ G D2 p = 0 →
      factorJet L₂ Prod.snd axisRight Φ G D2 p = F₀ →
      ∀ (A : E (n + n) → Matrix (Fin (n + n)) (Fin (n + n)) ℝ),
        (∀ i j, DifferentiableAt ℝ (fun y => A y i j) (PU.pe n p)) →
        A =ᶠ[𝓝 (PU.pe n p)] (fun x => normalizedProductMatrix C (PU.peInv x)) →
        let x := PU.pe n p
        let U := Φ ∘ PU.peInv
        let up := (1 + (n : ℝ) ^ 2 * K 0) ^ n
        ‖-(∑ i, jetFluxDeriv A (fromProductD1 G) (fromProductD2 D2) i i x)‖ ≤
          up * ‖F₀‖ + B * jetGradientNorm (fromProductD1 G) x + (2 * up * Kc) * ‖U x‖ := by
  obtain ⟨D, hD, hDb⟩ := normalizedProductMatrix_fderiv_bound (n := n) K
  by_cases hK : 0 < K 0
  · let up : ℝ := (1 + (n : ℝ) ^ 2 * K 0) ^ n
    let B : ℝ := ((n + n : ℕ) : ℝ) * (up * Kc + ((n + n : ℕ) : ℝ) * D)
    refine ⟨B, by dsimp [B, up]; positivity,
      fun C hC L₁ L₂ hL₁ hL₂ p hx hy Φ G D2 F₀ hX hY A hA hAeq => ?_⟩
    let x := PU.pe n p
    let U := Φ ∘ PU.peInv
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
        ‖∑ j, ((ρ : ℂ) * L.b x j + ∑ i, ((d1 (fun y => A y i j) i x : ℝ) : ℂ)) * fromProductD1 G x (axis j)‖ ≤
          B * jetGradientNorm (fromProductD1 G) x := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (up * Kc + ((n + n : ℕ) : ℝ) * D) * jetGradientNorm (fromProductD1 G) x) fun j _ => ?_).trans_eq ?_)
      · rw [norm_mul]
        exact mul_le_mul (hdrift j) (jetGradientNorm_ge (fromProductD1 G) x j) (norm_nonneg _)
          (by dsimp [up]; positivity)
      · simp [B, mul_assoc]
    have hpot : ‖(ρ : ℂ) * L.c x * U x‖ ≤ (2 * up * Kc) * ‖U x‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ, mul_comm (2 * up) Kc,
        show Kc * (2 * up) = up * (2 * Kc) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hρup hc (norm_nonneg _) (by dsimp [up]; positivity))
        (norm_nonneg _)
    dsimp only
    have hlead (i j : Fin (n + n)) : (A x i j : ℂ) = (ρ : ℂ) * L.a x i j := by
      rw [hAt]
      exact sumFactorOp_density C hL₁ hL₂ hx hy i j
    rw [weak_normalized_divergence A L U (fromProductD1 G) (fromProductD2 D2) x ρ hlead]
    have hjet : coordinateOpJet L U (fromProductD1 G) (fromProductD2 D2) x = F₀ := by
      rw [sumFactorOp_jet L₁ L₂ Φ G D2 p, hX, hY, zero_add]
    rw [hjet]
    change ‖(ρ : ℂ) * F₀ -
        (∑ j, ((ρ : ℂ) * L.b x j + ∑ i, ((d1 (fun y => A y i j) i x : ℝ) : ℂ)) * fromProductD1 G x (axis j)) -
        (ρ : ℂ) * L.c x * U x‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ hsum)) hpot)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_right hρup (norm_nonneg _)
  · exact ⟨0, le_rfl, fun C hC => (hK (D4Local.K0_pos C hC)).elim⟩

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.weak_jets_to_euclidean
#print axioms LocalCalderon.Thm21.Geom.Trace.sumFactorOp_jet
#print axioms LocalCalderon.Thm21.Geom.Trace.normalized_jet_divergence_bound
