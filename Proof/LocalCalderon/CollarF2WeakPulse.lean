module
public import Proof.LocalCalderon.CollarF2PulseNorms
import Proof.LocalCalderon.CollarF2TransitionSource
import Proof.LocalCalderon.CollarF2Omega
import Proof.LocalCalderon.CollarF2Domains
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.ENodeGlueDistance
import Proof.LocalCalderon.CollarD4Comp
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory TauCeti TopologicalSpace LocalCalderon.Thm21
open scoped Topology ContDiff ENNReal BigOperators
set_option maxSynthPendingDepth 4
variable {n : ℕ}

private theorem compact_weight_square {X F : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup F]
    {K : Set X} (hK : IsCompact K) {μ : Measure X} {u : X → F}
    (hu : MemLp u 2 (μ.restrict K)) {w : X → ℝ} (hw : ContinuousOn w K) :
    Integrable (K.indicator (fun q => (w q * ‖u q‖) ^ 2)) μ := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image hw.norm
  have hwm : MemLp w ⊤ (μ.restrict K) := memLp_top_of_bound
    (hw.aestronglyMeasurable hK.measurableSet) M
    ((ae_restrict_mem hK.measurableSet).mono fun p hp => hM ⟨p, hp, rfl⟩)
  have hx : MemLp (fun q => w q * ‖u q‖) 2 (μ.restrict K) := hwm.mul (r := 2) hu.norm
  have hsq : IntegrableOn (fun q => (w q * ‖u q‖) ^ 2) K μ := hx.integrable_sq
  exact (integrable_indicator_iff hK.measurableSet).2 hsq

theorem compact_gradient_square {N : ℕ} {K : Set (E N)} {μ : Measure (E N)}
    (hK : IsCompact K) {G : E N → E N →L[ℝ] ℂ} (hG : MemLp G 2 (μ.restrict K))
    {ψ : E N → ℝ} (hψ : Continuous ψ) (hψK : tsupport ψ ⊆ K) :
    Integrable (fun x => (ψ x * jetGradientNorm G x) ^ 2) μ := by
  have hGm : AEStronglyMeasurable (jetGradientNorm G) (μ.restrict K) := by
    unfold jetGradientNorm
    apply Real.continuous_sqrt.comp_aestronglyMeasurable
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      ((ContinuousLinearMap.apply ℝ ℂ (axis i)).continuous.comp_aestronglyMeasurable
        hG.aestronglyMeasurable).norm.pow 2
  have hLp : MemLp (jetGradientNorm G) 2 (μ.restrict K) := by
    refine (hG.norm.const_mul (Real.sqrt N)).mono hGm (ae_of_all _ fun x => ?_)
    have hnon : 0 ≤ jetGradientNorm G x := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg hnon, Real.norm_of_nonneg (by positivity)]
    exact coordinate_le_norm_firstJet G x
  have hi := compact_weight_square hK hLp hψ.continuousOn
  convert hi using 1
  funext x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, Real.norm_of_nonneg (show 0 ≤ jetGradientNorm G x from Real.sqrt_nonneg _)]
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hψK h))]
    norm_num

/-- Applying weak Caccioppoli to the exact manuscript pulse, with the data
integrals explicitly expressed on its compact support. -/
theorem weak_pulse_exact (K : ℕ → ℝ) (Kc : ℝ) (hKc : 0 ≤ Kc) (hn : 2 ≤ n)
    {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hξr : ∀ t, ξ t ∈ Icc 0 1)
    (hξs : tsupport ξ ⊆ Ioo (3 / 4 : ℝ) (5 / 2))
    {M : ℝ} (hM : ∀ j ≤ 1, ∀ t, ‖iteratedFDeriv ℝ j ξ t‖ ≤ M) (q : ℝ) :
    ∃ m₀ : ℕ, ∃ L B : ℝ, 0 ≤ L ∧ 0 ≤ B ∧ ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ (C : Collar n), C.Bounded K → ∀ L₁ L₂ : Op n,
        C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (σ CF CH Cprep : ℝ) (Φ F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
        (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (J a : E n → ℂ),
        C.TraceHyp m s σ CF CH Cprep L₁ L₂ Φ F₀ DH D2H J a →
        (∀ Q ⊆ C.Tube m s, IsCompact Q → MemLp F₀ 2 (volume.restrict Q)) →
        (∀ᵐ p ∂(volume.restrict (C.Ωs m s)),
          factorJet L₁ Prod.fst axisLeft Φ DH D2H p = 0 ∧
          factorJet L₂ Prod.snd axisRight Φ DH D2H p = F₀ p) →
        let ψ₀ := transitionPulse C m s ξ q
        let S := tsupport ψ₀
        let ψ := ψ₀ ∘ PU.peInv
        let up := (1 + (n : ℝ) ^ 2 * K 0) ^ n
        let V := ‖(PU.pe n).symm.toContinuousLinearMap‖
        let lo := (K 0)⁻¹ ^ n / (1 + (n : ℝ) ^ 2 * K 0)
        let b := ((n + n : ℕ) : ℝ) ^ 2 * (up * K 0)
        (∫ x, (ψ x * jetGradientNorm (fromProductD1 DH) x) ^ 2) ≤
          (2 / lo) * (
            (8 * b ^ 2 * (L * V) ^ 2 / lo + 2 * B ^ 2 / lo + 2 * up * Kc + 1 / 2) *
              (∫ p in S, (C.χ p.2 * C.r m s p.2 ^ q / C.z m s p.2 * ‖Φ p‖) ^ 2) +
            (8 * b ^ 2 / lo) *
              (∫ p in S, (V * (C.r m s p.2 ^ q *
                ‖fderiv ℝ (fun q : P n => C.χ q.2) p‖) * ‖Φ p‖) ^ 2) +
            (1 / 2 : ℝ) *
              ∫ p in S, (C.χ p.2 * C.r m s p.2 ^ q * C.z m s p.2 * (up * ‖F₀ p‖)) ^ 2) := by
  classical
  obtain ⟨m₁, L, hL, hpulse⟩ := transitionPulse_regular (n := n) K hξ hξr hξs hM q
  obtain ⟨B, hB, hann⟩ := weak_annulus_of_factor_jet_equations (n := n) K Kc hKc
  obtain ⟨m₂, hmidΩ⟩ := transition_source_domain hn K
  obtain ⟨m₃, hdom⟩ := cutoff_domains (n := n) K
  obtain ⟨m₄, hopen⟩ := energy_domain_isOpen (n := n) K
  refine ⟨max m₁ (max m₂ (max m₃ m₄)), L, B, hL, hB,
    fun m hm s hs C hC L₁ L₂ hL₁ hL₂ σ CF CH Cprep Φ F₀ DH D2H J a hT hF₀ hPDE => ?_⟩
  have hm' := (le_max_right m₁ _).trans hm
  have hm'' := (le_max_right m₂ _).trans hm'
  let e := (PU.pe n).symm
  let ψ₀ := transitionPulse C m s ξ q
  let ψ := ψ₀ ∘ PU.peInv
  let S := tsupport ψ₀
  let S' := tsupport ψ
  let up := (1 + (n : ℝ) ^ 2 * K 0) ^ n
  let V := ‖e.toContinuousLinearMap‖
  let H := Φ ∘ PU.peInv
  let G := jetGradientNorm (fromProductD1 DH)
  have hK := D4Local.K0_pos C hC
  have hup : 0 ≤ up := by dsimp [up]; positivity
  obtain ⟨hψ₀, hψ₀c, hmid, hDψ₀⟩ := hpulse m ((le_max_left _ _).trans hm) s hs C hC
  have hψ : ContDiff ℝ ∞ ψ := hψ₀.comp e.contDiff
  have hψc : HasCompactSupport ψ := hψ₀c.comp_homeomorph e.toHomeomorph
  have hsupp : S' = e ⁻¹' S := by
    unfold S' S ψ tsupport
    rw [Function.support_comp_eq_preimage]
    exact (e.toHomeomorph.preimage_closure (Function.support ψ₀)).symm
  have hS' (x : E (n + n)) (hx : x ∈ S') : PU.peInv x ∈ S := by rwa [hsupp] at hx
  have hSc : IsCompact S := hψ₀c.isCompact
  have hSm := hSc.measurableSet
  have hYχ : S ⊆ Prod.snd ⁻¹' tsupport C.χ := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage continuous_snd)
    intro p hp
    exact subset_tsupport _ (fun hz => hp (by simp [ψ₀, transitionPulse, hz]))
  have hSΩ : S ⊆ C.Ωs m s := fun p hp =>
    (hmidΩ m ((le_max_left _ _).trans hm') s hs C hC p (hmid hp) (C.χ_supp (hYχ hp))).1
  have hST : S ⊆ C.Tube m s := hSΩ.trans
    (hdom m ((le_max_left _ _).trans hm'') s hs C hC).2.1
  have hΩm := (hopen m ((le_max_right _ _).trans hm'') s hs C hC).measurableSet
  obtain ⟨O, hTO, hLp, hH, hDH⟩ := hT.1
  have he : MeasurePreserving e volume volume := PU.pe_symm_measurePreserving
  have hr (p : P n) : 0 < C.r m s p.2 := BG.Collar_r_pos C hs.1 p.2
  have hz (p : P n) : 0 < C.z m s p.2 := Real.rpow_pos_of_pos (hr p) _
  have hz₁ (p : P n) (hp : p ∈ S) : C.z m s p.2 ≤ 1 := by
    rw [Collar.z, BG.Collar_r_eq C hs.1]
    exact Real.rpow_le_one (pow_nonneg (RadiusAux.wS_pos s _ hs.1).le _)
      (pow_le_one₀ (RadiusAux.wS_pos s _ hs.1).le
        ((BG.wS_le_W0 hs.1 hs.2 (CutReg.t_le_of_mem_Y C (hmid hp).1)).trans BG.W0_lt_one.le))
      (by norm_num)
  let P₀ (p : P n) := S.indicator (fun q₀ => C.χ q₀.2 * C.r m s q₀.2 ^ q) p
  let j₀ (p : P n) := S.indicator (fun q₀ => V * (C.r m s q₀.2 ^ q *
     ‖fderiv ℝ (fun r : P n => C.χ r.2) q₀‖)) p
  let z₀ (p : P n) := S.piecewise (fun q₀ => C.z m s q₀.2) (fun _ => 1) p
  let F₁ (p : P n) := S.indicator (fun q₀ => up * ‖F₀ q₀‖) p
  let P' := P₀ ∘ PU.peInv
  let j' := j₀ ∘ PU.peInv
  let z' := z₀ ∘ PU.peInv
  let F' := F₁ ∘ PU.peInv
  have hweights : ∀ᵐ x, 0 ≤ ψ x ∧ ψ x ≤ P' x ∧ 0 < z' x ∧ z' x ≤ 1 ∧ 0 ≤ F' x := by
    apply ae_of_all
    intro x
    let p := PU.peInv x
    change 0 ≤ ψ₀ p ∧ ψ₀ p ≤ P₀ p ∧ 0 < z₀ p ∧ z₀ p ≤ 1 ∧ 0 ≤ F₁ p
    by_cases hp : p ∈ S
    · dsimp only [P₀, z₀, F₁]
      rw [indicator_of_mem hp, piecewise_eq_of_mem _ _ _ hp, indicator_of_mem hp]
      have hξp := hξr (C.d p.1 p.2 / C.z m s p.2)
      have hχp := (C.χ_range p.2).1
      have hqp : 0 ≤ C.r m s p.2 ^ q := Real.rpow_nonneg (hr p).le _
      exact ⟨mul_nonneg (mul_nonneg hχp hqp) hξp.1,
        by simpa only [ψ₀, transitionPulse, mul_one] using
          mul_le_mul_of_nonneg_left hξp.2 (mul_nonneg hχp hqp),
        hz p, hz₁ p hp, mul_nonneg hup (norm_nonneg _)⟩
    · simp [P₀, z₀, F₁, hp, image_eq_zero_of_notMem_tsupport hp]
  have hDψ : ∀ᵐ x, ‖fderiv ℝ ψ x‖ ≤ (L * V) * (P' x / z' x) + j' x := by
    apply ae_of_all
    intro x
    let p := PU.peInv x
    by_cases hp : p ∈ S
    · have hfd := (((hψ₀.differentiable (by simp)) p).hasFDerivAt.comp x e.hasFDerivAt).fderiv
      change ‖fderiv ℝ (ψ₀ ∘ e) x‖ ≤ (L * V) * (P₀ p / z₀ p) + j₀ p
      rw [hfd]
      calc
        _ ≤ ‖fderiv ℝ ψ₀ p‖ * V := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ _ * V := mul_le_mul_of_nonneg_right (hDψ₀ p) (norm_nonneg _)
        _ = _ := by
          dsimp only [P₀, z₀, j₀]
          rw [indicator_of_mem hp, piecewise_eq_of_mem _ _ _ hp, indicator_of_mem hp]
          ring
    · have hx : x ∉ tsupport ψ := fun h => hp (hS' x h)
      rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]
      change 0 ≤ (L * V) * (P₀ p / z₀ p) + j₀ p
      simp [P₀, j₀, hp]
  have hF : ∀ᵐ x, x ∈ tsupport ψ → up * ‖F₀ (PU.peInv x)‖ ≤ F' x := by
    exact ae_of_all _ fun x hx => by
      change up * ‖F₀ (PU.peInv x)‖ ≤ F₁ (PU.peInv x)
      dsimp only [F₁]
      rw [indicator_of_mem (hS' x hx)]
  have hP : ∀ᵐ x, x ∈ tsupport ψ →
      factorJet L₁ Prod.fst axisLeft Φ DH D2H (PU.peInv x) = 0 ∧
      factorJet L₂ Prod.snd axisRight Φ DH D2H (PU.peInv x) = F₀ (PU.peInv x) := by
    have h := (ae_restrict_iff' hΩm).1 hPDE
    exact (he.quasiMeasurePreserving.ae h).mono fun x hx hx' => hx (hSΩ (hS' x hx'))
  have hLpS := (hLp S (hST.trans hTO) hSc).1
  have hF₀S := hF₀ S hST hSc
  obtain ⟨-, -, hLp'⟩ := weak_jets_to_euclidean hH hDH hLp
  have hD1lp := (hLp' _ hψc.isCompact (fun x hx => hTO (hST (hS' x hx)))).2.1
  have hGi := compact_gradient_square hψc.isCompact hD1lp hψ.continuous subset_rfl
  have hrr : ContinuousOn (fun p : P n => C.r m s p.2 ^ q) S :=
    ((C.enode_r_continuousOn m s).comp continuousOn_snd (fun _ hp => (hmid hp).1)).rpow_const
      (fun p _ => Or.inl (hr p).ne')
  have hzz : ContinuousOn (fun p : P n => C.z m s p.2) S :=
    ((C.enode_r_continuousOn m s).comp continuousOn_snd (fun _ hp => (hmid hp).1)).rpow_const
      (fun p _ => Or.inl (hr p).ne')
  have hχc : Continuous (fun p : P n => C.χ p.2) := C.χ_smooth.continuous.comp continuous_snd
  have hχ' : ContDiff ℝ ∞ (fun r : P n => C.χ r.2) := C.χ_smooth.comp contDiff_snd
  have hχd := (hχ'.continuous_fderiv (by simp)).norm
  let u (p : P n) := (P₀ p / z₀ p * ‖Φ p‖) ^ 2
  let v (p : P n) := (j₀ p * ‖Φ p‖) ^ 2
  let f (p : P n) := (P₀ p * z₀ p * F₁ p) ^ 2
  have hu : u = S.indicator (fun p => (C.χ p.2 * C.r m s p.2 ^ q / C.z m s p.2 * ‖Φ p‖) ^ 2) := by
    funext p
    by_cases hp : p ∈ S <;> simp [u, P₀, z₀, hp]
  have hv : v = S.indicator (fun p => (V * (C.r m s p.2 ^ q *
      ‖fderiv ℝ (fun r : P n => C.χ r.2) p‖) * ‖Φ p‖) ^ 2) := by
    funext p
    by_cases hp : p ∈ S <;> simp [v, j₀, hp]
  have hf : f = S.indicator (fun p => (C.χ p.2 * C.r m s p.2 ^ q * C.z m s p.2 *
      (up * ‖F₀ p‖)) ^ 2) := by
    funext p
    by_cases hp : p ∈ S <;> simp [f, F₁, P₀, z₀, hp]
  have hui : Integrable u := by
    rw [hu]
    exact compact_weight_square hSc hLpS ((hχc.continuousOn.mul hrr).div hzz (fun p _ => (hz p).ne'))
  have hvi : Integrable v := by
    rw [hv]
    exact compact_weight_square hSc hLpS ((hrr.mul hχd.continuousOn).const_mul V)
  have hfi : Integrable f := by
    rw [hf]
    convert compact_weight_square hSc hF₀S
      (((hχc.continuousOn.mul hrr).mul hzz).mul continuousOn_const : ContinuousOn
        (fun p => C.χ p.2 * C.r m s p.2 ^ q * C.z m s p.2 * up) S) using 1
    funext p
    simp [mul_assoc]
  have hest := hann C hC L₁ L₂ hL₁ hL₂ m s O Φ DH D2H F₀ ψ P' j' z' F' (L * V)
    hH hDH hLp (mul_nonneg hL (norm_nonneg _)) hψ hψc
    (fun x hx => ⟨hmid (hS' x hx), hTO (hST (hS' x hx))⟩) hP hweights hDψ hF hGi
    (he.integrable_comp_of_integrable hui) (he.integrable_comp_of_integrable hvi)
    (he.integrable_comp_of_integrable hfi)
  have huI : (∫ x, (u ∘ e) x) =
      ∫ p in S, (C.χ p.2 * C.r m s p.2 ^ q / C.z m s p.2 * ‖Φ p‖) ^ 2 := by
    calc
      _ = ∫ p, u p := he.integral_comp e.toHomeomorph.measurableEmbedding u
      _ = _ := by rw [hu, integral_indicator hSm]
  have hvI : (∫ x, (v ∘ e) x) =
      ∫ p in S, (V * (C.r m s p.2 ^ q * ‖fderiv ℝ (fun r : P n => C.χ r.2) p‖) * ‖Φ p‖) ^ 2 := by
    calc
      _ = ∫ p, v p := he.integral_comp e.toHomeomorph.measurableEmbedding v
      _ = _ := by rw [hv, integral_indicator hSm]
  have hfI : (∫ x, (f ∘ e) x) =
      ∫ p in S, (C.χ p.2 * C.r m s p.2 ^ q * C.z m s p.2 * (up * ‖F₀ p‖)) ^ 2 := by
    calc
      _ = ∫ p, f p := he.integral_comp e.toHomeomorph.measurableEmbedding f
      _ = _ := by rw [hf, integral_indicator hSm]
  let lo := (K 0)⁻¹ ^ n / (1 + (n : ℝ) ^ 2 * K 0)
  let b := ((n + n : ℕ) : ℝ) ^ 2 * (up * K 0)
  change (∫ x, (ψ x * G x) ^ 2) ≤
    (2 / lo) * ((8 * b ^ 2 * (L * V) ^ 2 / lo + 2 * B ^ 2 / lo + 2 * up * Kc + 1 / 2) *
      (∫ x, (u ∘ e) x) + (8 * b ^ 2 / lo) * (∫ x, (v ∘ e) x) +
      (1 / 2 : ℝ) * (∫ x, (f ∘ e) x)) at hest
  rw [huI, hvI, hfI] at hest
  exact hest

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.weak_pulse_exact
