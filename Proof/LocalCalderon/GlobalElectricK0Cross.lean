module

public import Proof.LocalCalderon.GlobalElectricK0Seed
import Proof.LocalCalderon.ENodeE2CodexGerms
import Proof.LocalCalderon.GlobalPatchVolume
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.ElectricK0

open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.E2Codex
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]

/-- The exterior branch of the cross carries the mixed equation, while the branch
over the exterior in the second variable is zero. -/
theorem thm21III_cross : thm21III_crossStmt n M := by
  intro _ _ _ _ _ _ g μ hμ A₁ A₂ q₁ q₂ f O hfO G₁ K₀ c I hIU hW hK0 hmix
  let U := (I.U : Set (E n))
  let A := (I.W ×ˢ U) ∩ (offDiag : Set (P n))
  let B := (U ×ˢ I.W) ∩ (offDiag : Set (P n))
  let L₁ := patchOp c g A₁ q₁
  let L₂ := patchOp c g A₂ q₂
  let Jf := fun y => (Jg (pullMetric g c.φ) y : ℂ) * f (c.φ y)
  let T := fun (φ : E n → ℂ) y => Jf y * φ y
  let G := patchKernel c G₁
  let K := patchKernel c K₀
  let H : P n → ℂ := Bᶜ.indicator K
  have hWo : IsOpen I.W := I.U.isOpen.inter (isOpen_lt I.smooth.continuous continuous_const)
  have hWU : I.W ⊆ U := fun _ h => h.1
  have hU : U = (c.U : Set (E n)) := congrArg (fun V : Opens (E n) => (V : Set (E n))) hIU
  have hAo : IsOpen A := (hWo.prod I.U.isOpen).inter isClosed_diagonal.isOpen_compl
  have hBo : IsOpen B := (I.U.isOpen.prod hWo).inter isClosed_diagonal.isOpen_compl
  have hX : I.X = A ∪ B := union_inter_distrib_right _ _ _
  have hA0 : A ⊆ ((((c.U : Set (E n)) ∩ c.φ ⁻¹' O) ×ˢ (c.U : Set (E n))) ∩ offDiag) := by
    rw [← hU]
    exact fun _ hp => ⟨⟨⟨hWU hp.1.1, hW hp.1.1⟩, hp.1.2⟩, hp.2⟩
  have hA : WeakMixed L₁ L₂ T A G K :=
    ⟨fun C hC hc => hmix.1 C (hC.trans hA0) hc, fun ψ hψ => hmix.2 ψ ⟨hψ.1, hψ.2.1, hψ.2.2.trans hA0⟩⟩
  have hfpre := (ae_patch n M hμ c fun y => y ∈ O → f y = 0).1
    (ae_restrict_of_ae (ae_imp_of_ae_restrict hfO))
  have hfW : (f ∘ c.φ) =ᵐ[volume.restrict I.W] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hU ▸ hWU) hfpre,
      ae_restrict_mem hWo.measurableSet] with y hy hyW
    exact hy (hW hyW)
  have hJs : ∀ᵐ p ∂volume.restrict B, Jf p.2 = 0 := by
    have hs : ∀ᵐ p ∂((volume.restrict U).prod (volume.restrict I.W)), f (c.φ p.2) = 0 :=
      Measure.quasiMeasurePreserving_snd.ae hfW
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hs
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hs] with p hp
    simp [Jf, hp]
  have hkpre := (ae_patch_prod hμ c c fun z => z ∈ O ×ˢ O → K₀ z = 0).1
    (ae_restrict_of_ae (ae_imp_of_ae_restrict hK0))
  have hABzero : K =ᵐ[volume.restrict (A ∩ B)] 0 := by
    have hs : A ∩ B ⊆ (c.U : Set (E n)) ×ˢ (c.U : Set (E n)) := by
      rw [← hU]
      exact fun _ hp => ⟨hWU hp.1.1.1, hp.1.1.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hkpre,
      ae_restrict_mem (hAo.measurableSet.inter hBo.measurableSet)] with p hp hpAB
    exact hp ⟨hW hpAB.1.1.1, hW hpAB.2.1.2⟩
  have hHA : H =ᵐ[volume.restrict A] K := by
    filter_upwards [ae_restrict_of_ae (ae_imp_of_ae_restrict hABzero),
      ae_restrict_mem hAo.measurableSet] with p hp hpA
    by_cases hpB : p ∈ B
    · simp [H, hpB, hp ⟨hpA, hpB⟩]
    · simp [H, hpB]
  have hHB : EqOn H 0 B := fun p hp => by simp [H, hp]
  refine ⟨H, ⟨?_, ?_⟩, ae_restrict_mem hBo.measurableSet |>.mono hHB, hfW⟩
  · intro C hC hc
    let D := C \ B
    have hD : IsCompact D := hc.diff hBo
    have hDA : D ⊆ A := fun p hp => ((hX ▸ hC hp.1).resolve_right hp.2)
    have hL := (memLp_indicator_iff_restrict hD.isClosed.measurableSet.nullMeasurableSet).2 (hA.1 D hDA hD)
    apply (hL.restrict C).ae_eq
    filter_upwards [ae_restrict_mem hc.isClosed.measurableSet] with p hp
    by_cases hpB : p ∈ B <;> simp [D, H, hp, hpB]
  · intro φ hφ
    let D := tsupport φ \ B
    have hD : IsCompact D := hφ.2.1.isCompact.diff hBo
    have hDA : D ⊆ A := fun p hp => ((hX ▸ hφ.2.2 hp.1).resolve_right hp.2)
    obtain ⟨χ, hχ, -, hχone, -, hχA⟩ := hD.exists_contDiff_cutoff_eventuallyEq_one hAo hDA
    let ψ : P n → ℂ := fun p => (χ p : ℂ) * φ p
    have hψs : tsupport ψ ⊆ tsupport φ := by
      refine closure_minimal (fun p hp => subset_tsupport φ (right_ne_zero_of_mul hp)) (isClosed_tsupport φ)
    have hψA : tsupport ψ ⊆ A :=
      (closure_minimal (fun p hp => subset_tsupport χ
        (fun he => (show ψ p ≠ 0 from hp) (by simp [ψ, he]))) (isClosed_tsupport χ)).trans hχA
    have hψ : TestOn A ψ :=
      ⟨(Complex.ofRealCLM.contDiff.comp hχ).mul hφ.1,
        hφ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport ψ) hψs, hψA⟩
    have hgerm : ∀ p ∉ B, ψ =ᶠ[𝓝 p] φ := by
      intro p hpB
      by_cases hp : p ∈ tsupport φ
      · have hχp := hχone p (show p ∈ D from ⟨hp, hpB⟩)
        filter_upwards [hχp] with q hq
        simp [ψ, hq]
      · have hφ0 := notMem_tsupport_iff_eventuallyEq.mp hp
        filter_upwards [hφ0] with q hq
        simp [ψ, hq]
    have hx_germ : ∀ p ∉ B, inX L₁.appT ψ p = inX L₁.appT φ p :=
      fun p hp => (inX_germ (appT_germ L₁) (hgerm p hp)).self_of_nhds
    have hy_germ : ∀ p ∉ B, inY L₂.app ψ p = inY L₂.app φ p :=
      fun p hp => (inY_germ (app_germ L₂) (hgerm p hp)).self_of_nhds
    have hzero : ∀ p ∉ tsupport ψ, inX L₁.appT ψ p = 0 ∧ inY L₂.app ψ p = 0 := by
      intro p hp
      have hz := notMem_tsupport_iff_eventuallyEq.mp hp
      exact ⟨(inX_germ (appT_germ L₁) hz).self_of_nhds.trans (by simp [inX, Op.appT, d1, d2]),
        (inY_germ (app_germ L₂) hz).self_of_nhds.trans (by simp [inY, Op.app, Op.jet])⟩
    have hIntX : (fun p => H p * inX L₁.appT φ p) =ᵐ[volume]
        (fun p => K p * inX L₁.appT ψ p) := by
      filter_upwards [ae_imp_of_ae_restrict hHA] with p h
      by_cases hpB : p ∈ B
      · rw [show H p = 0 from hHB hpB]; simp only [zero_mul]
        by_cases hpA : p ∈ A
        · have hk : K p = 0 := (h hpA).symm.trans (hHB hpB)
          simp [hk]
        · rw [(hzero p (fun hs => hpA (hψA hs))).1, mul_zero]
      · simp [H, hpB, hx_germ p hpB]
    have hIntY : (fun p => H p * inY L₂.app φ p) =ᵐ[volume]
        (fun p => K p * inY L₂.app ψ p) := by
      filter_upwards [ae_imp_of_ae_restrict hHA] with p h
      by_cases hpB : p ∈ B
      · rw [show H p = 0 from hHB hpB]; simp only [zero_mul]
        by_cases hpA : p ∈ A
        · have hk : K p = 0 := (h hpA).symm.trans (hHB hpB)
          simp [hk]
        · rw [(hzero p (fun hs => hpA (hψA hs))).2, mul_zero]
      · simp [H, hpB, hy_germ p hpB]
    have hIntG : (fun p => G p * inY T φ p) =ᵐ[volume]
        (fun p => G p * inY T ψ p) := by
      filter_upwards [ae_imp_of_ae_restrict hJs] with p hp
      by_cases hpB : p ∈ B
      · simp [inY, T, hp hpB]
      · simp only [inY, T, (hgerm p hpB).self_of_nhds]
    exact ⟨(integral_congr_ae hIntX).trans (hA.2 ψ hψ).1,
      (integral_congr_ae hIntY).trans ((hA.2 ψ hψ).2.trans (integral_congr_ae hIntG).symm)⟩

#print axioms thm21III_cross

end LocalCalderon.Global.ElectricK0
