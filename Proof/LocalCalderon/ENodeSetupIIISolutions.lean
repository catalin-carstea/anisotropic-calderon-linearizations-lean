module

public import Proof.LocalCalderon.ENodeSetupIIISetting
import Proof.LocalCalderon.GlobalPatchBasic
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open C8

variable {n : ℕ}

private theorem solution_atScale_aux {U V : Opens (E n)} {r : ℝ} (hr : 0 < r)
    (hmap : MapsTo (GB.affine 0 r) (V : Set (E n)) (U : Set (E n)))
    {T T' : (E n → ℂ) → E n → ℂ}
    (hs : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∀ x ∈ V, T' (φ ∘ GB.affine 0 r) x = (r : ℂ)^2 * T φ (GB.affine 0 r x))
    (hT0 : ∀ φ x, x ∉ tsupport φ → T φ x = 0)
    (hT'0 : ∀ φ x, x ∉ tsupport φ → T' φ x = 0)
    {u : E n → ℂ}
    (hu : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * T φ x = 0) :
    ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ x, u (GB.affine 0 r x) * T' φ x = 0 := by
  intro φ hφ hφc hφs
  let A := GB.affine (0 : E n) r
  let e : E n ≃ₜ E n := Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit
  have he : ∀ x, e x = A x := by intro x; simp [e, A, GB.affine]
  let B := fun x : E n => r⁻¹ • x
  have hBA : ∀ x, B (A x) = x := by intro x; simp [A, B, GB.affine, smul_smul, hr.ne']
  have hAB : ∀ x, A (B x) = x := by intro x; simp [A, B, GB.affine, smul_smul, hr.ne']
  have heB : ∀ x, e.symm x = B x := by
    intro x
    apply e.injective
    rw [e.apply_symm_apply, he, hAB]
  let ψ := φ ∘ B
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (by fun_prop : ContDiff ℝ ∞ fun x : E n => r⁻¹ • x)
  have hψc : HasCompactSupport ψ := by
    change HasCompactSupport (φ ∘ B)
    rw [← funext heB]
    exact hφc.comp_homeomorph e.symm
  have hsupport : tsupport ψ = B ⁻¹' tsupport φ := by
    change tsupport (φ ∘ B) = B ⁻¹' tsupport φ
    rw [show B = e.symm from (funext heB).symm]
    exact (e.symm.preimage_closure (Function.support φ)).symm
  have hψAV : tsupport ψ ⊆ A '' (V : Set (E n)) := by
    intro x hx
    rw [hsupport] at hx
    exact ⟨B x, hφs hx, hAB x⟩
  have hψU := hψAV.trans hmap.image_subset
  have hcomp : ψ ∘ A = φ := funext fun x => congrArg φ (hBA x)
  have hl : (∫ x in (V : Set (E n)), u (A x) * T' φ x) =
      ∫ x, u (A x) * T' φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      mul_eq_zero_of_right _ (hT'0 φ x (fun h => hx (hφs h)))
  rw [← hl]
  have hmap' : Measure.map A (volume.restrict V) =
      ENNReal.ofReal ((r ^ n)⁻¹) • volume.restrict (A '' (V : Set (E n))) := by
    have hinj : Function.Injective A := (GB.affine_measurableEmbedding _ hr.ne').injective
    have h := GB.map_restrict_affine (0 : E n) hr (A '' (V : Set (E n)))
    change Measure.map A (volume.restrict (A ⁻¹' (A '' (V : Set (E n))))) = _ at h
    rwa [hinj.preimage_image] at h
  calc
    _ = ∫ x in (V : Set (E n)), (r : ℂ)^2 * (u (A x) * T ψ (A x)) := by
      apply setIntegral_congr_fun V.isOpen.measurableSet
      intro x hx
      have h := hs ψ hψ hψc hψU x hx
      rw [show ψ ∘ GB.affine 0 r = φ from hcomp] at h
      dsimp only
      rw [h]
      ring
    _ = (r : ℂ)^2 * (((r ^ n)⁻¹ : ℝ) • ∫ x in A '' (V : Set (E n)), u x * T ψ x) := by
      rw [integral_const_mul]
      have hi := (GB.affine_measurableEmbedding (0 : E n) hr.ne').integral_map
        (μ := volume.restrict (V : Set (E n))) (fun x => u x * T ψ x)
      change (∫ x, u x * T ψ x ∂Measure.map A (volume.restrict V)) =
        ∫ x in (V : Set (E n)), u (A x) * T ψ (A x) at hi
      rw [← hi, hmap', integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    _ = 0 := by
      have hd : (∫ x in A '' (V : Set (E n)), u x * T ψ x) = ∫ x, u x * T ψ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => mul_eq_zero_of_right _ (hT0 ψ x (fun h => hx (hψAV h))))
      rw [hd, hu ψ hψ hψc hψU, smul_zero, mul_zero]

/-- Rescale the actual forward and transpose solutions for the magnetic factors. -/
theorem caseIII_solutions_atScale {U V : Opens (E n)} {r : ℝ} (hr : 0 < r)
    (hmap : MapsTo (GB.affine 0 r) (V : Set (E n)) (U : Set (E n)))
    {g : MetricField n} (hg : SmoothElliptic U g)
    {A : Fin 2 → E n → Fin n → ℂ} (hA : ∀ j i, ContDiffOn ℝ ∞ (fun x => A j x i) U)
    {q : Fin 2 → E n → ℂ} (hq : ∀ j, LInfLoc (U : Set (E n)) (q j))
    {u v : E n → ℂ}
    (hu : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * (magOp g (A 1) (q 1)).appT φ x = 0)
    (hv : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, v x * (magOp g (A 0) (q 0)).app φ x = 0) :
    let gd := metricAtScale g (0,r)
    let Ad := fun j x i => (r : ℂ) * A j (GB.affine 0 r x) i
    let qd := fun j x => (r : ℂ)^2 * q j (GB.affine 0 r x)
    (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ x, u (GB.affine 0 r x) * (magOp gd (Ad 1) (qd 1)).appT φ x = 0) ∧
    (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ x, v (GB.affine 0 r x) * (magOp gd (Ad 0) (qd 0)).app φ x = 0) := by
  let L := fun j => magOp g (A j) (q j)
  let gd := metricAtScale g (0,r)
  let Ad := fun j x i => (r : ℂ) * A j (GB.affine 0 r x) i
  let qd := fun j x => (r : ℂ)^2 * q j (GB.affine 0 r x)
  let M := fun j => magOp gd (Ad j) (qd j)
  let N := fun j => opAtScale (L j) 0 r
  have heq (j x) (hx : x ∈ V) :
      (M j).a x = (N j).a x ∧ (M j).b x = (N j).b x ∧ (M j).c x = (N j).c x :=
    magOp_atScale hg (hA j) (q j) 0 r (hmap hx)
  constructor
  · apply solution_atScale_aux hr hmap _ (fun φ x h => Cross.appT_local _ (notMem_tsupport_iff_eventuallyEq.mp h))
      (fun φ x h => Cross.appT_local _ (notMem_tsupport_iff_eventuallyEq.mp h)) hu
    intro φ hφ _ _ x hx
    have hM_eq : (M 1).appT (φ ∘ GB.affine 0 r) x = (N 1).appT (φ ∘ GB.affine 0 r) x := by
      have hnear : ∀ᶠ z in 𝓝 x, z ∈ V := V.isOpen.mem_nhds hx
      refine Global.Thm21.appT_congr_eventually ?_ ?_ (heq 1 x hx).2.2
      · intro i k
        exact hnear.mono fun z hz =>
          congrArg (fun D : Matrix (Fin n) (Fin n) ℂ => D i k) (heq 1 z hz).1
      · intro i
        exact hnear.mono fun z hz => congrFun (heq 1 z hz).2.1 i
    rw [hM_eq]
    have hL : (L 1).Admissible U := Global.GP.magOp_admissible U.isOpen hg (hA 1)
      (hq 1)
    exact opAtScale_appT
      (fun i k => ((hL.1 i k).contDiffAt (U.isOpen.mem_nhds (hmap hx))).of_le (by simp))
      (fun i => ((hL.2.1 i).contDiffAt (U.isOpen.mem_nhds (hmap hx))).differentiableAt (by simp))
      (hφ.contDiffAt.of_le (by simp))
  · apply solution_atScale_aux hr hmap _ (fun φ x h => Cross.app_local _ (notMem_tsupport_iff_eventuallyEq.mp h))
      (fun φ x h => Cross.app_local _ (notMem_tsupport_iff_eventuallyEq.mp h)) hv
    intro φ hφ _ _ x hx
    obtain ⟨ha, hb, hc⟩ := heq 0 x hx
    have hM_eq : (M 0).app (φ ∘ GB.affine 0 r) x = (N 0).app (φ ∘ GB.affine 0 r) x := by
      simp only [Op.app, Op.jet, ha, hb, hc]
    rw [hM_eq]
    exact opAtScale_app (hφ.contDiffAt.of_le (by simp))

/-- A fixed compact neighborhood of nonvanishing controls the value,
reciprocal and first derivative uniformly in the positive dilation. -/
theorem Collar.vBd_atScale_uniform {U : Opens (E n)} {Q : Set (E n)}
    (hQ : IsCompact Q) (hQU : Q ⊆ U) {v : E n → ℂ}
    (hv : ContDiffOn ℝ 1 v U) (hv0 : ∀ x ∈ Q, v x ≠ 0) :
    ∃ Cv ≥ (1 : ℝ), ∀ (C : Collar n) {r : ℝ}, 0 < r → r ≤ 1 →
      (∀ x ∈ C.Ω, r • x ∈ Q) →
      C.VBd Cv (fun x => v (GB.affine 0 r x)) := by
  have hval := hv.continuousOn.mono hQU
  have hder : ContinuousOn (fderiv ℝ v) Q := by
    intro x hx
    exact ((hv.contDiffAt (U.isOpen.mem_nhds (hQU hx))).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  obtain ⟨Cv₀, hCv₀⟩ := hQ.exists_bound_of_continuousOn hval
  obtain ⟨Cv₁, hCv₁⟩ := hQ.exists_bound_of_continuousOn hder
  obtain ⟨Ci, hCi⟩ := hQ.exists_bound_of_continuousOn (hval.inv₀ hv0)
  let Cv := max 1 (max Cv₀ (max Cv₁ Ci))
  have hCv : 1 ≤ Cv := le_max_left _ _
  have hCv0 : 0 < Cv := zero_lt_one.trans_le hCv
  refine ⟨Cv, hCv, fun C r hr hr1 hmap => ?_⟩
  have hmap' : MapsTo (GB.affine 0 r) (C.Ω : Set (E n)) Q := fun x hx => by
    simpa [GB.affine] using hmap x hx
  refine ⟨hv.comp ((GB.affine_contDiff 0 r).of_le (by simp)).contDiffOn (hmap'.mono_right hQU), ?_⟩
  intro x hx
  have hx' := hmap' hx
  let y := GB.affine 0 r x
  have hmin := (hCi y hx').trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) : Ci ≤ Cv)
  change ‖(v y)⁻¹‖ ≤ Cv at hmin
  rw [norm_inv] at hmin
  have hpos := norm_pos_iff.mpr (hv0 y hx')
  have hinv : Cv⁻¹ ≤ ‖v y‖ := (inv_le_comm₀ hCv0 hpos).mpr hmin
  refine ⟨hinv, (hCv₀ y hx').trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  have hcon := D4Local.norm_iteratedFDeriv_affine_le U.isOpen 1
    (hv.of_le (by simp)) (0 : E n) hr.le (ξ := x) (by simpa [GB.affine, add_comm] using hQU hx')
  rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, pow_one] at hcon
  have hcon' : ‖fderiv ℝ (fun x => v (GB.affine 0 r x)) x‖ ≤ r * ‖fderiv ℝ v y‖ := by
    simpa [GB.affine, y] using hcon
  exact hcon'.trans ((mul_le_of_le_one_left (norm_nonneg _) hr1).trans
    ((hCv₁ y hx').trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))))

end LocalCalderon.Thm21.Geom
