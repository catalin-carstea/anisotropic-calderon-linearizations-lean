module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ENodeE3Beta
import Proof.LocalCalderon.ENodeE3MassE
import Proof.LocalCalderon.ENodeGlue
import Proof.LocalCalderon.ENodeGlueMetric
import Mathlib

-- Adapted from work/Proof/LocalCalderon/ENodeE3MassE.lean (anisotropic-calderon-linearizations).

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem integrable_mom2_pair (hn : 2 ≤ n) (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) (u : E n → ℂ) (hu : ContinuousOn u S.C.Ω)
    (hbr : ContDiffOn ℝ ∞ u S.C.Ω ∨ ∃ b0 : E n → ℂ, ∀ φ y, S.B φ y = b0 y * φ y)
    (D : Set (E n)) (hDY : D ⊆ S.C.Y₀)
    (a : E n → ℂ) (ham : AEStronglyMeasurable a volume)
    (ha0 : ∀ x ∉ D, a x = 0) (ha : MemLp a 2 volume) :
    let φ := fun y => (S.C.χ y : ℂ) * u y
    let f := fun p : P n => R₂ p * (a p.1 * φ p.2)
    let g := fun p : P n => S.G p * (a p.1 * e3β S θ₀ m s φ p)
    Integrable f ∧ Integrable g ∧
      Integrable (fun x => a x * S.mom2 θ₀ m s R₂ u x) ∧
      (∫ x, a x * S.mom2 θ₀ m s R₂ u x) = (∫ p, f p) - ∫ p, g p := by
  obtain ⟨Kc, hKc, hKcΩc, hnear⟩ := S.C.near_collar
  have hKcΩ : Kc ⊆ S.C.Ω := hKcΩc.trans S.C.Ωc_sub
  have hnear' : ∀ y ∈ S.C.Y, ∀ x, S.C.ed y x < ENNReal.ofReal (2 * S.C.R) → x ∈ Kc :=
    fun y hy x hx => (hnear y hy x hx).1
  obtain ⟨hφcont, hcc, hct⟩ := e3_chiu S hu
  set φ := fun y => (S.C.χ y : ℂ) * u y with hφdef
  set T := tsupport φ
  have hTY : T ⊆ interior S.C.Y := hct.trans S.C.χ_supp
  have hTΩ : T ⊆ S.C.Ω := fun y hy => S.C.Y_sub_Ω (interior_subset (hTY hy))
  set Z := e3Z S.C m s Kc T with hZdef
  have hZc : IsCompact Z := e3_Z_compact S.C m s hKc hKcΩ hcc (hTY.trans interior_subset)
  have hZT : Z ⊆ S.C.innerTube := e3_Z_tube S.C m s hTY hsmall
  obtain ⟨Cφ, hCφ⟩ := hφcont.bounded_above_of_compact_support hcc
  -- first term
  have hint1 : Integrable (fun p : P n => R₂ p * (a p.1 * φ p.2)) :=
    e3_integrable_prod (D := Kc) hcc (W := Z) inter_subset_left (h.2.2.2.1 Z hZT hZc)
      hφcont.aestronglyMeasurable (Cg := Cφ) (ae_of_all _ hCφ)
      (fun p hR hg => by
        obtain ⟨hy, -, -, hd⟩ := h.2.1 p hR
        have hlt := e3_lt_two_R S.C m s hsmall (interior_subset hy) hd
        rw [S.C.enode_ed_symm] at hlt
        exact ⟨⟨hnear' p.2 (interior_subset hy) p.1 hlt, subset_tsupport _ hg⟩, hd⟩)
      (ha.restrict Kc)
  have hP : ∀ x, ∫ y, R₂ (x, y) * (a x * φ y) = a x * ∫ y, R₂ (x, y) * u y := fun x => by
    rw [← integral_const_mul]
    congr 1; funext y
    by_cases hx : x ∈ D
    · by_cases hR : R₂ (x, y) = 0
      · simp [hR]
      obtain ⟨hy, -, -, hd⟩ := h.2.1 (x, y) hR
      have hlt := e3_lt_two_R S.C m s hsmall (interior_subset hy) hd
      have h1 : S.C.χ y = 1 := S.C.near_one x (hDY hx) y hlt
      simp only [φ, h1]; push_cast; ring
    · simp [ha0 x hx]
  -- second term
  obtain ⟨A, hA, hGm, hbil, -, -⟩ :=
    e3_green_pack hn S.adm₁ S.green (hKc.union hcc) (union_subset hKcΩ hTΩ)
  obtain ⟨hβ0, ⟨M, hM0, hβM⟩, hβm⟩ :=
    e3_beta_chiu S hB θ₀ m s hcut hsmall hKc hKcΩ hnear' hu hbr
  set β := e3β S θ₀ m s φ
  have hβsupp : ∀ p, β p ≠ 0 → p.1 ∈ Kc ∧ p.2 ∈ T := fun p hp => by
    by_contra hc; exact hp (hβ0 p fun hz => hc ⟨hz.1.1, hz.1.2⟩)
  have hcn := e3_cn_memLp S hB hcc hTΩ
  have hGβ := e3_aesm_Gbeta S hGm hβm fun p hp =>
    ⟨hKcΩ (hβsupp p hp).1, hTΩ (hβsupp p hp).2⟩
  have hint2 : Integrable (fun p : P n => S.G p * (a p.1 * β p)) := by
    refine ⟨(ham.comp_fst.mul hGβ).congr (ae_of_all _ fun p => by
      simp only [Pi.mul_apply]; ring), ?_⟩
    have hb := e3_gt_bilin (hKc.union hcc).measurableSet hKc.measurableSet hcc.measurableSet
      subset_union_left subset_union_right hbil hcn.aestronglyMeasurable.aemeasurable
      hβsupp hβM (a := a) ham.restrict
    have hfin : A * A * (∫⁻ x in Kc, ‖a x‖ₑ ^ 2) *
        ∫⁻ y in T, ENNReal.ofReal (M * e3cn c2 c1 c0 y) ^ 2 ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA hA) ?_)
        (e3_lint_sq_real (hcn.const_mul M) fun y => mul_nonneg hM0 (e3_cn_nonneg y))
      rw [e3_lint_sq ham.restrict]
      exact ENNReal.pow_ne_top (ha.restrict Kc).eLpNorm_ne_top
    have := e3_lint_ne_top_of_sq hfin hb
    refine lt_top_iff_ne_top.2 (ne_top_of_le_ne_top this (le_of_eq ?_))
    refine lintegral_congr fun p => ?_
    rw [eNorm_mul, eNorm_mul, mul_assoc]
  have hβY : ∀ x y, y ∉ interior S.C.Y → β (x, y) = 0 := fun x y hy => by
    by_contra hb; exact hy (hTY (hβsupp _ hb).2)
  have hQ : ∀ x, ∫ y, S.G (x, y) * (a x * β (x, y)) =
      a x * ∫ y in interior S.C.Y, S.G (x, y) * β (x, y) := fun x => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hβY x y hy]),
      ← integral_const_mul]
    congr 1; funext y; ring
  have hT2 : ∫ p, S.G p * (a p.1 * β p) =
      ∫ x, a x * ∫ y in interior S.C.Y, S.G (x, y) * β (x, y) := by
    refine (integral_prod _ hint2).trans ?_
    congr 1; funext x; exact hQ x
  have hT1 : ∫ p, R₂ p * (a p.1 * φ p.2) = ∫ x, a x * ∫ y, R₂ (x, y) * u y := by
    refine (integral_prod _ hint1).trans ?_
    congr 1; funext x; exact hP x
  have hi1 : Integrable fun x => a x * ∫ y, R₂ (x, y) * u y :=
    hint1.integral_prod_left.congr (ae_of_all _ fun x => hP x)
  have hi2 : Integrable fun x => a x * ∫ y in interior S.C.Y, S.G (x, y) * β (x, y) :=
    hint2.integral_prod_left.congr (ae_of_all _ fun x => hQ x)
  have heq (x : E n) : a x * S.mom2 θ₀ m s R₂ u x =
      a x * (∫ y, R₂ (x, y) * u y) - a x * ∫ y in interior S.C.Y, S.G (x, y) * β (x, y) := by
    rw [e3_mom2_eq]
    ring
  have hi : Integrable (fun x => a x * S.mom2 θ₀ m s R₂ u x) :=
    (hi1.sub hi2).congr (ae_of_all _ fun x => (heq x).symm)
  refine ⟨hint1, hint2, hi, ?_⟩
  change (∫ x, a x * S.mom2 θ₀ m s R₂ u x) =
    (∫ p, R₂ p * (a p.1 * φ p.2)) - ∫ p, S.G p * (a p.1 * β p)
  simp_rw [heq]
  rw [integral_sub hi1 hi2, hT1, hT2]

end LocalCalderon.Thm21.Geom.E5
