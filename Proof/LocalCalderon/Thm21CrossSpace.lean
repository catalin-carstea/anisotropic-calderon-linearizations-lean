module

public import Proof.LocalCalderon.Thm21CrossFibre
public import Proof.LocalCalderon.Thm21CrossHilbert
import Mathlib

/-! The regularized minimization of `crossExtension` (TeX 2489–2508) on a product `A × B`:
over the closed subspace of `L²(A × B)` of solutions of the `x`-equation, minimize
`‖w - F‖²_{S₁×B} + ε²‖w‖²_{A×B}`.  We record the minimizer's Euler–Lagrange equation and
the comparisons with `w = 0` and with a solution `w₀` of the `x`-equation. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Cross
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate InnerProductSpace

variable {n : ℕ}

/-- The `x`-equation on `A × B`, tested on the restricted measure. -/
def XEq (T : (E n → ℂ) → E n → ℂ) (A B : Set (E n)) (G : P n → ℂ) : Prop :=
  ∀ φ, TestOn (A ×ˢ B) φ → ∫ p in A ×ˢ B, G p * inX T φ p = 0

/-- Euler–Lagrange equation of the regularized minimization. -/
def EL (T : (E n → ℂ) → E n → ℂ) (A B S₁ : Set (E n)) (ε : ℝ) (F G : P n → ℂ) : Prop :=
  ∀ v, MemLp v 2 (volume.restrict (A ×ˢ B)) → XEq T A B v →
    (∫ p in S₁ ×ˢ B, (G p - F p) * conj (v p)) +
      ((ε ^ 2 : ℝ) : ℂ) * ∫ p in A ×ˢ B, G p * conj (v p) = 0

open Classical in
/-- The conjugated test operator as an `L²` element (zero when not square integrable). -/
def wX (T : (E n → ℂ) → E n → ℂ) (A B : Set (E n)) (φ : P n → ℂ) :
    Lp ℂ 2 (volume.restrict (A ×ˢ B)) :=
  if h : MemLp (inX T φ) 2 (volume.restrict (A ×ˢ B)) then (memLp_conj h).toLp _ else 0

/-- Solutions of the `x`-equation in `L²(A × B)`. -/
def Vsp (T : (E n → ℂ) → E n → ℂ) (A B : Set (E n)) :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (A ×ˢ B))) where
  carrier := {G | ∀ φ, TestOn (A ×ˢ B) φ → inner ℂ (wX T A B φ) G = 0}
  add_mem' := fun {a b} ha hb φ hφ => by
    rw [inner_add_right, ha φ hφ, hb φ hφ, add_zero]
  zero_mem' := fun φ _ => inner_zero_right _
  smul_mem' := fun c G hG φ hφ => by
    rw [inner_smul_right, hG φ hφ, mul_zero]

theorem isClosed_Vsp (T : (E n → ℂ) → E n → ℂ) (A B : Set (E n)) :
    IsClosed (Vsp T A B : Set (Lp ℂ 2 (volume.restrict (A ×ˢ B)))) := by
  show IsClosed {G | ∀ φ, TestOn (A ×ˢ B) φ → inner ℂ (wX T A B φ) G = 0}
  simp only [ofPred_forall]
  exact isClosed_iInter fun φ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const.inner continuous_id) continuous_const

theorem memLp_inX {T : (E n → ℂ) → E n → ℂ} {A B : Set (E n)} (hT : GoodX T A)
    (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤) {φ : P n → ℂ} (hφ : TestOn (A ×ˢ B) φ) :
    MemLp (inX T φ) 2 (volume.restrict (A ×ˢ B)) := by
  have := finite_rect hAf hBf
  obtain ⟨hm, ⟨C, hC⟩, -⟩ := hT φ hφ.1 hφ.2.1 (hφ.2.2.trans (prod_mono le_rfl (subset_univ _)))
  exact MemLp.of_bound hm.restrict C (ae_restrict_of_ae hC)

theorem mem_Vsp {T : (E n → ℂ) → E n → ℂ} {A B : Set (E n)} (hT : GoodX T A)
    (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤) (G : Lp ℂ 2 (volume.restrict (A ×ˢ B))) :
    G ∈ Vsp T A B ↔ XEq T A B G := by
  show (∀ φ, TestOn (A ×ˢ B) φ → inner ℂ (wX T A B φ) G = 0) ↔ _
  refine forall_congr' fun φ => imp_congr_right fun hφ => ?_
  have h := memLp_inX hT hAf hBf hφ
  simp only [wX, h, ↓reduceDIte, inner_conj_toLp]

theorem inner_Lp_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} (v w : Lp ℂ 2 μ) :
    inner ℂ v w = ∫ p, w p * conj (v p) ∂μ := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply]

theorem restrict_rect_sub {A B S₁ : Set (E n)} (hS₁m : MeasurableSet S₁) (hBm : MeasurableSet B)
    (hS₁ : S₁ ⊆ A) :
    ((volume : Measure (P n)).restrict (A ×ˢ B)).restrict (S₁ ×ˢ B) =
      volume.restrict (S₁ ×ˢ B) := by
  rw [Measure.restrict_restrict (hS₁m.prod hBm), inter_eq_left.mpr (prod_mono hS₁ le_rfl)]

/-- The restriction operator from the solution space. -/
def Rop (T : (E n → ℂ) → E n → ℂ) (A B : Set (E n)) (s : Set (P n)) :
    Vsp T A B →L[ℂ] Lp ℂ 2 ((volume.restrict (A ×ˢ B)).restrict s) :=
  (LpToLpRestrictCLM (P n) ℂ ℂ (volume.restrict (A ×ˢ B)) 2 s).comp (Vsp T A B).subtypeL

theorem Rop_coeFn (T : (E n → ℂ) → E n → ℂ) (A B : Set (E n)) (s : Set (P n))
    (v : Vsp T A B) : (Rop T A B s v : P n → ℂ) =ᵐ[(volume.restrict (A ×ˢ B)).restrict s]
      ((v : Lp ℂ 2 (volume.restrict (A ×ˢ B))) : P n → ℂ) :=
  LpToLpRestrictCLM_coeFn ℂ s _

theorem toReal_norm_le {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : a.toReal ≤ b.toReal) :
    a ≤ b := (ENNReal.toReal_le_toReal ha hb).mp h

/-- Inner products in the solution space and its restriction, as integrals. -/
theorem inner_R_eq {T : (E n → ℂ) → E n → ℂ} {A B S₁ : Set (E n)} (hS₁m : MeasurableSet S₁)
    (hBm : MeasurableSet B) (hS₁ : S₁ ⊆ A) (v w : Vsp T A B)
    (g : Lp ℂ 2 ((volume.restrict (A ×ˢ B)).restrict (S₁ ×ˢ B))) :
    inner ℂ (Rop T A B (S₁ ×ˢ B) v) (Rop T A B (S₁ ×ˢ B) w - g) =
      ∫ p in S₁ ×ˢ B, ((w.1 : P n → ℂ) p - g p) * conj ((v.1 : P n → ℂ) p) := by
  rw [inner_Lp_eq, ← restrict_rect_sub hS₁m hBm hS₁]
  refine integral_congr_ae ?_
  filter_upwards [Rop_coeFn T A B (S₁ ×ˢ B) v, Rop_coeFn T A B (S₁ ×ˢ B) w,
    Lp.coeFn_sub (Rop T A B (S₁ ×ˢ B) w) g] with p h1 h2 h3
  rw [h3, Pi.sub_apply, h2, h1]

/-- Existence of the regularized minimizer, its Euler–Lagrange equation, and the comparison
with `w = 0`. -/
theorem exists_reg {T : (E n → ℂ) → E n → ℂ} {A B S₁ : Set (E n)} (hT : GoodX T A)
    (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤) (hS₁m : MeasurableSet S₁) (hBm : MeasurableSet B)
    (hS₁ : S₁ ⊆ A) {ε : ℝ} (hε : 0 < ε) {F : P n → ℂ}
    (hF : MemLp F 2 (volume.restrict (S₁ ×ˢ B))) :
    ∃ G : P n → ℂ, StronglyMeasurable G ∧ MemLp G 2 (volume.restrict (A ×ˢ B)) ∧ XEq T A B G ∧
      EL T A B S₁ ε F G ∧
      eLpNorm G 2 (volume.restrict (S₁ ×ˢ B)) ≤ eLpNorm F 2 (volume.restrict (S₁ ×ˢ B)) ∧
      ENNReal.ofReal ε * eLpNorm G 2 (volume.restrict (A ×ˢ B)) ≤
        eLpNorm F 2 (volume.restrict (S₁ ×ˢ B)) := by
  have hμs := restrict_rect_sub hS₁m hBm hS₁ (A := A)
  have : CompleteSpace (Vsp T A B) := (isClosed_Vsp T A B).completeSpace_coe
  set R := Rop T A B (S₁ ×ˢ B)
  have hF' : MemLp F 2 ((volume.restrict (A ×ˢ B)).restrict (S₁ ×ˢ B)) := hμs ▸ hF
  set f := hF'.toLp F
  obtain ⟨Aop, hA⟩ := exists_resolvent R hε
  set w := Aop f
  set G : Lp ℂ 2 (volume.restrict (A ×ˢ B)) := w.1
  refine ⟨G, Lp.stronglyMeasurable _, Lp.memLp _, (mem_Vsp hT hAf hBf _).mp w.2, ?_, ?_⟩
  · intro v hv hvx
    have hv' : hv.toLp v ∈ Vsp T A B := by
      refine (mem_Vsp hT hAf hBf _).mpr fun φ hφ => ?_
      rw [← hvx φ hφ]
      refine integral_congr_ae ?_
      filter_upwards [hv.coeFn_toLp] with p hp
      rw [hp]
    set v' : Vsp T A B := ⟨hv.toLp v, hv'⟩
    have h0 := congrArg (inner ℂ v') (hA f)
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, inner_zero_right,
      Submodule.coe_inner, Submodule.coe_smul, inner_smul_right, inner_R_eq hS₁m hBm hS₁,
      inner_Lp_eq] at h0
    have e1 : ∫ p in S₁ ×ˢ B, (G p - f p) * conj ((v'.1 : P n → ℂ) p) =
        ∫ p in S₁ ×ˢ B, (G p - F p) * conj (v p) := by
      refine integral_congr_ae ?_
      rw [← hμs]
      filter_upwards [hF'.coeFn_toLp, ae_restrict_of_ae hv.coeFn_toLp] with p h1 h2
      simp only [v', f] at h1 h2 ⊢
      rw [h1, h2]
    have e2 : ∫ p, G p * conj ((v'.1 : P n → ℂ) p) ∂(volume.restrict (A ×ˢ B)) =
        ∫ p in A ×ˢ B, G p * conj (v p) := by
      refine integral_congr_ae ?_
      filter_upwards [hv.coeFn_toLp] with p h1
      simp only [v'] at h1 ⊢
      rw [h1]
    rw [e1, e2] at h0
    exact h0
  · obtain ⟨b1, b2⟩ := bound_zero R hε (hA f)
    have nR : ‖R w‖ = (eLpNorm G 2 (volume.restrict (S₁ ×ˢ B))).toReal := by
      rw [Lp.norm_def, ← hμs]
      congr 1
      exact eLpNorm_congr_ae (Rop_coeFn T A B _ w)
    have nf : ‖f‖ = (eLpNorm F 2 (volume.restrict (S₁ ×ˢ B))).toReal := by
      rw [Lp.norm_def, ← hμs]
      congr 1
      exact eLpNorm_congr_ae hF'.coeFn_toLp
    have nw : ‖w‖ = (eLpNorm G 2 (volume.restrict (A ×ˢ B))).toReal := by
      rw [← Submodule.norm_coe, Lp.norm_def]
    have hFf : eLpNorm F 2 (volume.restrict (S₁ ×ˢ B)) ≠ ⊤ := hF.eLpNorm_ne_top
    have hGf : eLpNorm G 2 (volume.restrict (A ×ˢ B)) ≠ ⊤ := Lp.eLpNorm_ne_top _
    have hGsf : eLpNorm G 2 (volume.restrict (S₁ ×ˢ B)) ≠ ⊤ := by
      rw [← hμs]; exact ((Lp.memLp G).restrict _).eLpNorm_ne_top
    refine ⟨toReal_norm_le hGsf hFf (nR ▸ nf ▸ b1), ?_⟩
    rw [nw, nf] at b2
    calc ENNReal.ofReal ε * eLpNorm G 2 (volume.restrict (A ×ˢ B))
        = ENNReal.ofReal (ε * (eLpNorm G 2 (volume.restrict (A ×ˢ B))).toReal) := by
          rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_toReal hGf]
      _ ≤ ENNReal.ofReal (eLpNorm F 2 (volume.restrict (S₁ ×ˢ B))).toReal :=
          ENNReal.ofReal_le_ofReal b2
      _ = _ := ENNReal.ofReal_toReal hFf

/-- Comparison with a solution `F₀` of the `x`-equation (TeX 2505–2508). -/
theorem compare_reg {T : (E n → ℂ) → E n → ℂ} {A B S₁ : Set (E n)} (hT : GoodX T A)
    (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤) (hS₁m : MeasurableSet S₁) (hBm : MeasurableSet B)
    (hS₁ : S₁ ⊆ A) {ε : ℝ} (hε : 0 < ε) {G F₀ : P n → ℂ}
    (hG : MemLp G 2 (volume.restrict (A ×ˢ B))) (hGx : XEq T A B G)
    (hF₀ : MemLp F₀ 2 (volume.restrict (A ×ˢ B))) (hF₀x : XEq T A B F₀)
    (hEL : EL T A B S₁ ε F₀ G) :
    eLpNorm (G - F₀) 2 (volume.restrict (A ×ˢ B)) ≤ eLpNorm F₀ 2 (volume.restrict (A ×ˢ B)) ∧
      eLpNorm (G - F₀) 2 (volume.restrict (S₁ ×ˢ B)) ≤
        ENNReal.ofReal ε * eLpNorm F₀ 2 (volume.restrict (A ×ˢ B)) := by
  have hμs := restrict_rect_sub hS₁m hBm hS₁ (A := A)
  have : CompleteSpace (Vsp T A B) := (isClosed_Vsp T A B).completeSpace_coe
  set R := Rop T A B (S₁ ×ˢ B)
  have memV : ∀ {H : P n → ℂ} (hH : MemLp H 2 (volume.restrict (A ×ˢ B))), XEq T A B H →
      hH.toLp H ∈ Vsp T A B := fun {H} hH hHx => by
    refine (mem_Vsp hT hAf hBf _).mpr fun φ hφ => ?_
    rw [← hHx φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [hH.coeFn_toLp] with p hp
    rw [hp]
  set w : Vsp T A B := ⟨hG.toLp G, memV hG hGx⟩
  set w₀ : Vsp T A B := ⟨hF₀.toLp F₀, memV hF₀ hF₀x⟩
  have heq : ContinuousLinearMap.adjoint R (R w - R w₀) + ((ε ^ 2 : ℝ) : ℂ) • w = 0 := by
    refine ext_inner_left ℂ fun v => ?_
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, inner_zero_right,
      Submodule.coe_inner, Submodule.coe_smul, inner_smul_right, inner_R_eq hS₁m hBm hS₁,
      inner_Lp_eq]
    have hvx : XEq T A B (v.1 : P n → ℂ) := (mem_Vsp hT hAf hBf _).mp v.2
    have h := hEL _ (Lp.memLp _) hvx
    have e1 : ∫ p in S₁ ×ˢ B, ((w.1 : P n → ℂ) p - (R w₀) p) * conj ((v.1 : P n → ℂ) p) =
        ∫ p in S₁ ×ˢ B, (G p - F₀ p) * conj ((v.1 : P n → ℂ) p) := by
      refine integral_congr_ae ?_
      rw [← hμs]
      filter_upwards [Rop_coeFn T A B _ w₀, ae_restrict_of_ae hG.coeFn_toLp,
        ae_restrict_of_ae hF₀.coeFn_toLp] with p h1 h2 h3
      simp only [w, w₀] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    have e2 : ∫ p, (w.1 : P n → ℂ) p * conj ((v.1 : P n → ℂ) p) ∂(volume.restrict (A ×ˢ B)) =
        ∫ p in A ×ˢ B, G p * conj ((v.1 : P n → ℂ) p) := by
      refine integral_congr_ae ?_
      filter_upwards [hG.coeFn_toLp] with p h1
      simp only [w] at h1 ⊢
      rw [h1]
    rw [e1, e2]
    exact h
  obtain ⟨b1, b2⟩ := bound_self R hε heq
  have hD : ((w - w₀).1 : P n → ℂ) =ᵐ[volume.restrict (A ×ˢ B)]
      G - F₀ := by
    filter_upwards [Lp.coeFn_sub w.1 w₀.1, hG.coeFn_toLp,
      hF₀.coeFn_toLp] with p h1 h2 h3
    simp only [Submodule.coe_sub, w, w₀] at h1 h2 h3 ⊢
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  have nD : ‖w - w₀‖ = (eLpNorm (G - F₀) 2 (volume.restrict (A ×ˢ B))).toReal := by
    rw [← Submodule.norm_coe, Lp.norm_def, eLpNorm_congr_ae hD]
  have n0 : ‖w₀‖ = (eLpNorm F₀ 2 (volume.restrict (A ×ˢ B))).toReal := by
    rw [← Submodule.norm_coe, Lp.norm_def, eLpNorm_congr_ae hF₀.coeFn_toLp]
  have nR : ‖R w - R w₀‖ = (eLpNorm (G - F₀) 2 (volume.restrict (S₁ ×ˢ B))).toReal := by
    rw [← map_sub, Lp.norm_def, ← hμs]
    congr 1
    exact eLpNorm_congr_ae ((Rop_coeFn T A B _ (w - w₀)).trans (ae_restrict_of_ae hD))
  have hF₀f : eLpNorm F₀ 2 (volume.restrict (A ×ˢ B)) ≠ ⊤ := hF₀.eLpNorm_ne_top
  have hDf : eLpNorm (G - F₀) 2 (volume.restrict (A ×ˢ B)) ≠ ⊤ := (hG.sub hF₀).eLpNorm_ne_top
  have hDsf : eLpNorm (G - F₀) 2 (volume.restrict (S₁ ×ˢ B)) ≠ ⊤ := by
    rw [← hμs]; exact ((hG.sub hF₀).restrict _).eLpNorm_ne_top
  refine ⟨toReal_norm_le hDf hF₀f (nD ▸ n0 ▸ b1), ?_⟩
  rw [nR, n0] at b2
  calc eLpNorm (G - F₀) 2 (volume.restrict (S₁ ×ˢ B))
      = ENNReal.ofReal (eLpNorm (G - F₀) 2 (volume.restrict (S₁ ×ˢ B))).toReal :=
        (ENNReal.ofReal_toReal hDsf).symm
    _ ≤ ENNReal.ofReal (ε * (eLpNorm F₀ 2 (volume.restrict (A ×ˢ B))).toReal) :=
        ENNReal.ofReal_le_ofReal b2
    _ = _ := by rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_toReal hF₀f]

end LocalCalderon.Thm21.Cross
