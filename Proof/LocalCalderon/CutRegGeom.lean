module

public import Proof.LocalCalderon.CollarD4Comp
public import Proof.LocalCalderon.CollarD4Germ
public import Proof.LocalCalderon.CollarD4Uniform
import Proof.LocalCalderon.CollarD4Affine
import Proof.LocalCalderon.CollarD1Elem
import Proof.LocalCalderon.CollarD1Radius
import Proof.LocalCalderon.CutRegRadius
import Mathlib

/-! # Cut regularity: uniform bounded geometry of the collar metric `g` and
smoothness of the distance `d = d_g` in the short regime -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.CutReg
open LocalCalderon.Thm21 Set Filter Metric
open LocalCalderon.Thm21.Geom.D4Local
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem g_entry_eq (C : Collar n) (i l : Fin n) :
    (fun z => C.g z i l) = fun z => Real.exp (-2 * (C.ε * z C.vert)) * C.gm 0 z i l := by
  funext z; simp [Collar.g, Collar.gam, Matrix.smul_apply]

theorem g_entry_contDiffOn (C : Collar n) (i l : Fin n) :
    ContDiffOn ℝ ∞ (fun z => C.g z i l) (C.Ω : Set (E n)) := by
  rw [g_entry_eq]
  have h : ContDiff ℝ ∞ (fun z : E n => Real.exp (-2 * (C.ε * z C.vert))) := by
    have : ContDiff ℝ ∞ (fun z : E n => z C.vert) := (EuclideanSpace.proj C.vert : E n →L[ℝ] ℝ).contDiff
    fun_prop
  exact h.contDiffOn.mul (C.gm_smooth 0 i l)

theorem exp_vert_jet (a : ℝ) (v : Fin n) (p : ℕ) (x : E n) :
    ‖iteratedFDeriv ℝ p (fun z : E n => Real.exp (a * z v)) x‖ ≤ |a| ^ p * Real.exp (a * x v) := by
  let P : E n →L[ℝ] ℝ := EuclideanSpace.proj v
  have hh : ContDiff ℝ ∞ (fun u : ℝ => Real.exp (a * u)) := by fun_prop
  have e : (fun z : E n => Real.exp (a * z v)) = (fun u : ℝ => Real.exp (a * u)) ∘ P := rfl
  rw [e, P.iteratedFDeriv_comp_right hh x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hP : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
    have := PiLp.norm_apply_le z v
    simpa [P] using this
  have hprod : ∏ _i : Fin p, ‖P‖ ≤ 1 := by
    simpa using pow_le_one₀ (norm_nonneg P) hP (n := p)
  have hd : ‖iteratedFDeriv ℝ p (fun u : ℝ => Real.exp (a * u)) (P x)‖ =
      |a| ^ p * Real.exp (a * x v) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have := congrFun (iteratedDeriv_exp_const_mul p a) (P x)
    rw [this, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    rfl
  rw [hd]
  calc |a| ^ p * Real.exp (a * x v) * ∏ _i : Fin p, ‖P‖ ≤ |a| ^ p * Real.exp (a * x v) * 1 := by
        gcongr
    _ = _ := mul_one _

theorem g_entry_jets (K : ℕ → ℝ) : ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧ ∀ C : Collar n, C.Bounded K →
    ∀ (j : ℕ) (i l : Fin n), ∀ x ∈ (C.Ω : Set (E n)),
      ‖iteratedFDeriv ℝ j (fun z => C.g z i l) x‖ ≤ B j := by
  refine ⟨fun j => ∑ p ∈ Finset.range (j + 1), (j.choose p : ℝ) *
    ((2 * |K 0|) ^ p * Real.exp (2 * K 0 ^ 2)) * |K (j - p)|, fun j => ?_, ?_⟩
  · exact Finset.sum_nonneg fun p _ => by positivity
  intro C hC j i l x hx
  have hK := K0_pos C hC
  have hopen := C.Ω.isOpen
  have hφ : ContDiff ℝ ∞ (fun z : E n => Real.exp (-2 * (C.ε * z C.vert))) := by
    have : ContDiff ℝ ∞ (fun z : E n => z C.vert) := (EuclideanSpace.proj C.vert : E n →L[ℝ] ℝ).contDiff
    fun_prop
  have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := ∞)
    (f := fun z : E n => Real.exp (-2 * (C.ε * z C.vert))) (g := fun z => C.gm 0 z i l)
    (s := (C.Ω : Set (E n))) hφ.contDiffOn (C.gm_smooth 0 i l) hopen.uniqueDiffOn hx
    (n := j) (by exact_mod_cast le_top)
  have hfun : (fun z => C.g z i l) = fun y => Real.exp (-2 * (C.ε * y C.vert)) * C.gm 0 y i l :=
    g_entry_eq C i l
  rw [hfun, ← iteratedFDerivWithin_of_isOpen j hopen hx]
  refine hmul.trans (Finset.sum_le_sum fun p hp => ?_)
  have hp : p ≤ j := by simpa [Nat.lt_succ_iff] using hp
  rw [iteratedFDerivWithin_of_isOpen _ hopen hx, iteratedFDerivWithin_of_isOpen _ hopen hx]
  have h1 := exp_vert_jet (-2 * C.ε) C.vert p x
  have h1' : ‖iteratedFDeriv ℝ p (fun z : E n => Real.exp (-2 * (C.ε * z C.vert))) x‖ ≤
      (2 * |K 0|) ^ p * Real.exp (2 * K 0 ^ 2) := by
    have e : (fun z : E n => Real.exp (-2 * (C.ε * z C.vert))) =
        fun z : E n => Real.exp (-2 * C.ε * z C.vert) := by funext z; ring_nf
    rw [e]
    refine h1.trans ?_
    have hε := hC.2.2.2.2.2.2.1
    have hxv := Construct.abs_apply_le_of_mem_ball (hC.2.2.2.2.2.1 hx) C.vert
    have ha : |-2 * C.ε| ≤ 2 * |K 0| := by
      rw [abs_mul, abs_neg, abs_two, abs_of_pos C.ε_pos]
      have : C.ε ≤ |K 0| := hε.trans (le_abs_self _)
      linarith
    have hprod : |C.ε * x C.vert| ≤ K 0 ^ 2 := by
      rw [abs_mul, abs_of_pos C.ε_pos, pow_two]
      exact mul_le_mul hε hxv (abs_nonneg _) hK.le
    have hexp : Real.exp (-2 * C.ε * x C.vert) ≤ Real.exp (2 * K 0 ^ 2) := by
      apply Real.exp_le_exp.mpr
      have := (abs_le.mp hprod).1
      nlinarith
    gcongr
  have h2 : ‖iteratedFDeriv ℝ (j - p) (fun z => C.gm 0 z i l) x‖ ≤ |K (j - p)| :=
    (hC.1 (j - p) 0 i l x hx).trans (le_abs_self _)
  gcongr


/-- Two-sided ellipticity constant of `g` on `Ω`. -/
def LamC (n : ℕ) (K : ℕ → ℝ) : ℝ :=
  |Lg n K| + |((K 0)⁻¹ * Real.exp (-2 * K 0 ^ 2))⁻¹| + 1

theorem LamC_pos (K : ℕ → ℝ) : 0 < LamC n K := by
  unfold LamC; positivity

theorem g_two_sided {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K) {x : E n}
    (hx : x ∈ (C.Ω : Set (E n))) (v : E n) :
    (LamC n K)⁻¹ * ‖v‖ ^ 2 ≤ gIn C.g x v v ∧ gIn C.g x v v ≤ LamC n K * ‖v‖ ^ 2 := by
  have hK := K0_pos C hC
  obtain ⟨hlo, -⟩ := collar_metric_elliptic K hK C hC hx v
  have hup := g_upper C hC hx v
  set ag : ℝ := (K 0)⁻¹ * Real.exp (-2 * K 0 ^ 2) with hag
  have hagp : 0 < ag := by positivity
  constructor
  · have h1 : (LamC n K)⁻¹ ≤ ag := by
      calc (LamC n K)⁻¹ ≤ (ag⁻¹)⁻¹ := by
            apply inv_anti₀ (inv_pos.mpr hagp)
            unfold LamC
            have := abs_nonneg (Lg n K)
            have := le_abs_self (ag⁻¹)
            linarith
        _ = ag := inv_inv ag
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans hlo
  · refine hup.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    unfold LamC
    have := le_abs_self (Lg n K)
    have := abs_nonneg (((K 0)⁻¹ * Real.exp (-2 * K 0 ^ 2))⁻¹)
    linarith

/-- Entry jets of the rescaled metric `g(y + b⁻¹ ξ)` on the unit ball. -/
theorem scaled_jets (K : ℕ → ℝ) : ∃ B : ℕ → ℝ, ∀ C : Collar n, C.Bounded K → ∀ (y : E n) (b : ℝ),
    1 ≤ b → (∀ ξ ∈ Metric.ball (0 : E n) 1, y + b⁻¹ • ξ ∈ (C.Ω : Set (E n))) →
    ∀ (j : ℕ) (i l : Fin n), ∀ ξ ∈ Metric.ball (0 : E n) 1,
      ‖iteratedFDeriv ℝ j (fun ξ => scaledMetric C.g y 1 b ξ i l) ξ‖ ≤ B j := by
  obtain ⟨B, hB0, hB⟩ := g_entry_jets (n := n) K
  refine ⟨B, fun C hC y b hb hsub j i l ξ hξ => ?_⟩
  have hbpos : 0 < b := by linarith
  have hfun : (fun ξ => scaledMetric C.g y 1 b ξ i l) = fun ξ => (fun z => C.g z i l) (y + b⁻¹ • ξ) := by
    funext ξ; simp [scaledMetric]
  rw [hfun]
  have hT := C.Ω.isOpen
  have hdiff : ContDiffOn ℝ (j : ℕ∞ω) (fun z => C.g z i l) (C.Ω : Set (E n)) :=
    (g_entry_contDiffOn C i l).of_le (by exact_mod_cast le_top)
  have hc : (0 : ℝ) ≤ b⁻¹ := (inv_pos.mpr hbpos).le
  refine (norm_iteratedFDeriv_affine_le hT j hdiff y hc (hsub ξ hξ)).trans ?_
  have hc1 : b⁻¹ ^ j ≤ 1 := pow_le_one₀ hc (inv_le_one_of_one_le₀ hb)
  calc b⁻¹ ^ j * ‖iteratedFDeriv ℝ j (fun z => C.g z i l) (y + b⁻¹ • ξ)‖
      ≤ 1 * B j := by
        apply mul_le_mul hc1 (hB C hC j i l _ (hsub ξ hξ)) (norm_nonneg _) zero_le_one
    _ = B j := one_mul _

/-- Radius of the regime in which `ed` is controlled by the Euclidean distance. -/
def RhoE (n : ℕ) (K : ℕ → ℝ) : ℝ := (|K 0| + 1)⁻¹ / Real.sqrt (LamC n K)

theorem RhoE_pos (K : ℕ → ℝ) : 0 < RhoE n K := by
  have := LamC_pos (n := n) K
  unfold RhoE; positivity

theorem ball_in_Omega {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K) {y : E n} (hy : y ∈ C.Y)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ RhoE n K) :
    ∀ x ∈ Metric.ball y ρ, ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ (C.Ω : Set (E n)) := by
  have hK := K0_pos C hC
  have hL := LamC_pos (n := n) K
  have hR : (K 0)⁻¹ ≤ C.R := hC.2.2.2.2.2.2.2.2.2.2.1
  have hsq : 0 < Real.sqrt (LamC n K) := Real.sqrt_pos.mpr hL
  have hup : ∀ x ∈ (C.Ω : Set (E n)), ∀ v : E n, gIn C.g x v v ≤ LamC n K * ‖v‖ ^ 2 :=
    fun x hx v => (g_two_sided C hC hx v).2
  have hlt : Real.sqrt (LamC n K) * ρ < 2 * C.R := by
    have h1 : Real.sqrt (LamC n K) * ρ ≤ (|K 0| + 1)⁻¹ := by
      calc Real.sqrt (LamC n K) * ρ ≤ Real.sqrt (LamC n K) * RhoE n K := by gcongr
        _ = (|K 0| + 1)⁻¹ := by unfold RhoE; field_simp
    have h2 : (|K 0| + 1)⁻¹ < (K 0)⁻¹ := by
      apply inv_strictAnti₀ hK
      have := le_abs_self (K 0); linarith
    have h3 : 0 < (K 0)⁻¹ := inv_pos.mpr hK
    linarith
  intro x hx t ht
  exact C.Ωc_sub ((euclid_ball_in_collar C hL hup hy hρ0 hlt x hx).2.2 t ht).1

theorem ed_upper {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K) {y x : E n} (hy : y ∈ C.Y)
    (hx : ‖x - y‖ < RhoE n K) :
    C.ed x y ≤ ENNReal.ofReal (Real.sqrt (LamC n K) * ‖x - y‖) := by
  have hL := LamC_pos (n := n) K
  have hup : ∀ x ∈ (C.Ω : Set (E n)), ∀ v : E n, gIn C.g x v v ≤ LamC n K * ‖v‖ ^ 2 :=
    fun x hx v => (g_two_sided C hC hx v).2
  have hseg := ball_in_Omega C hC hy (ρ := RhoE n K) (RhoE_pos K) le_rfl x (by simpa [dist_eq_norm] using hx)
  unfold Collar.ed
  rw [cedist_comm']
  exact cedist_segment_le C.g hL.le (BG.g_entries_continuousOn C) hup hseg

/-- The regime constant: points farther than `E r` from `y` are at `g`-distance `≥ 4 r`. -/
def EC (n : ℕ) (K : ℕ → ℝ) : ℝ := 4 * Real.sqrt (LamC n K)

theorem EC_pos (K : ℕ → ℝ) : 0 < EC n K := by
  have := LamC_pos (n := n) K
  unfold EC; positivity

theorem ed_lower {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K) {x y : E n} {r : ℝ}
    (h : EC n K * r < ‖x - y‖) : ENNReal.ofReal (4 * r) ≤ C.ed x y := by
  by_contra hlt
  rw [not_le] at hlt
  have hL := LamC_pos (n := n) K
  have hLi : 0 < (LamC n K)⁻¹ := inv_pos.mpr hL
  have hd := Construct.cedist_lt_dist (g := C.g) (Ω := (C.Ω : Set (E n))) hLi
    (BG.g_entries_continuousOn C) (fun x hx v => (g_two_sided C hC hx v).1) hlt
  rw [dist_eq_norm, Real.sqrt_inv, div_inv_eq_mul] at hd
  unfold EC at h
  nlinarith


/-- In the regime `‖x₀ - y₀‖ ≤ E r₀`, `d` is smooth near `(x₀, y₀)` with the BG jet bounds. -/
theorem dist_regime (K : ℕ → ℝ) :
    ∃ (ρ₁ : ℝ) (Cd : ℕ → ℝ), 0 < ρ₁ ∧ ∀ C : Collar n, C.Bounded K → ∀ y₀ ∈ interior C.Y,
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ ρ₁ → ∀ x₀ : E n, x₀ ≠ y₀ → ‖x₀ - y₀‖ ≤ EC n K * r₀ →
      ContDiffAt ℝ ∞ (fun q : P n => C.d q.1 q.2) (x₀, y₀) ∧
      (∀ᶠ q in 𝓝 (x₀, y₀), C.ed q.1 q.2 ≠ ⊤) ∧
      ∀ j : ℕ, 1 ≤ j → ‖iteratedFDeriv ℝ j (fun q : P n => C.d q.1 q.2) (x₀, y₀)‖ ≤
        Cd j * C.d x₀ y₀ ^ (1 - (j : ℤ)) := by
  obtain ⟨B, hB⟩ := scaled_jets (n := n) K
  have hΛ := LamC_pos (n := n) K
  set Λ := LamC n K with hΛdef
  obtain ⟨ρ, hρ, Cj, H⟩ := uniform_scaled_local (n := n) Λ B hΛ
  have hsqΛ : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
  have hsqΛi : 0 < Real.sqrt Λ⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hΛ)
  set ρ' := min ρ (min (1 / 8) (Real.sqrt Λ⁻¹ / (8 * Real.sqrt Λ))) with hρ'
  have hρ'pos : 0 < ρ' := lt_min hρ (lt_min (by norm_num) (by positivity))
  have hρ'1 : ρ' ≤ ρ := min_le_left _ _
  have hρ'2 : ρ' ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ'3 : ρ' ≤ Real.sqrt Λ⁻¹ / (8 * Real.sqrt Λ) := (min_le_right _ _).trans (min_le_right _ _)
  have hE := EC_pos (n := n) K
  have hRho := RhoE_pos (n := n) K
  set Ec := EC n K with hEdef
  refine ⟨min (min (ρ' / (2 * Ec)) (RhoE n K * ρ' / (2 * Ec))) (RhoE n K / (2 * Ec)), Cj,
    lt_min (lt_min (by positivity) (by positivity)) (by positivity), ?_⟩
  intro C hC y₀ hy₀ r₀ hr₀ hr₀ρ x₀ hne hxE
  have hyY : y₀ ∈ C.Y := interior_subset hy₀
  have hr1 : r₀ ≤ ρ' / (2 * Ec) := hr₀ρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : r₀ ≤ RhoE n K * ρ' / (2 * Ec) := hr₀ρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : r₀ ≤ RhoE n K / (2 * Ec) := hr₀ρ.trans (min_le_right _ _)
  set b := ρ' / (2 * Ec * r₀) with hb
  have hbpos : 0 < b := by positivity
  have hb1 : 1 ≤ b := by
    rw [hb, le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ (by positivity : 0 < 2 * Ec)).mp hr1
    linarith
  have hbinv : b⁻¹ = 2 * Ec * r₀ / ρ' := by rw [hb, inv_div]
  have hbinv_le : b⁻¹ ≤ RhoE n K := by
    rw [hbinv, div_le_iff₀ hρ'pos]
    have := (le_div_iff₀ (by positivity : 0 < 2 * Ec)).mp hr2
    linarith
  have hbinv_pos : 0 < b⁻¹ := inv_pos.mpr hbpos
  -- the unit ball lies in the rescaled domain
  have hsubpt : ∀ ξ ∈ Metric.ball (0 : E n) 1, y₀ + b⁻¹ • ξ ∈ (C.Ω : Set (E n)) := by
    intro ξ hξ
    have hx : y₀ + b⁻¹ • ξ ∈ Metric.ball y₀ b⁻¹ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hbinv_pos]
      have : ‖ξ‖ < 1 := by simpa using hξ
      nlinarith
    have := ball_in_Omega C hC hyY hbinv_pos hbinv_le _ hx 1 ⟨zero_le_one, le_rfl⟩
    simpa using this
  have hsub : Metric.ball (0 : E n) 1 ⊆ {ξ | y₀ + b⁻¹ • ξ ∈ (C.Ω : Set (E n))} := hsubpt
  have haff : Continuous (fun ξ : E n => y₀ + b⁻¹ • ξ) := by fun_prop
  have hkfun : ∀ i l, (fun ξ => scaledMetric C.g y₀ 1 b ξ i l) =
      fun ξ => (fun z => C.g z i l) (y₀ + b⁻¹ • ξ) := by
    intro i l; funext ξ; simp [scaledMetric]
  have hcont : ∀ i l, ContinuousOn (fun ξ => scaledMetric C.g y₀ 1 b ξ i l)
      {ξ | y₀ + b⁻¹ • ξ ∈ (C.Ω : Set (E n))} := by
    intro i l
    rw [hkfun]
    exact (BG.g_entries_continuousOn C i l).comp haff.continuousOn (fun ξ hξ => hξ)
  have hsm : ∀ i l, ContDiffOn ℝ ∞ (fun ξ => scaledMetric C.g y₀ 1 b ξ i l) (Metric.ball (0 : E n) 1) := by
    intro i l
    rw [hkfun]
    exact (g_entry_contDiffOn C i l).comp (contDiffOn_const.add (contDiffOn_id.const_smul b⁻¹))
      (fun ξ hξ => hsubpt ξ hξ)
  have hsymm : ∀ ξ ∈ Metric.ball (0 : E n) 1, (scaledMetric C.g y₀ 1 b ξ).IsSymm := by
    intro ξ hξ
    have hg : (C.gm 0 (y₀ + b⁻¹ • ξ)).IsSymm := (C.gm_posDef 0 _ (hsubpt ξ hξ)).isHermitian
    simp only [scaledMetric, Collar.g, Collar.gam]
    exact (hg.smul _).smul _
  have hell : ∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n,
      Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn (scaledMetric C.g y₀ 1 b) ξ v v ∧
        gIn (scaledMetric C.g y₀ 1 b) ξ v v ≤ Λ * ‖v‖ ^ 2 := by
    intro ξ hξ v
    have h1 : gIn (scaledMetric C.g y₀ 1 b) ξ v v = gIn C.g (y₀ + b⁻¹ • ξ) v v := by
      change gIn (fun ξ => (1 : ℝ) ^ 2 • C.g (y₀ + b⁻¹ • ξ)) ξ v v = _
      rw [BG.gIn_smul_field (fun _ => (1 : ℝ) ^ 2) (fun ξ => C.g (y₀ + b⁻¹ • ξ))]
      simp only [one_pow, one_mul]
      rfl
    rw [h1]
    exact g_two_sided C hC (hsubpt ξ hξ) v
  have hjet : ∀ j i l, ∀ ξ ∈ Metric.ball (0 : E n) 1,
      ‖iteratedFDeriv ℝ j (fun ξ => scaledMetric C.g y₀ 1 b ξ i l) ξ‖ ≤ B j :=
    fun j i l ξ hξ => hB C hC y₀ b hb1 hsubpt j i l ξ hξ
  -- the point in rescaled coordinates
  set ξ₀ : E n := b • (x₀ - y₀) with hξ₀
  have hξnorm : ‖ξ₀‖ = b * ‖x₀ - y₀‖ := by
    rw [hξ₀, norm_smul, Real.norm_eq_abs, abs_of_pos hbpos]
  have hξpos : 0 < ‖ξ₀‖ := by
    rw [hξnorm]; exact mul_pos hbpos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hξle : ‖ξ₀‖ ≤ ρ' / 2 := by
    rw [hξnorm]
    calc b * ‖x₀ - y₀‖ ≤ b * (Ec * r₀) := by gcongr
      _ = ρ' / 2 := by rw [hb]; field_simp
  have hξρ : ‖ξ₀‖ < ρ := by linarith
  obtain ⟨hloc, hsmooth, hJ, -⟩ := H C.g y₀ 1 b one_pos hbpos (C.Ω : Set (E n)) hsub hcont hsm hsymm
    hell hjet x₀ hξpos hξρ
  -- germ identity
  have hgerm := scaled_cdist_ball_germ C.g y₀ (a := 1) (b := b) (ell := Λ⁻¹) (B := Λ) one_pos hbpos
    (inv_pos.mpr hΛ) hΛ.le (C.Ω : Set (E n)) (x₀, y₀) hsub hcont (fun ξ hξ v => (hell ξ hξ v).1)
    (fun ξ hξ v => (hell ξ hξ v).2)
    (by simp only; rw [← hξ₀]; linarith)
    (by simp)
    (by
      simp only [sub_self, smul_zero, zero_sub, norm_neg]
      rw [← hξ₀]
      have h1 : Real.sqrt Λ * ‖ξ₀‖ ≤ Real.sqrt Λ * (ρ' / 2) := by gcongr
      have h2 : Real.sqrt Λ * ρ' ≤ Real.sqrt Λ⁻¹ / 8 := by
        calc Real.sqrt Λ * ρ' ≤ Real.sqrt Λ * (Real.sqrt Λ⁻¹ / (8 * Real.sqrt Λ)) := by gcongr
          _ = Real.sqrt Λ⁻¹ / 8 := by field_simp
      linarith)
  have hsmY : ContDiffAt ℝ ∞ (fun q : P n => cdist (scaledMetric C.g y₀ 1 b) (Metric.ball 0 1) q.1 q.2)
      (b • ((x₀, y₀).1 - y₀), b • ((x₀, y₀).2 - y₀)) := by
    have : b • ((x₀, y₀).2 - y₀) = (0 : E n) := by simp
    rw [this]
    exact hsmooth
  have hd_smooth := smooth_of_scaled_germ C.g y₀ (a := 1) (b := b) one_pos hbpos (C.Ω : Set (E n))
    (x₀, y₀) hgerm hsmY
  refine ⟨hd_smooth, ?_, ?_⟩
  · -- finiteness near the point
    have h1 : ∀ᶠ q in 𝓝 (x₀, y₀), q.2 ∈ C.Y :=
      (continuous_snd.continuousAt.eventually (isOpen_interior.mem_nhds hy₀)).mono
        (fun q hq => interior_subset hq)
    have hlt : ‖x₀ - y₀‖ < RhoE n K := by
      have : Ec * r₀ ≤ RhoE n K / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * Ec)).mp hr3
        linarith
      linarith
    have h2 : ∀ᶠ q in 𝓝 (x₀, y₀), ‖q.1 - q.2‖ < RhoE n K :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show ‖(x₀, y₀).1 - (x₀, y₀).2‖ < _ from hlt)
    filter_upwards [h1, h2] with q hq1 hq2
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ed_upper C hC hq1 hq2)
  · intro j hj
    set dkF : P n → ℝ := fun q => cdist (scaledMetric C.g y₀ 1 b) (Metric.ball 0 1) q.1 q.2 with hdkF
    set z₀ : P n := -(b • ((y₀, y₀) : P n)) with hz₀
    have hpair : ∀ q : P n, z₀ + b • q = (b • (q.1 - y₀), b • (q.2 - y₀)) := by
      intro q
      ext <;> simp [z₀, smul_sub] <;> ring
    have hpt : z₀ + b • ((x₀, y₀) : P n) = (ξ₀, 0) := by
      rw [hpair]; ext <;> simp [ξ₀]
    have hsmF : ContDiffAt ℝ ∞ dkF (z₀ + b • ((x₀, y₀) : P n)) := by
      rw [hpt]; exact hsmooth
    have haffP : ContDiffAt ℝ ∞ (fun q : P n => z₀ + b • q) (x₀, y₀) :=
      contDiffAt_const.add (contDiffAt_id.const_smul b)
    have hF : ContDiffAt ℝ ∞ (fun q : P n => dkF (z₀ + b • q)) (x₀, y₀) :=
      ContDiffAt.comp (g := dkF) (f := fun q : P n => z₀ + b • q) (x₀, y₀) hsmF haffP
    have heq : (fun q : P n => C.d q.1 q.2) =ᶠ[𝓝 (x₀, y₀)] fun q => b⁻¹ • dkF (z₀ + b • q) := by
      filter_upwards [hgerm] with q hq
      rw [hpair]
      change cdist C.g C.Ω q.1 q.2 = b⁻¹ • _
      have hq' : cdist (scaledMetric C.g y₀ 1 b) (Metric.ball 0 1) (b • (q.1 - y₀)) (b • (q.2 - y₀)) =
          1 * b * cdist C.g C.Ω q.1 q.2 := hq
      rw [smul_eq_mul]
      change _ = b⁻¹ * cdist (scaledMetric C.g y₀ 1 b) (Metric.ball 0 1) (b • (q.1 - y₀)) (b • (q.2 - y₀))
      rw [hq']
      field_simp
    rw [iteratedFDeriv_congr_nhds heq, iteratedFDeriv_const_smul_apply' (hF.of_le (by exact_mod_cast le_top)), norm_smul,
      Real.norm_eq_abs, abs_of_pos hbinv_pos]
    have h1 := norm_iteratedFDeriv_affine_le' z₀ hbpos.le j (f := dkF) (ξ := ((x₀, y₀) : P n))
      (hsmF.of_le (by exact_mod_cast le_top))
    have h2 := hJ j hj
    have hval : dkF (ξ₀, 0) = b * C.d x₀ y₀ := by
      have := hloc
      simp only [one_mul] at this
      exact this
    have h2' : ‖iteratedFDeriv ℝ j dkF (z₀ + b • ((x₀, y₀) : P n))‖ ≤
        Cj j * (b * C.d x₀ y₀) ^ (1 - (j : ℤ)) := by
      rw [hpt, ← hval]; exact h2
    have hkey : b⁻¹ * (b ^ j * (Cj j * (b * C.d x₀ y₀) ^ (1 - (j : ℤ)))) =
        Cj j * C.d x₀ y₀ ^ (1 - (j : ℤ)) := by
      rw [mul_zpow]
      have h0 : b⁻¹ * b ^ j * b ^ (1 - (j : ℤ)) = 1 := by
        rw [← zpow_neg_one, ← zpow_natCast, ← zpow_add₀ hbpos.ne', ← zpow_add₀ hbpos.ne']
        have : (-1 : ℤ) + j + (1 - j) = 0 := by ring
        rw [this, zpow_zero]
      calc b⁻¹ * (b ^ j * (Cj j * (b ^ (1 - (j : ℤ)) * C.d x₀ y₀ ^ (1 - (j : ℤ)))))
          = (b⁻¹ * b ^ j * b ^ (1 - (j : ℤ))) * (Cj j * C.d x₀ y₀ ^ (1 - (j : ℤ))) := by ring
        _ = _ := by rw [h0, one_mul]
    rw [← hkey]
    gcongr
    exact h1.trans (by gcongr)

end LocalCalderon.Thm21.Geom.CutReg
