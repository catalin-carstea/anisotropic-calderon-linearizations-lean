module

public import Proof.LocalCalderon.CollarD1CoreFields
import Proof.LocalCalderon.CollarD1CoreStd
public import Proof.LocalCalderon.CollarD1Core
public import Proof.LocalCalderon.CollarD1Elem
public import Proof.LocalCalderon.CollarD1RaysFam
import Proof.LocalCalderon.CollarD1Flow
import TauCeti.Analysis.ODE.InitialCondition
import Mathlib

/-! # D1 core: existence of the core (G2) -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal Matrix
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
set_option linter.unusedVariables false

/-- The two dilated metrics. -/
def gmF {n : ℕ} (g₁ g₂ : MetricField n) (lam : ℝ) : Fin 2 → MetricField n :=
  ![fun z => g₁ (lam • z), fun z => g₂ (lam • z)]

section atlam
variable {n : ℕ} {I : Interface n} {g₁ g₂ : MetricField n} {ε δ c : ℝ} {vert : Fin n}
  {Ψ Φ : E n × ℝ → E n} {r r₁ l : ℝ} {rρ Cρ a ρ₀ R₀ t₀ lam₁ : ℝ}

theorem core_at_lam_with_std (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (cs : ChartSpec I g₁ ε δ c vert Ψ Φ r r₁ l)
    (nh : NumHyp r r₁ l rρ Cρ a δ ρ₀ R₀ t₀ lam₁)
    (hU : Metric.closedBall (0 : E n) rρ ⊆ I.U)
    (hq : ∀ z : E n, ‖z‖ ≤ rρ → |I.ρ z - a * z vert| ≤ Cρ * ‖z‖ ^ 2)
    (hε : 0 < ε) (hc : 0 < c) {lam : ℝ} (hl : lam ∈ Ioo 0 lam₁)
    {F : E n → ℝ} (hF : ContDiff ℝ ∞ F) (hF2 : ∀ y, F y ∈ Icc (0 : ℝ) 1)
    (hF3 : ∀ y ∈ bc vert (7 * R₀ / 8) (5 * t₀ / 2), F y = 1)
    (hF4 : ∀ y, y ∉ bc vert (15 * R₀ / 16) (11 * t₀ / 4) → F y = 0)
    {K : ℕ → ℝ} {δ' : ℝ}
    (hBg : ∀ k j i l', ∀ x ∈ Metric.ball (0 : E n) ρ₀,
      ‖iteratedFDeriv ℝ k (fun z => gmF g₁ g₂ lam j z i l') x‖ ≤ K k)
    (hBe : ∀ j, ∀ x ∈ Metric.ball (0 : E n) ρ₀, ∀ v : E n,
      (K 0)⁻¹ * ‖v‖ ^ 2 ≤ gIn (gmF g₁ g₂ lam j) x v v)
    (hBψ : ∀ k, ∀ x ∈ Metric.ball (0 : E n) ρ₀,
      ‖iteratedFDeriv ℝ k (fun z => Φ (z, lam) vert) x‖ ≤ K k)
    (hBz : ∀ k, ∀ x ∈ Metric.ball (0 : E n) ρ₀,
      ‖iteratedFDeriv ℝ k (fun z => collarTangential vert (Φ (z, lam))) x‖ ≤ K k)
    (hBχ : ∀ k x, ‖iteratedFDeriv ℝ k (chiF F Φ lam ρ₀) x‖ ≤ K k)
    (hK0 : ρ₀ < K 0 ∧ ε ≤ K 0 ∧ (K 0)⁻¹ ≤ c ∧ (K 0)⁻¹ ≤ t₀ ∧ (K 0)⁻¹ ≤ R₀)
    (hδ : 0 < δ') (hδK : δ' * K 1 < t₀ / 16) (hδt : δ' ≤ t₀ / 4) :
    ∃ cc : Core n, cc.Of I g₁ g₂ ρ₀ lam ∧ cc.vert = vert ∧ cc.ε = ε ∧ cc.t₀ = t₀ ∧
      cc.R₀ = R₀ ∧ cc.Bd K ∧ cc.Marg δ' ∧
      IsConnected (interior cc.Y) ∧ volume (frontier cc.Y) = 0 ∧ cc.ψ 0 = 0 ∧
      (∀ y ∈ cc.Y, cc.ψ y < 0 → y ∈ cc.W) ∧
      (∀ y ∈ cc.Yh, Metric.ball y δ' ⊆ cc.Y₀) := by
  have hlI : lam ∈ Ioo (-l) l := lam_mem nh hl cs
  have hl1 : lam ≤ 1 := hl.2.le.trans nh.lam₁_le
  have hR := nh.R₀_pos
  have ht0 := nh.t₀_pos
  have hρ := nh.ρ₀_pos
  have hΩU : ∀ x ∈ Metric.ball (0 : E n) ρ₀, lam • x ∈ I.U := by
    intro x hx
    apply hU
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hl.1]
    have := mem_ball_zero_iff.mp hx
    nlinarith [norm_nonneg x, nh.ρ₀_le_rρ]
  have hΦs := phi_slice_smooth cs hlI nh.ρ₀_lt_r.le
  have hψs : ContDiffOn ℝ ∞ (fun z => Φ (z, lam) vert) (Metric.ball (0 : E n) ρ₀) :=
    (by fun_prop : ContDiff ℝ ∞ fun y : E n => y vert).comp_contDiffOn hΦs
  have hzs : ContDiffOn ℝ ∞ (fun z => collarTangential vert (Φ (z, lam)))
      (Metric.ball (0 : E n) ρ₀) := (collarTangential_smooth vert).comp_contDiffOn hΦs
  have hgs : ∀ (g : MetricField n), SmoothElliptic I.U g → ∀ i k,
      ContDiffOn ℝ ∞ (fun x : E n => g (lam • x) i k) (Metric.ball (0 : E n) ρ₀) := by
    intro g hg i k
    exact (hg.1 i k).comp (by fun_prop : ContDiff ℝ ∞ fun x : E n => lam • x).contDiffOn hΩU
  -- norms of points of the regions
  have hnormSS : ∀ {R T : ℝ} {y : E n}, y ∈ SS Φ vert lam ρ₀ R T → ‖y‖ ≤ 3 / 2 * (R + T) := by
    intro R T y hy
    obtain ⟨hyb, hyc⟩ := hy
    obtain ⟨hr1, hr2⟩ := cs.right_inv y (Metric.ball_subset_ball nh.ρ₀_lt_r.le hyb) lam hlI
    have := cs.norm_Ψ_le hlI hr1
    rw [hr2] at this
    have := (norm_le_box vert (Φ (y, lam))).trans (add_le_add hyc.1 hyc.2)
    linarith [cs.norm_Ψ_le hlI hr1]
  have hS0 : IsCompact (SS Φ vert lam ρ₀ R₀ (3 * t₀)) :=
    SS_compact cs nh hl (by linarith [nh.R₀_le₁, nh.t₀_le, cs.r₁_pos])
      (by linarith [nh.R₀_le, nh.t₀_le])
  have hSf : IsCompact (SS Φ vert lam ρ₀ (15 * R₀ / 16) (11 * t₀ / 4)) :=
    SS_compact cs nh hl (by linarith [nh.R₀_le₁, nh.t₀_le, cs.r₁_pos])
      (by linarith [nh.R₀_le, nh.t₀_le])
  have hS1 : IsCompact (SS Φ vert lam ρ₀ (3 * R₀ / 4) (9 * t₀ / 4)) :=
    SS_compact cs nh hl (by linarith [nh.R₀_le₁, nh.t₀_le, cs.r₁_pos])
      (by linarith [nh.R₀_le, nh.t₀_le])
  have hSh : IsCompact (SS Φ vert lam ρ₀ (R₀ / 2) (3 * t₀ / 2)) :=
    SS_compact cs nh hl (by linarith [nh.R₀_le₁, nh.t₀_le, cs.r₁_pos])
      (by linarith [nh.R₀_le, nh.t₀_le])
  let Y₀ : Set (E n) := {x | x ∈ Metric.ball (0 : E n) ρ₀ ∧ Φ (x, lam) ∈ bo vert (3 * R₀ / 4) (9 * t₀ / 4)}
  have hY₀sub : Y₀ ⊆ SS Φ vert lam ρ₀ (3 * R₀ / 4) (9 * t₀ / 4) :=
    fun x hx => ⟨hx.1, bo_sub_bc hx.2⟩
  have hclY₀ : closure Y₀ ⊆ SS Φ vert lam ρ₀ (3 * R₀ / 4) (9 * t₀ / 4) :=
    closure_minimal hY₀sub hS1.isClosed
  let Uo : Set (E n) := {x | x ∈ Metric.ball (0 : E n) ρ₀ ∧ Φ (x, lam) ∈ bo vert R₀ (3 * t₀)}
  have hUo : IsOpen Uo := isOpen_SO cs nh hl R₀ (3 * t₀)
  have hUoY : Uo ⊆ SS Φ vert lam ρ₀ R₀ (3 * t₀) := fun x hx => ⟨hx.1, bo_sub_bc hx.2⟩
  have hSUo : ∀ {R T : ℝ}, R < R₀ → T < 3 * t₀ → SS Φ vert lam ρ₀ R T ⊆ Uo := by
    intro R T hR' hT' x hx
    exact ⟨hx.1, lt_of_le_of_lt hx.2.1 hR', lt_of_le_of_lt hx.2.2 hT'⟩
  let N : Set (E n) := {x | x ∈ Metric.ball (0 : E n) ρ₀ ∧ Φ (x, lam) ∈ bo vert (7 * R₀ / 8) (5 * t₀ / 2)}
  have hN : IsOpen N := isOpen_SO cs nh hl _ _
  -- Lipschitz bounds
  have hLψ := lip_of_bound (fun z => Φ (z, lam) vert) hψs (fun x hx => hBψ 1 x hx)
  have hLz := lip_of_bound (fun z => collarTangential vert (Φ (z, lam))) hzs
    (fun x hx => hBz 1 x hx)
  have hL0 : 0 ≤ K 1 := by
    have := hBψ 1 0 (Metric.mem_ball_self hρ)
    exact (norm_nonneg _).trans this
  have hyb' : yb vert t₀ ∈ Metric.ball (0 : E n) r₁ := by
    rw [mem_ball_zero_iff]
    have : ‖yb vert t₀‖ = 2 * t₀ := by simp [yb, norm_smul, norm_axis]; positivity
    rw [this]; linarith [nh.R₀_le₁, nh.t₀_le, cs.r₁_pos]
  have hbΦ : Φ (Ψ (yb vert t₀, lam), lam) = yb vert t₀ := cs.left_inv _ hyb' lam hlI
  have hbn : Ψ (yb vert t₀, lam) ∈ Metric.ball (0 : E n) ρ₀ := by
    have := cs.norm_Ψ_le hlI hyb'
    have h2 : ‖yb vert t₀‖ = 2 * t₀ := by simp [yb, norm_smul, norm_axis]; positivity
    rw [mem_ball_zero_iff]; linarith [nh.R₀_le, nh.t₀_le]
  have hthick : ∀ {y x : E n}, ‖y‖ ≤ 3 * R₀ → dist x y < δ' → x ∈ Metric.ball (0 : E n) ρ₀ := by
    intro y x hy hd
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' x y
    rw [dist_eq_norm] at hd
    linarith [nh.R₀_le, nh.t₀_le, hδt]
  have hW : IsOpen {x : E n | x ∈ Metric.ball (0 : E n) ρ₀ ∧ lam • x ∈ I.W} := by
    have h1 : IsOpen (I.W) := I.U.isOpen.inter (isOpen_lt I.smooth.continuous continuous_const)
    exact Metric.isOpen_ball.inter (h1.preimage (by fun_prop : Continuous fun x : E n => lam • x))
  have hY₀conn : IsConnected Y₀ := by
    have himg := cs.image_box hlI nh.ρ₀_lt_r.le
      (B := bo vert (3 * R₀ / 4) (9 * t₀ / 4))
      (fun y hy => by
        rw [mem_ball_zero_iff]
        have := (norm_le_box vert y).trans (add_le_add hy.1.le hy.2.le)
        linarith [nh.R₀_le₁, nh.t₀_le, cs.r₁_pos])
      (fun y hy => by
        have := (norm_le_box vert y).trans (add_le_add hy.1.le hy.2.le)
        linarith [nh.R₀_le, nh.t₀_le])
    have hconn : IsConnected (bo vert (3 * R₀ / 4) (9 * t₀ / 4)) :=
      ⟨⟨0, zero_mem_bo vert (by linarith) (by linarith)⟩, (convex_bo vert _ _).isPreconnected⟩
    have := hconn.image (fun y => Ψ (y, lam))
      ((psi_slice_cont cs hlI le_rfl).mono (fun y hy => by
        rw [mem_ball_zero_iff]
        have := (norm_le_box vert y).trans (add_le_add hy.1.le hy.2.le)
        linarith [nh.R₀_le₁, nh.t₀_le, cs.r₁_pos]))
    rw [← himg] at this
    exact this
  let cc : Core n :=
    { Ω := ⟨Metric.ball (0 : E n) ρ₀, Metric.isOpen_ball⟩
      gm := gmF g₁ g₂ lam
      vert := vert
      ε := ε
      W := {x | x ∈ Metric.ball (0 : E n) ρ₀ ∧ lam • x ∈ I.W}
      Ωc := ⟨Metric.ball (0 : E n) ρ₀, Metric.isOpen_ball⟩
      ψ := fun z => Φ (z, lam) vert
      zp := fun z => collarTangential vert (Φ (z, lam))
      t₀ := t₀
      R₀ := R₀
      cstar := c
      Y := SS Φ vert lam ρ₀ R₀ (3 * t₀)
      Yh := SS Φ vert lam ρ₀ (R₀ / 2) (3 * t₀ / 2)
      Y₀ := Y₀
      χ := chiF F Φ lam ρ₀
      ε_pos := hε
      gm_smooth := fun j i k => by
        fin_cases j
        · exact hgs g₁ hg₁ i k
        · exact hgs g₂ hg₂ i k
      gm_posDef := fun j x hx => by
        fin_cases j
        · exact hg₁.2 _ (hΩU x hx)
        · exact hg₂.2 _ (hΩU x hx)
      W_open := hW
      W_sub := fun x hx => hx.1
      Ωc_sub := fun x hx => hx
      ψ_smooth := hψs
      zp_smooth := hzs
      eikonal := fun x hx => (cs.geom x (Metric.ball_subset_ball nh.ρ₀_lt_r.le hx) lam hlI).2.1
      convex := fun x hx => (cs.geom x (Metric.ball_subset_ball nh.ρ₀_lt_r.le hx) lam hlI).2.2
      cstar_pos := hc
      t₀_pos := ht0
      t₀_small := by linarith [nh.t₀_small]
      R₀_pos := hR
      Y_def := rfl
      Yh_def := rfl
      Y_compact := hS0
      zero_mem := by
        refine ⟨Metric.mem_ball_self hρ, ?_⟩
        rw [Φ_zero cs hlI]
        simp only [bc, collarTangential, mem_ofPred_eq]
        simp
        constructor <;> linarith
      outer := by
        rintro x ⟨⟨hxb, hxy⟩, hxn⟩
        have hnot : Φ (x, lam) ∉ bc vert (R₀ / 2) (3 * t₀ / 2) := fun h => hxn ⟨hxb, h⟩
        by_cases h : 3 * t₀ / 2 < Φ (x, lam) vert
        · right
          show t₀ / 2 < Φ (x, lam) vert - t₀
          linarith
        · left
          refine ⟨hxb, ?_⟩
          have := outer_y cs nh hU hq hl hxy hnot (not_lt.mp h)
          rwa [(cs.right_inv x (Metric.ball_subset_ball nh.ρ₀_lt_r.le hxb) lam hlI).2] at this
      Y₀_open := isOpen_SO cs nh hl _ _
      Y₀_conn := hY₀conn
      Yh_sub := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2.1 (by linarith),
        lt_of_le_of_lt hx.2.2 (by linarith)⟩
      Y₀_sub := by
        refine hclY₀.trans ?_
        refine (hSUo (by linarith) (by linarith)).trans ?_
        exact interior_maximal hUoY hUo
      χ_smooth := chiF_smooth cs hlI nh.ρ₀_lt_r.le hF hF4 hSf
      χ_supp := by
        refine (chiF_tsupport hF4 hSf).trans ?_
        refine (hSUo (by linarith) (by linarith)).trans ?_
        exact interior_maximal hUoY hUo
      χ_range := chiF_range hF2
      χ_one := ⟨N, hN, hclY₀.trans (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2.1 (by linarith),
          lt_of_le_of_lt hx.2.2 (by linarith)⟩), fun x hx => chiF_one hF3 ⟨hx.1, bo_sub_bc hx.2⟩⟩ }
  refine ⟨cc, ⟨rfl, fun x hx => ⟨hΩU x hx, rfl, rfl⟩, rfl⟩, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine ⟨hBg, hBe, hBψ, hBz, hBχ, ?_, hK0.2.1, hK0.2.2.1, hK0.2.2.2.1, hK0.2.2.2.2⟩
    exact Metric.ball_subset_ball hK0.1.le
  · have hKδ : ∀ {x y : E n}, dist x y < δ' → K 1 * ‖x - y‖ ≤ t₀ / 16 := by
      intro x y hd
      rw [dist_eq_norm] at hd
      nlinarith [mul_le_mul_of_nonneg_left hd.le hL0, norm_nonneg (x - y)]
    have htop := core_box_topology cs nh hl
    refine ⟨⟨?_, ?_, ?_, ?_⟩, htop.1, htop.2, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.mp hx
      exact hthick (y := y) (by have := hnormSS hy; linarith [nh.t₀_le]) hd
    · intro x hx
      obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.mp hx
      have hxb := hthick (y := y) (by have := hnormSS hy; linarith [nh.t₀_le]) hd
      have h1 := hLψ x hxb y hy.1
      have h2 := hKδ hd
      rw [Real.norm_eq_abs] at h1
      have h3 := abs_le.mp h1
      have h4 := abs_le.mp hy.2.2
      show |Φ (x, lam) vert - t₀| < 1 / 16
      rw [abs_lt]; constructor <;> linarith [nh.t₀_small]
    · intro x hx
      obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.mp hx
      have hy' := hY₀sub hy
      have hxb := hthick (y := y) (by have := hnormSS hy'; linarith [nh.t₀_le]) hd
      have h1 := hLψ x hxb y hy.1
      have h1' := hLz x hxb y hy.1
      have h2 := hKδ hd
      rw [Real.norm_eq_abs] at h1
      have h3 := abs_le.mp h1
      have h4 := hy.2
      have h5 := norm_le_norm_add_norm_sub' (collarTangential vert (Φ (x, lam)))
        (collarTangential vert (Φ (y, lam)))
      show chiF F Φ lam ρ₀ x = 1
      refine chiF_one hF3 ⟨hxb, ?_, ?_⟩
      · show ‖collarTangential vert (Φ (x, lam))‖ ≤ 7 * R₀ / 8
        linarith [h4.1, nh.t₀_le]
      · show |Φ (x, lam) vert| ≤ 5 * t₀ / 2
        have := abs_lt.mp h4.2
        rw [abs_le]; constructor <;> linarith [nh.t₀_pos]
    · refine ⟨Ψ (yb vert t₀, lam), δ', hδ, ?_, ?_⟩
      · intro x hx
        rw [Metric.mem_ball] at hx
        have hxW := ball_b cs nh hU hq hl hδt (x := x) (by rw [← dist_eq_norm]; linarith)
        refine ⟨⟨hxW.1, ?_⟩, hxW⟩
        have h1 := hLψ x hxW.1 _ hbn
        have h1' := hLz x hxW.1 _ hbn
        have h2 := hKδ hx
        rw [Real.norm_eq_abs] at h1
        have h3 := abs_le.mp h1
        rw [hbΦ] at h1 h1'
        obtain ⟨hz0, hv0⟩ := yb_mem vert ht0
        simp only [hz0, hv0] at h1 h1'
        have h6 := norm_le_norm_add_norm_sub' (collarTangential vert (Φ (x, lam))) 0
        show ‖collarTangential vert (Φ (x, lam))‖ < 3 * R₀ / 4 ∧ |Φ (x, lam) vert| < 9 * t₀ / 4
        simp at h6
        have h7 := abs_le.mp h1
        constructor
        · rw [sub_zero] at h1'
          nlinarith [nh.t₀_le]
        · rw [abs_lt]; constructor <;> nlinarith
      · intro x hx
        obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.mp hx
        rw [Metric.mem_ball] at hz
        have hh := ball_b cs nh hU hq hl hδt (x := x) (by
          rw [← dist_eq_norm]
          exact lt_of_le_of_lt (dist_triangle x z _) (by linarith))
        exact hh

    · change Φ (0,lam) vert = 0
      rw [Φ_zero cs hlI]
      rfl
    · intro x hx hneg
      exact ⟨hx.1, core_negative_depth_exterior cs nh hU hq hl hx hneg⟩
    · intro y hy x hx
      have hd := Metric.mem_ball.mp hx
      have hyn : ‖y‖ ≤ 3 * R₀ := by linarith [hnormSS hy, nh.t₀_le]
      have hxb := hthick hyn hd
      have hψ' := hLψ x hxb y hy.1
      rw [Real.norm_eq_abs] at hψ'
      have hψ := abs_le.mp hψ'
      have hz := hLz x hxb y hy.1
      have hθ := hKδ hd
      have habs := abs_le.mp hy.2.2
      have htan := norm_le_norm_add_norm_sub' (collarTangential vert (Φ (x,lam)))
        (collarTangential vert (Φ (y,lam)))
      refine ⟨hxb, ?_, ?_⟩
      · linarith [hy.2.1, nh.t₀_le, nh.R₀_pos]
      · change |Φ (x,lam) vert| < 9 * t₀ / 4
        rw [abs_lt]
        constructor <;> linarith

theorem core_at_lam (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (cs : ChartSpec I g₁ ε δ c vert Ψ Φ r r₁ l)
    (nh : NumHyp r r₁ l rρ Cρ a δ ρ₀ R₀ t₀ lam₁)
    (hU : Metric.closedBall (0 : E n) rρ ⊆ I.U)
    (hq : ∀ z : E n, ‖z‖ ≤ rρ → |I.ρ z - a * z vert| ≤ Cρ * ‖z‖ ^ 2)
    (hε : 0 < ε) (hc : 0 < c) {lam : ℝ} (hl : lam ∈ Ioo 0 lam₁)
    {F : E n → ℝ} (hF : ContDiff ℝ ∞ F) (hF2 : ∀ y, F y ∈ Icc (0 : ℝ) 1)
    (hF3 : ∀ y ∈ bc vert (7 * R₀ / 8) (5 * t₀ / 2), F y = 1)
    (hF4 : ∀ y, y ∉ bc vert (15 * R₀ / 16) (11 * t₀ / 4) → F y = 0)
    {K : ℕ → ℝ} {δ' : ℝ}
    (hBg : ∀ k j i l', ∀ x ∈ Metric.ball (0 : E n) ρ₀,
      ‖iteratedFDeriv ℝ k (fun z => gmF g₁ g₂ lam j z i l') x‖ ≤ K k)
    (hBe : ∀ j, ∀ x ∈ Metric.ball (0 : E n) ρ₀, ∀ v : E n,
      (K 0)⁻¹ * ‖v‖ ^ 2 ≤ gIn (gmF g₁ g₂ lam j) x v v)
    (hBψ : ∀ k, ∀ x ∈ Metric.ball (0 : E n) ρ₀,
      ‖iteratedFDeriv ℝ k (fun z => Φ (z, lam) vert) x‖ ≤ K k)
    (hBz : ∀ k, ∀ x ∈ Metric.ball (0 : E n) ρ₀,
      ‖iteratedFDeriv ℝ k (fun z => collarTangential vert (Φ (z, lam))) x‖ ≤ K k)
    (hBχ : ∀ k x, ‖iteratedFDeriv ℝ k (chiF F Φ lam ρ₀) x‖ ≤ K k)
    (hK0 : ρ₀ < K 0 ∧ ε ≤ K 0 ∧ (K 0)⁻¹ ≤ c ∧ (K 0)⁻¹ ≤ t₀ ∧ (K 0)⁻¹ ≤ R₀)
    (hδ : 0 < δ') (hδK : δ' * K 1 < t₀ / 16) (hδt : δ' ≤ t₀ / 4) :
    ∃ cc : Core n, cc.Of I g₁ g₂ ρ₀ lam ∧ cc.vert = vert ∧ cc.ε = ε ∧ cc.t₀ = t₀ ∧
      cc.R₀ = R₀ ∧ cc.Bd K ∧ cc.Marg δ' := by
  obtain ⟨c, ho, hv, he, ht, hR, hb, hm, _⟩ :=
    core_at_lam_with_std hg₁ hg₂ cs nh hU hq hε hc hl hF hF2 hF3 hF4
      hBg hBe hBψ hBz hBχ hK0 hδ hδK hδt
  exact ⟨c, ho, hv, he, ht, hR, hb, hm⟩

end atlam

section unifs
variable {n : ℕ} {I : Interface n}

theorem unif_gm {g : MetricField n} (hg : SmoothElliptic I.U g) {rρ ρ₀ lam₁ : ℝ}
    (hU : Metric.closedBall (0 : E n) rρ ⊆ I.U) (hρ : ρ₀ ≤ rρ) (hl1 : lam₁ ≤ 1) (i l' : Fin n)
    (k : ℕ) :
    ∃ C, ∀ x : E n, ∀ lam : ℝ, ‖x‖ ≤ ρ₀ → lam ∈ Icc (0 : ℝ) lam₁ →
      ‖iteratedFDeriv ℝ k (fun z => g (lam • z) i l') x‖ ≤ C := by
  let O : Set (E n × ℝ) := {p | p.2 • p.1 ∈ I.U}
  have hO : IsOpen O := I.U.isOpen.preimage (by fun_prop)
  have hG : ContDiffOn ℝ ∞ (fun p : E n × ℝ => g (p.2 • p.1) i l') O :=
    (hg.1 i l').comp (by fun_prop : ContDiff ℝ ∞ fun p : E n × ℝ => p.2 • p.1).contDiffOn
      (fun p hp => hp)
  refine unif_bound (fun p : E n × ℝ => g (p.2 • p.1) i l') hO hG (ρ' := ρ₀) (L := lam₁) ?_ k
  rintro ⟨x, lam⟩ ⟨hx, hl⟩
  apply hU
  rw [mem_closedBall_zero_iff] at hx ⊢
  show ‖lam • x‖ ≤ rρ
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl.1]
  nlinarith [norm_nonneg x, hl.2, hl.1]

theorem chiF_bound {Φ : E n × ℝ → E n} {vert : Fin n} {F : E n → ℝ} {lam ρ₀ R2 T2 : ℝ}
    (hF4 : ∀ y, y ∉ bc vert R2 T2 → F y = 0) (hcomp : IsCompact (SS Φ vert lam ρ₀ R2 T2))
    {k : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ Metric.ball (0 : E n) ρ₀, ‖iteratedFDeriv ℝ k (fun z => F (Φ (z, lam))) x‖ ≤ C)
    (x : E n) : ‖iteratedFDeriv ℝ k (chiF F Φ lam ρ₀) x‖ ≤ C := by
  by_cases hx : x ∈ Metric.ball (0 : E n) ρ₀
  · have : chiF F Φ lam ρ₀ =ᶠ[𝓝 x] fun z => F (Φ (z, lam)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
      simp [chiF, hz]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ this k).eq_of_nhds]
    exact hC x hx
  · have hxS : x ∉ SS Φ vert lam ρ₀ R2 T2 := fun h => hx h.1
    have hn : (SS Φ vert lam ρ₀ R2 T2)ᶜ ∈ 𝓝 x := hcomp.isClosed.isOpen_compl.mem_nhds hxS
    have : chiF F Φ lam ρ₀ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hn] with z hz
      exact chiF_eq_zero hF4 hz
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ this k).eq_of_nhds]
    have : iteratedFDeriv ℝ k (fun _ : E n => (0 : ℝ)) x = 0 := by
      simp
    rw [this]; simpa using hC0

end unifs

variable {n : ℕ}

/-- The output of the core group, for the parameters
`ρ₀ (chart radius), ε, t₀, R₀, lam₁, δ (margin), K`. -/
def CoreSpec (hn : 2 ≤ n) (I : Interface n) (g₁ g₂ : MetricField n)
    (ρ₀ ε t₀ R₀ lam₁ δ : ℝ) (K : ℕ → ℝ) : Prop :=
  0 < ρ₀ ∧ 0 < lam₁ ∧ 0 < K 0 ∧ 0 < δ ∧ ∀ lam ∈ Ioo (0 : ℝ) lam₁, ∃ c : Core n,
    c.Of I g₁ g₂ ρ₀ lam ∧ c.vert = ⟨n - 1, by omega⟩ ∧ c.ε = ε ∧ c.t₀ = t₀ ∧ c.R₀ = R₀ ∧
    c.Bd K ∧ c.Marg δ

def CoreStdSpec (hn : 2 ≤ n) (I : Interface n) (g₁ g₂ : MetricField n)
    (ρ₀ ε t₀ R₀ lam₁ δ : ℝ) (K : ℕ → ℝ) : Prop :=
  0 < ρ₀ ∧ 0 < lam₁ ∧ 0 < K 0 ∧ 0 < δ ∧ ∀ lam ∈ Ioo (0 : ℝ) lam₁, ∃ c : Core n,
    c.Of I g₁ g₂ ρ₀ lam ∧ c.vert = ⟨n - 1, by omega⟩ ∧ c.ε = ε ∧ c.t₀ = t₀ ∧ c.R₀ = R₀ ∧
    c.Bd K ∧ c.Marg δ ∧ IsConnected (interior c.Y) ∧ volume (frontier c.Y) = 0 ∧
    c.ψ 0 = 0 ∧ (∀ y ∈ c.Y, c.ψ y < 0 → y ∈ c.W) ∧
    (∀ y ∈ c.Yh, Metric.ball y δ ⊆ c.Y₀)

/-- (G2) The heart of D1: dilation, convexification, `ψ` (eikonal and convexity, uniform in the
dilation, by characteristics for the normal exponential map of the supporting surface `x^n =
-δ₀|x'|²`), collar coordinates `z'`, and the sets `Y, ½Y, Y₀`, `χ`, with uniform `K` and margin
`δ`. -/
theorem core_exists_with_std (hn : 2 ≤ n) (I : Interface n) (g₁ g₂ : MetricField n)
    (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (h0 : g₁ 0 = 1 ∧ g₂ 0 = 1)
    (htan : ∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩) :
    ∃ (ρ₀ ε t₀ R₀ lam₁ δ : ℝ) (K : ℕ → ℝ), CoreStdSpec hn I g₁ g₂ ρ₀ ε t₀ R₀ lam₁ δ K := by
  obtain ⟨a, ha, htan'⟩ := htan
  let vert : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨Ψ, Φ, r, r₁, l, cs⟩ := chart_exists hg₁ h0.1 (show 2 * (1 : ℝ) < 4 by norm_num) vert
  have hc : (0 : ℝ) < (4 - 2 * 1) / 2 := by norm_num
  obtain ⟨rρ, hrρ, Cρ, hCρ, hU, hq⟩ := rho_quad I vert a htan'
  -- the radii
  set ρ₀ : ℝ := min r rρ / 2 with hρ₀
  have hρ₀pos : 0 < ρ₀ := by have := cs.r_pos; positivity
  set R₀ : ℝ := min (ρ₀ / 8) (r₁ / 4) with hR₀
  have hR₀pos : 0 < R₀ := by have := cs.r₁_pos; positivity
  set t₀ : ℝ := min (min (R₀ / 3) (1 * R₀ ^ 2 / 36)) (1 / 128) with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  set lam₁ : ℝ := min (min (l / 2) 1) (min (a * 1 / (72 * Cρ)) (a * t₀ / (12 * Cρ * R₀ ^ 2)))
    with hlam₁
  have hlam₁pos : 0 < lam₁ := by have := cs.l_pos; positivity
  have nh : NumHyp r r₁ l rρ Cρ a 1 ρ₀ R₀ t₀ lam₁ := by
    refine ⟨hρ₀pos, ?_, ?_, hR₀pos, min_le_left _ _, ?_, ht₀pos, ?_, ?_, ?_, hlam₁pos, ?_, ?_, ?_,
      ?_, hCρ, ha, one_pos⟩
    · have := cs.r_pos; have := min_le_left r rρ; rw [hρ₀]; linarith
    · rw [hρ₀]; have := min_le_right r rρ; have := cs.r_pos; have := hrρ; linarith
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
    · have h1 : lam₁ ≤ l / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have := cs.l_pos; linarith
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · have h1 : lam₁ ≤ a * 1 / (72 * Cρ) := (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    · have h1 : lam₁ ≤ a * t₀ / (12 * Cρ * R₀ ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
  have hl1 : lam₁ ≤ 1 := nh.lam₁_le
  obtain ⟨F, hF, hF2, hF3, hF4⟩ := exists_bump_box vert (R1 := 7 * R₀ / 8) (R2 := 15 * R₀ / 16)
    (T1 := 5 * t₀ / 2) (T2 := 11 * t₀ / 4) (by positivity) (by linarith) (by positivity)
    (by linarith)
  obtain ⟨m₁, hm₁, hel₁⟩ := elliptic_unif hg₁ hU
  obtain ⟨m₂, hm₂, hel₂⟩ := elliptic_unif hg₂ hU
  have hmpos : 0 < min m₁ m₂ := lt_min hm₁ hm₂
  have hBgex : ∀ (j : Fin 2) (i l' : Fin n) (k : ℕ), ∃ C, ∀ x : E n, ∀ lam : ℝ, ‖x‖ ≤ ρ₀ →
      lam ∈ Icc (0 : ℝ) lam₁ →
      ‖iteratedFDeriv ℝ k (fun z => gmF g₁ g₂ lam j z i l') x‖ ≤ C := by
    intro j i l' k
    fin_cases j
    · exact unif_gm hg₁ hU nh.ρ₀_le_rρ hl1 i l' k
    · exact unif_gm hg₂ hU nh.ρ₀_le_rρ hl1 i l' k
  choose Cg hCg using hBgex
  let O2 : Set (E n × ℝ) := Metric.ball (0 : E n) r ×ˢ Ioo (-l) l
  have hO2 : IsOpen O2 := Metric.isOpen_ball.prod isOpen_Ioo
  have hsub2 : Metric.closedBall (0 : E n) ρ₀ ×ˢ Icc (0 : ℝ) lam₁ ⊆ O2 := by
    rintro ⟨x, lam⟩ ⟨hx, hl⟩
    refine ⟨?_, ⟨by linarith [hl.1, cs.l_pos], by linarith [hl.2, nh.lam₁_lt_l]⟩⟩
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.mp hx
    linarith [nh.ρ₀_lt_r]
  have hGψ : ContDiffOn ℝ ∞ (fun p : E n × ℝ => Φ p vert) O2 :=
    (by fun_prop : ContDiff ℝ ∞ fun y : E n => y vert).comp_contDiffOn cs.Φ_smooth
  have hGz : ContDiffOn ℝ ∞ (fun p : E n × ℝ => collarTangential vert (Φ p)) O2 :=
    (collarTangential_smooth vert).comp_contDiffOn cs.Φ_smooth
  have hGχ : ContDiffOn ℝ ∞ (fun p : E n × ℝ => F (Φ p)) O2 := hF.comp_contDiffOn cs.Φ_smooth
  choose Cψ hCψ using fun k => unif_bound (fun p : E n × ℝ => Φ p vert) hO2 hGψ hsub2 k
  choose Cz hCz using fun k => unif_bound (fun p : E n × ℝ => collarTangential vert (Φ p)) hO2 hGz
    hsub2 k
  choose Cχ hCχ using fun k => unif_bound (fun p : E n × ℝ => F (Φ p)) hO2 hGχ hsub2 k
  let M : ℝ := 1 + ρ₀ + 4 + 1 / ((4 - 2 * 1) / 2) + 1 / t₀ + 1 / R₀ + 1 / min m₁ m₂
  have hMpos : 0 < M := by positivity
  let K : ℕ → ℝ := fun k => M + (∑ j : Fin 2, ∑ i : Fin n, ∑ l' : Fin n, |Cg j i l' k|) +
    |Cψ k| + |Cz k| + |Cχ k|
  have hS1 : ∀ k, 0 ≤ ∑ j : Fin 2, ∑ i : Fin n, ∑ l' : Fin n, |Cg j i l' k| := fun k =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l' _ =>
      abs_nonneg _
  have hKnn : ∀ k, 0 ≤ K k := fun k => by
    have := hS1 k
    positivity
  have hKg : ∀ k j i l', Cg j i l' k ≤ K k := by
    intro k j i l'
    have h1 : |Cg j i l' k| ≤ ∑ l'' : Fin n, |Cg j i l'' k| :=
      Finset.single_le_sum (f := fun l'' => |Cg j i l'' k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l')
    have h2 : ∑ l'' : Fin n, |Cg j i l'' k| ≤ ∑ i' : Fin n, ∑ l'' : Fin n, |Cg j i' l'' k| :=
      Finset.single_le_sum (f := fun i' => ∑ l'' : Fin n, |Cg j i' l'' k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : ∑ i' : Fin n, ∑ l'' : Fin n, |Cg j i' l'' k| ≤
        ∑ j' : Fin 2, ∑ i' : Fin n, ∑ l'' : Fin n, |Cg j' i' l'' k| :=
      Finset.single_le_sum (f := fun j' => ∑ i' : Fin n, ∑ l'' : Fin n, |Cg j' i' l'' k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have := le_abs_self (Cg j i l' k)
    have := abs_nonneg (Cψ k); have := abs_nonneg (Cz k); have := abs_nonneg (Cχ k)
    show Cg j i l' k ≤ M + _ + _ + _ + _
    linarith
  have hKψ : ∀ k, Cψ k ≤ K k := fun k => by
    have := le_abs_self (Cψ k); have := hS1 k
    have := abs_nonneg (Cz k); have := abs_nonneg (Cχ k)
    show Cψ k ≤ M + _ + _ + _ + _
    linarith
  have hKz : ∀ k, Cz k ≤ K k := fun k => by
    have := le_abs_self (Cz k); have := hS1 k
    have := abs_nonneg (Cψ k); have := abs_nonneg (Cχ k)
    show Cz k ≤ M + _ + _ + _ + _
    linarith
  have hKχ : ∀ k, Cχ k ≤ K k := fun k => by
    have := le_abs_self (Cχ k); have := hS1 k
    have := abs_nonneg (Cψ k); have := abs_nonneg (Cz k)
    show Cχ k ≤ M + _ + _ + _ + _
    linarith
  have hKM : M ≤ K 0 := by
    have := hS1 0
    have := abs_nonneg (Cψ 0); have := abs_nonneg (Cz 0); have := abs_nonneg (Cχ 0)
    show M ≤ M + _ + _ + _ + _
    linarith
  have hinv : ∀ q : ℝ, 0 < q → 1 / q ≤ K 0 → (K 0)⁻¹ ≤ q := fun q hq' h => by
    have := inv_anti₀ (by positivity : 0 < 1 / q) h
    simpa using this
  have hM : M = 1 + ρ₀ + 4 + 1 / ((4 - 2 * 1) / 2) + 1 / t₀ + 1 / R₀ + 1 / min m₁ m₂ := rfl
  have p1 : 0 < 1 / ((4 - 2 * (1 : ℝ)) / 2) := by positivity
  have p2 : 0 < 1 / t₀ := by positivity
  have p3 : 0 < 1 / R₀ := by positivity
  have p4 : 0 < 1 / min m₁ m₂ := by positivity
  have hK0 : ρ₀ < K 0 ∧ 4 ≤ K 0 ∧ (K 0)⁻¹ ≤ (4 - 2 * 1) / 2 ∧ (K 0)⁻¹ ≤ t₀ ∧ (K 0)⁻¹ ≤ R₀ := by
    refine ⟨?_, ?_, hinv _ hc (by linarith), hinv _ ht₀pos (by linarith),
      hinv _ hR₀pos (by linarith)⟩
    · linarith
    · linarith
  have hK1 : 0 ≤ K 1 := hKnn 1
  set δ' : ℝ := t₀ / (16 * (K 1 + 1)) with hδ'
  have hδ'pos : 0 < δ' := by positivity
  have hδt : δ' ≤ t₀ / 4 := by
    rw [hδ']
    exact div_le_div_of_nonneg_left ht₀pos.le (by norm_num) (by linarith)
  have hδK : δ' * K 1 < t₀ / 16 := by
    rw [hδ', div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨ρ₀, 4, t₀, R₀, lam₁, δ', K, hρ₀pos, hlam₁pos, by have := hKnn 0; linarith [hK0.2.1],
    hδ'pos, fun lam hl => ?_⟩
  have hlI : lam ∈ Ioo (-l) l := lam_mem nh hl cs
  have hlIcc : lam ∈ Icc (0 : ℝ) lam₁ := ⟨hl.1.le, hl.2.le⟩
  have hlr : lam ≤ 1 := hl.2.le.trans hl1
  have hSf : IsCompact (SS Φ vert lam ρ₀ (15 * R₀ / 16) (11 * t₀ / 4)) :=
    SS_compact cs nh hl (by linarith [nh.R₀_le₁, nh.t₀_le, cs.r₁_pos])
      (by linarith [nh.R₀_le, nh.t₀_le])
  refine core_at_lam_with_std hg₁ hg₂ cs nh hU hq (by norm_num) hc hl hF hF2 hF3 hF4 (K := K) (δ' := δ')
    ?_ ?_ ?_ ?_ ?_ hK0 hδ'pos hδK hδt
  · intro k j i l' x hx
    exact (hCg j i l' k x lam (mem_ball_zero_iff.mp hx).le hlIcc).trans (hKg k j i l')
  · intro j x hx v
    have hxn := (mem_ball_zero_iff.mp hx)
    have hmem : lam • x ∈ Metric.closedBall (0 : E n) rρ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hl.1]
      nlinarith [norm_nonneg x, nh.ρ₀_le_rρ]
    have hKm : (K 0)⁻¹ ≤ min m₁ m₂ := hinv _ hmpos (by linarith [hKM, hM, p1, p2, p3, p4, hρ₀pos])
    have hv := sq_nonneg ‖v‖
    fin_cases j
    · exact (mul_le_mul_of_nonneg_right (hKm.trans (min_le_left _ _)) hv).trans
        (hel₁ (lam • x) hmem v)
    · exact (mul_le_mul_of_nonneg_right (hKm.trans (min_le_right _ _)) hv).trans
        (hel₂ (lam • x) hmem v)
  · intro k x hx
    exact (hCψ k x lam (mem_ball_zero_iff.mp hx).le hlIcc).trans (hKψ k)
  · intro k x hx
    exact (hCz k x lam (mem_ball_zero_iff.mp hx).le hlIcc).trans (hKz k)
  · intro k x
    exact chiF_bound hF4 hSf (hKnn k) (fun y hy =>
      (hCχ k y lam (mem_ball_zero_iff.mp hy).le hlIcc).trans (hKχ k)) x

theorem core_exists (hn : 2 ≤ n) (I : Interface n) (g₁ g₂ : MetricField n)
    (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (h0 : g₁ 0 = 1 ∧ g₂ 0 = 1)
    (htan : ∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩) :
    ∃ (ρ₀ ε t₀ R₀ lam₁ δ : ℝ) (K : ℕ → ℝ), CoreSpec hn I g₁ g₂ ρ₀ ε t₀ R₀ lam₁ δ K := by
  obtain ⟨ρ₀, ε, t₀, R₀, lam₁, δ, K, hρ, hl, hK, hδ, hc⟩ :=
    core_exists_with_std hn I g₁ g₂ hg₁ hg₂ h0 htan
  refine ⟨ρ₀, ε, t₀, R₀, lam₁, δ, K, hρ, hl, hK, hδ, fun lam hlam => ?_⟩
  obtain ⟨c, ho, hv, hε, ht, hR, hb, hm, _⟩ := hc lam hlam
  exact ⟨c, ho, hv, hε, ht, hR, hb, hm⟩

end LocalCalderon.Thm21.Geom.Construct
