module

public import Proof.LocalCalderon.Thm21Defs
import Mathlib
import Proof.LocalCalderon.PropGermWeights
import Proof.LocalCalderon.PropGermC4Bridge
import Proof.LocalCalderon.PropGermC2
import Proof.LocalCalderon.PropGermChart
import Proof.LocalCalderon.PropGermCyl
import Proof.LocalCalderon.PropGermJoint
import Proof.LocalCalderon.PropGermSeg
import Proof.LocalCalderon.Thm21Cross
import Proof.LocalCalderon.Thm21CrossOps
import Proof.LocalCalderon.InteriorH2Coords

/-! # Proposition 2.2: continuation of germs across a mixed-test hypersurface

Assembly (TeX 2543–2626): the weights of `PG.weights` give, in straightening charts, cylinders
whose cut-offs satisfy the interpolation inequalities (`PG.interp_x`, `PG.interp_y`); the cross
extension `crossExtension` produces the solution on the product of the inner cylinders, and the
product unique continuation theorem identifies it with the given solution on the positive side.
-/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21
open Set MeasureTheory Filter TopologicalSpace Metric
open scoped ContDiff Topology

variable {n : ℕ}

/-- C5. Proposition 2.2 (TeX 700–703, proof 2543–2626). -/
theorem prop_germ {L₁ L₂ : Op n} {U₁ U₂ : Opens (E n)} (h₁ : L₁.Admissible U₁)
    (h₂ : L₂.Admissible U₂) (g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ)
    (hg₁ : SmoothElliptic U₁ g₁) (hg₂ : SmoothElliptic U₂ g₂)
    (κ₁ κ₂ : E n → ℂ) (hpr₁ : ∀ x ∈ U₁, L₁.a x = κ₁ x • cplx (g₁ x)⁻¹)
    (hpr₂ : ∀ x ∈ U₂, L₂.a x = κ₂ x • cplx (g₂ x)⁻¹)
    (ρ : P n → ℝ) (hρ : ContDiff ℝ ∞ ρ) (p₀ : P n) (hp₀ : p₀ ∈ (U₁ : Set (E n)) ×ˢ (U₂ : Set (E n)))
    (hρ0 : ρ p₀ = 0) (htest : MixedTest g₁ g₂ ρ p₀) :
    ∀ N₀ ∈ 𝓝 p₀, ∃ N ∈ 𝓝 p₀, N ⊆ N₀ ∧ ∀ F : P n → ℂ,
      WeakJoint L₁.appT L₂.app (interior N₀ ∩ {p | 0 < ρ p}) F →
      ∃ F' : P n → ℂ, WeakJoint L₁.appT L₂.app (interior N) F' ∧
        F' =ᵐ[volume.restrict (interior N ∩ {p | 0 < ρ p})] F := by
  intro N₀ hN₀
  have hU₁o : IsOpen (U₁ : Set (E n)) := U₁.isOpen
  have hU₂o : IsOpen (U₂ : Set (E n)) := U₂.isOpen
  obtain ⟨hp₁, hp₂⟩ := hp₀
  obtain ⟨ψ₁, ψ₂, K, c, r, hψ₁, hψ₂, hψ₁0, hψ₂0, hd₁, hd₂, hK, hc, hr, hst₁, hst₂, hgap⟩ :=
    PG.weights hU₁o hU₂o hg₁ hg₂ hρ hp₁ hp₂ hρ0 htest
  obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, -⟩ := PG.mixedTest_iff.1 htest
  set x₀ := p₀.1 with hx₀
  set y₀ := p₀.2 with hy₀
  set lam₁ := fderiv ℝ ψ₁ x₀ with hlam₁
  set lam₂ := fderiv ℝ ψ₂ y₀ with hlam₂
  have hl₁ : lam₁ ≠ 0 := by
    intro h; apply hi₁; rw [← hd₁ i₁]; show lam₁ (axis i₁) = 0; rw [h]; rfl
  have hl₂ : lam₂ ≠ 0 := by
    intro h; apply hi₂; rw [← hd₂ i₂]; show lam₂ (axis i₂) = 0; rw [h]; rfl
  have hcomp : (fderiv ℝ ρ p₀).comp (ContinuousLinearMap.inr ℝ (E n) (E n)) = lam₂ := by
    rw [← IH.ofCoords_fderiv ((fderiv ℝ ρ p₀).comp (ContinuousLinearMap.inr ℝ (E n) (E n))),
      ← IH.ofCoords_fderiv lam₂]
    congr 1
    funext k
    exact (hd₂ k).symm
  obtain ⟨ν₁, hν₁⟩ := PG.exists_dir hl₁
  obtain ⟨ν₂, hν₂⟩ := PG.exists_dir hl₂
  -- the ambient radius
  have ev1 : ∀ᶠ q in 𝓝 p₀, 1 / 2 < fderiv ℝ ρ q ((0 : E n), ν₂) := by
    have hcont : Continuous fun q : P n => fderiv ℝ ρ q ((0 : E n), ν₂) :=
      (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
    have h1 : fderiv ℝ ρ p₀ ((0 : E n), ν₂) = 1 := by
      rw [← hν₂, ← hcomp]; rfl
    have : (1 : ℝ) / 2 < fderiv ℝ ρ p₀ ((0 : E n), ν₂) := by rw [h1]; norm_num
    exact hcont.continuousAt.eventually (lt_mem_nhds this)
  have ev2 : ∀ᶠ q in 𝓝 p₀, |ρ q| < 1 / K := by
    have : |ρ p₀| < 1 / K := by rw [hρ0, abs_zero]; positivity
    exact hρ.continuous.abs.continuousAt.eventually (gt_mem_nhds this)
  have ev3 : interior N₀ ∈ 𝓝 p₀ := interior_mem_nhds.2 hN₀
  have ev4 : (U₁ : Set (E n)) ×ˢ (U₂ : Set (E n)) ∈ 𝓝 p₀ :=
    (hU₁o.prod hU₂o).mem_nhds ⟨hp₁, hp₂⟩
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.1 (((ev1.and ev2).and ev3).and ev4)
  have hprod : ∀ z : P n, ‖z.1 - x₀‖ < r₁ → ‖z.2 - y₀‖ < r₁ → z ∈ ball p₀ r₁ := by
    intro z h1 h2
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨h1, h2⟩
  set r₀ := min r r₁ with hr₀def
  have hr₀ : 0 < r₀ := lt_min hr hr₁
  obtain ⟨rs₁, ε₁, Lψ₁, hrs₁, hrs₁r, hε₁, hLψ₁, hlow₁, hlip₁, hder₁, hconn₁⟩ :=
    PG.chart hψ₁ hψ₁0 ν₁ hν₁ hr₀
  obtain ⟨rs₂, ε₂, Lψ₂, hrs₂, hrs₂r, hε₂, hLψ₂, hlow₂, hlip₂, hder₂, hconn₂⟩ :=
    PG.chart hψ₂ hψ₂0 ν₂ hν₂ hr₀
  -- the constants
  set m := min (min rs₁ rs₂) (min ε₁ ε₂) with hmdef
  have hm : 0 < m := lt_min (lt_min hrs₁ hrs₂) (lt_min hε₁ hε₂)
  have hm₁ : m ≤ rs₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hm₂ : m ≤ rs₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hmε₁ : m ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hmε₂ : m ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hrs₁r₁ : rs₁ ≤ r₁ := hrs₁r.trans (min_le_right _ _)
  have hrs₂r₁ : rs₂ ≤ r₁ := hrs₂r.trans (min_le_right _ _)
  have hrs₁r' : rs₁ ≤ r := hrs₁r.trans (min_le_left _ _)
  have hrs₂r' : rs₂ ≤ r := hrs₂r.trans (min_le_left _ _)
  set Nν := ‖ν₁‖ + ‖ν₂‖ + 1 with hNν
  have hNν0 : 0 < Nν := by positivity
  set Lz := 1 + ‖lam₁‖ * ‖ν₁‖ + ‖lam₂‖ * ‖ν₂‖ with hLz
  have hLz0 : 0 < Lz := by positivity
  have hLz₁ : 1 + ‖lam₁‖ * ‖ν₁‖ ≤ Lz := by have := mul_nonneg (norm_nonneg lam₂) (norm_nonneg ν₂); linarith
  have hLz₂ : 1 + ‖lam₂‖ * ‖ν₂‖ ≤ Lz := by have := mul_nonneg (norm_nonneg lam₁) (norm_nonneg ν₁); linarith
  set L := Lψ₁ + Lψ₂ with hL
  have hL0 : 0 < L := by positivity
  set a := c / L ^ 2 with hadef
  have ha0 : 0 < a := by positivity
  have ha : a * L ^ 2 = c := div_mul_cancel₀ c (by positivity)
  obtain ⟨R, ℓ, δ, hR, hRm, hℓ, hℓN, haℓ, hℓz, hδ, hδdef, hδℓ⟩ := PG.params hm hNν0 ha0 hc hLz0
  have hℓν₁ : ℓ * ‖ν₁‖ ≤ m / 16 := by
    have := mul_le_mul_of_nonneg_left (show ‖ν₁‖ ≤ Nν by have := norm_nonneg ν₂; linarith) hℓ.le
    linarith
  have hℓν₂ : ℓ * ‖ν₂‖ ≤ m / 16 := by
    have := mul_le_mul_of_nonneg_left (show ‖ν₂‖ ≤ Nν by have := norm_nonneg ν₁; linarith) hℓ.le
    linarith
  set b := ℓ - 5 * δ with hb
  set tS := ℓ - 50 * δ with htS
  set tO := b - 2 * δ with htO
  have hb0 : 0 < b := by linarith
  have hbℓ : b ≤ ℓ := by linarith
  -- the cylinders and their cut-offs
  have hball₁ : ∀ x ∈ ball x₀ rs₁, x ∈ closedBall x₀ r := fun x hx =>
    ball_subset_closedBall (ball_subset_ball hrs₁r' hx)
  have hball₂ : ∀ y ∈ ball y₀ rs₂, y ∈ closedBall y₀ r := fun y hy =>
    ball_subset_closedBall (ball_subset_ball hrs₂r' hy)
  obtain ⟨χ₁, K₁, Sc₁, hcut₁⟩ := PG.cyl (g := g₁) hψ₁ hrs₁ hlow₁
    (fun x hx => hst₁ x (hball₁ x hx)) hδ (by linarith) hb0 hbℓ (tS := tS) (tO := tO)
    (by linarith) le_rfl hR (by linarith)
  obtain ⟨χ₂, K₂, Sc₂, hcut₂⟩ := PG.cyl (g := g₂) hψ₂ hrs₂ hlow₂
    (fun y hy => hst₂ y (hball₂ y hy)) hδ (by linarith) hb0 hbℓ (tS := tS) (tO := tO)
    (by linarith) le_rfl hR (by linarith)
  set Ω₁ := PG.box ψ₁ lam₁ ν₁ x₀ rs₁ (-ℓ) b R with hΩ₁
  set Ω₂ := PG.box ψ₂ lam₂ ν₂ y₀ rs₂ (-ℓ) b R with hΩ₂
  set O₁ := Ω₁ ∩ {x | -δ < ψ₁ x ∧ ψ₁ x < tO ∧ ‖PG.zt lam₁ ν₁ x₀ x‖ < R / 8} with hO₁
  set O₂ := Ω₂ ∩ {y | -δ < ψ₂ y ∧ ψ₂ y < tO ∧ ‖PG.zt lam₂ ν₂ y₀ y‖ < R / 8} with hO₂
  set S₁ := Ω₁ ∩ {x | tS < ψ₁ x ∨ R / 4 < ‖PG.zt lam₁ ν₁ x₀ x‖} with hS₁
  set S₂ := Ω₂ ∩ {y | tS < ψ₂ y ∨ R / 4 < ‖PG.zt lam₂ ν₂ y₀ y‖} with hS₂
  have hΩ₁o : IsOpen Ω₁ := PG.isOpen_box hψ₁.continuous _ _ _ _ _ _ _
  have hΩ₂o : IsOpen Ω₂ := PG.isOpen_box hψ₂.continuous _ _ _ _ _ _ _
  have hnear₁ : ∀ x ∈ Ω₁, ‖x - x₀‖ ≤ m / 4 := fun x hx => by
    have := PG.box_close hlow₁ hbℓ x hx; linarith
  have hnear₂ : ∀ y ∈ Ω₂, ‖y - y₀‖ ≤ m / 4 := fun y hy => by
    have := PG.box_close hlow₂ hbℓ y hy; linarith
  have hΩ₁U : Ω₁ ⊆ U₁ := fun x hx =>
    ((hball (hprod (x, y₀) (by simp only; linarith [hnear₁ x hx]) (by simpa using hr₁))).2).1
  have hΩ₂U : Ω₂ ⊆ U₂ := fun y hy =>
    ((hball (hprod (x₀, y) (by simpa using hr₁) (by simp only; linarith [hnear₂ y hy]))).2).2
  -- interpolation
  set σ := ((-δ) - (-ℓ + 2 * δ)) / (b - (-ℓ + 2 * δ)) with hσ
  have hden : 0 < b - (-ℓ + 2 * δ) := by linarith
  have hσ0 : σ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith) hden, (div_lt_one hden).2 (by linarith)⟩
  have hσσ : 1 < σ + σ := by
    have : 1 / 2 < σ := by rw [hσ, lt_div_iff₀ hden]; linarith
    linarith
  have hI₁ := PG.interp_x h₁ hg₁ hpr₁ i₁ (Ω := ⟨Ω₁, hΩ₁o⟩) hΩ₁U hcut₁
  have hI₂ := PG.interp_y h₂ hg₂ hpr₂ i₁ (Ω := ⟨Ω₂, hΩ₂o⟩) hΩ₂U hcut₂
  have hconn₁' : IsConnected Ω₁ := hconn₁ (-ℓ) b R (by linarith) hb0 hR (by
    rw [neg_neg, max_eq_left hbℓ]; linarith)
  have hconn₂' : IsConnected Ω₂ := hconn₂ (-ℓ) b R (by linarith) hb0 hR (by
    rw [neg_neg, max_eq_left hbℓ]; linarith)
  obtain ⟨Cc, hCc⟩ := crossExtension (L₁ := L₁) (L₂ := L₂) Ω₁ Ω₂ S₁ S₂ O₁ O₂
    (PG.admissible_mono h₁ hΩ₁U) (PG.admissible_mono h₂ hΩ₂U) hΩ₁o hΩ₂o
    (isBounded_ball.subset PG.box_subset_ball) (isBounded_ball.subset PG.box_subset_ball)
    hconn₁' hconn₂' hcut₁.hS hcut₂.hS hcut₁.hO hcut₂.hO hcut₁.hSΩ hcut₂.hSΩ hcut₁.hOΩ
    hcut₂.hOΩ σ σ hσ0 hσ0 hσσ hI₁ hI₂
  -- the arms lie in a compact subset of the positive side
  set C₁ := closedBall x₀ (m / 4) ∩
    {x | -ℓ ≤ ψ₁ x ∧ ψ₁ x ≤ b ∧ ‖PG.zt lam₁ ν₁ x₀ x‖ ≤ R} with hC₁
  set C₂ := closedBall y₀ (m / 4) ∩
    {y | -ℓ ≤ ψ₂ y ∧ ψ₂ y ≤ b ∧ ‖PG.zt lam₂ ν₂ y₀ y‖ ≤ R} with hC₂
  set D₁ := C₁ ∩ {x | tS ≤ ψ₁ x ∨ R / 4 ≤ ‖PG.zt lam₁ ν₁ x₀ x‖} with hD₁
  set D₂ := C₂ ∩ {y | tS ≤ ψ₂ y ∨ R / 4 ≤ ‖PG.zt lam₂ ν₂ y₀ y‖} with hD₂
  set arms := (Ω₁ ×ˢ S₂) ∪ (S₁ ×ˢ Ω₂) with harms
  set Cset := (C₁ ×ˢ D₂) ∪ (D₁ ×ˢ C₂) with hCset
  have hz₁ := PG.continuous_zt lam₁ ν₁ x₀
  have hz₂ := PG.continuous_zt lam₂ ν₂ y₀
  have hC₁c : IsCompact C₁ := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const hψ₁.continuous).inter
      ((isClosed_le hψ₁.continuous continuous_const).inter (isClosed_le hz₁.norm continuous_const)))
  have hC₂c : IsCompact C₂ := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const hψ₂.continuous).inter
      ((isClosed_le hψ₂.continuous continuous_const).inter (isClosed_le hz₂.norm continuous_const)))
  have hD₁c : IsCompact D₁ := hC₁c.inter_right
    ((isClosed_le continuous_const hψ₁.continuous).union (isClosed_le continuous_const hz₁.norm))
  have hD₂c : IsCompact D₂ := hC₂c.inter_right
    ((isClosed_le continuous_const hψ₂.continuous).union (isClosed_le continuous_const hz₂.norm))
  have hCc' : IsCompact Cset := (hC₁c.prod hD₂c).union (hD₁c.prod hC₂c)
  have hΩC₁ : Ω₁ ⊆ C₁ := fun x hx => ⟨by rw [mem_closedBall, dist_eq_norm]; exact hnear₁ x hx,
    hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
  have hΩC₂ : Ω₂ ⊆ C₂ := fun y hy => ⟨by rw [mem_closedBall, dist_eq_norm]; exact hnear₂ y hy,
    hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩
  have hSD₁ : S₁ ⊆ D₁ := fun x hx => ⟨hΩC₁ hx.1, hx.2.imp le_of_lt le_of_lt⟩
  have hSD₂ : S₂ ⊆ D₂ := fun y hy => ⟨hΩC₂ hy.1, hy.2.imp le_of_lt le_of_lt⟩
  have harmsC : arms ⊆ Cset := union_subset_union (prod_mono hΩC₁ hSD₂) (prod_mono hSD₁ hΩC₂)
  have hδ' : 400 * δ = a * ℓ ^ 2 := hδdef
  have hlo₁ := fun x (hx : x ∈ C₁) => PG.factor_lower hlip₁ (show Lψ₁ ≤ L by linarith)
    (show m / 4 < rs₁ by linarith) ha0 ha hδ' haℓ hLz₁ hLz0 hc hR hℓz (show tS ≤ ℓ by linarith) hx
  have hlo₂ := fun y (hy : y ∈ C₂) => PG.factor_lower hlip₂ (show Lψ₂ ≤ L by linarith)
    (show m / 4 < rs₂ by linarith) ha0 ha hδ' haℓ hLz₂ hLz0 hc hR hℓz (show tS ≤ ℓ by linarith) hy
  have hCpos : Cset ⊆ interior N₀ ∩ {p | 0 < ρ p} := by
    intro q hq
    have hsum : 0 < ψ₁ q.1 + ψ₂ q.2 + c * (‖q.1 - x₀‖ ^ 2 + ‖q.2 - y₀‖ ^ 2) ∧
        q.1 ∈ C₁ ∧ q.2 ∈ C₂ := by
      rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
      · have a1 := (hlo₁ q.1 hq1).1
        have a2 := (hlo₂ q.2 hq2.1).2 hq2.2
        exact ⟨by linarith, hq1, hq2.1⟩
      · have a1 := (hlo₁ q.1 hq1.1).2 hq1.2
        have a2 := (hlo₂ q.2 hq2).1
        exact ⟨by linarith, hq1.1, hq2⟩
    obtain ⟨hs, hq1, hq2⟩ := hsum
    have n1 : ‖q.1 - x₀‖ ≤ m / 4 := by
      have := hq1.1; rwa [mem_closedBall, dist_eq_norm] at this
    have n2 : ‖q.2 - y₀‖ ≤ m / 4 := by
      have := hq2.1; rwa [mem_closedBall, dist_eq_norm] at this
    have hqb := hball (hprod q (by linarith) (by linarith))
    have hqr : q ∈ closedBall p₀ r := by
      rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm]
      constructor <;> linarith
    exact ⟨hqb.1.2, PG.rho_pos hK hs (hgap q hqr) hqb.1.1.2⟩
  -- the neighbourhood
  have hNo : IsOpen (O₁ ×ˢ O₂) := hcut₁.hO.prod hcut₂.hO
  have hzt0 : ∀ (lam : E n →L[ℝ] ℝ) (ν z : E n), PG.zt lam ν z z = 0 := fun lam ν z => by
    simp [PG.zt]
  have hx₀O : x₀ ∈ O₁ := ⟨⟨mem_ball_self hrs₁, by rw [hψ₁0]; linarith, by rw [hψ₁0]; linarith,
    by rw [hzt0]; simpa using hR⟩, by rw [hψ₁0]; linarith, by rw [hψ₁0]; linarith,
    by rw [hzt0]; simpa using hR⟩
  have hy₀O : y₀ ∈ O₂ := ⟨⟨mem_ball_self hrs₂, by rw [hψ₂0]; linarith, by rw [hψ₂0]; linarith,
    by rw [hzt0]; simpa using hR⟩, by rw [hψ₂0]; linarith, by rw [hψ₂0]; linarith,
    by rw [hzt0]; simpa using hR⟩
  have hNball : O₁ ×ˢ O₂ ⊆ ball p₀ r₁ := fun q hq =>
    hprod q (by linarith [hnear₁ q.1 hq.1.1]) (by linarith [hnear₂ q.2 hq.2.1])
  refine ⟨O₁ ×ˢ O₂, hNo.mem_nhds ⟨hx₀O, hy₀O⟩,
    fun q hq => interior_subset (hball (hNball hq)).1.2, fun F hF => ?_⟩
  rw [hNo.interior_eq]
  have hFa : WeakJoint L₁.appT L₂.app arms F := PG.weakJoint_mono hF (harmsC.trans hCpos)
  have hFC : MemLp F 2 (volume.restrict Cset) := hF.1 Cset hCpos hCc'
  obtain ⟨F', hF'W, -, hF'eq⟩ := hCc F _ ENNReal.toReal_nonneg hFa (by
    rw [ENNReal.ofReal_toReal hFC.eLpNorm_ne_top]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono harmsC le_rfl))
  refine ⟨F', hF'W, ?_⟩
  -- uniqueness
  set W := (O₁ ×ˢ O₂) ∩ {p | 0 < ρ p} with hW
  have hWo : IsOpen W := hNo.inter (isOpen_lt continuous_const hρ.continuous)
  have hWU : W ⊆ (U₁ : Set (E n)) ×ˢ (U₂ : Set (E n)) := fun q hq => (hball (hNball hq.1)).2
  have hWN : W ⊆ interior N₀ ∩ {p | 0 < ρ p} := fun q hq => ⟨(hball (hNball hq.1)).1.2, hq.2⟩
  have hH := PG.weakJoint_sub (Cross.goodX_appT h₁ hU₁o) (Cross.goodY_app h₂ hU₂o) hWU
    (PG.weakJoint_mono hF'W inter_subset_left) (PG.weakJoint_mono hF hWN)
  have hH0 : (F' - F) =ᵐ[volume.restrict (W ∩ (O₁ ×ˢ (O₂ ∩ S₂)))] 0 := by
    have hsub : W ∩ (O₁ ×ˢ (O₂ ∩ S₂)) ⊆ (O₁ ×ˢ O₂) ∩ arms := fun q hq =>
      ⟨hq.1.1, Or.inl ⟨hcut₁.hOΩ hq.2.1, hq.2.2.2⟩⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hF'eq] with q hq
    simp [hq]
  have hseg2 : ∀ y ∈ O₂, ∀ t ∈ Icc (0 : ℝ) (2 * ℓ), y + t • ν₂ ∈ ball y₀ rs₂ := by
    intro y hy t ht
    rw [mem_ball, dist_eq_norm]
    have e1 : y + t • ν₂ - y₀ = (y - y₀) + t • ν₂ := by abel
    rw [e1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have := hnear₂ y hy.1
    have := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg ν₂)
    linarith
  have hseg : ∀ q ∈ W, ∃ w : P n, segment ℝ q (q + w) ⊆ W ∧ q + w ∈ O₁ ×ˢ (O₂ ∩ S₂) := by
    intro q hq
    obtain ⟨⟨hq1, hq2⟩, hρq⟩ := hq
    obtain ⟨t, ht, hsO, hend⟩ := PG.seg_exists hψ₂ hν₂ (rs := rs₂) (ℓ := ℓ) (b := b) (R := R)
      (δ := δ) (tS := tS) (tO := tO) (T := 2 * ℓ) (by linarith) hder₂ hseg2
      (by linarith) (by linarith) (by linarith) hq2
    have hmono := PG.seg_mono (hρ.differentiable (by simp)) hρ.continuous (z := q)
      (w := ((0 : E n), ν₂)) (m := 0) (T := 2 * ℓ) (fun s hs => by
        have h1 : (q + s • ((0 : E n), ν₂)).1 = q.1 := by simp
        have h2 : (q + s • ((0 : E n), ν₂)).2 = q.2 + s • ν₂ := by simp
        have hb := hball (hprod _ (by rw [h1]; linarith [hnear₁ q.1 hq1.1])
          (by rw [h2]; have := hseg2 q.2 hq2 s hs; rw [mem_ball, dist_eq_norm] at this; linarith))
        linarith [hb.1.1.1])
    refine ⟨((0 : E n), t • ν₂), ?_, ?_⟩
    · rw [segment_eq_image']
      rintro _ ⟨θ, hθ, rfl⟩
      show q + θ • (q + ((0 : E n), t • ν₂) - q) ∈ W
      have hs : θ * t ∈ Icc (0 : ℝ) t := ⟨mul_nonneg hθ.1 ht.1, mul_le_of_le_one_left ht.1 hθ.2⟩
      have hpt : q + θ • (q + ((0 : E n), t • ν₂) - q) = q + (θ * t) • ((0 : E n), ν₂) := by
        ext <;> simp [smul_smul]
      rw [hpt]
      have hmq := hmono 0 ⟨le_rfl, by linarith⟩ (θ * t) ⟨hs.1, hs.2.trans ht.2⟩ hs.1
      simp only [zero_smul, add_zero, zero_mul] at hmq
      refine ⟨⟨by rw [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]; exact hq1,
        by rw [Prod.snd_add, Prod.smul_snd]; exact hsO (θ * t) hs⟩, ?_⟩
      show 0 < ρ (q + (θ * t) • ((0 : E n), ν₂))
      have : 0 < ρ q := hρq
      linarith
    · refine ⟨by rw [Prod.fst_add, add_zero]; exact hq1, ?_, ?_⟩
      · rw [Prod.snd_add]; exact hsO t ⟨ht.1, le_rfl⟩
      · rw [Prod.snd_add]; exact hend
  have hU := PG.uniq_of_segments h₁ h₂ hWo hWU (hcut₁.hO.prod (hcut₂.hO.inter hcut₂.hS)) hH hH0
    hseg
  filter_upwards [hU] with q hq
  exact sub_eq_zero.1 hq

end LocalCalderon.Thm21
