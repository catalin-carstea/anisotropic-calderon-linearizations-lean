module

public import Proof.LocalCalderon.ENodeC8AnchoredPlan
public import Proof.LocalCalderon.ENodeC8CrossRunScale
public import Proof.LocalCalderon.ENodeC8Norm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix TopologicalSpace MeasureTheory
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 MT Src
variable {n : ℕ}

theorem CrossCut.interp_scaled {X : CrossPlan n} (i₀ : Fin n) {L₁ L₂ : Op n}
    {U : Opens (E n)} (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic U g₁) (hg₂ : SmoothElliptic U g₂)
    (κ₁ κ₂ : E n → ℂ) (hpr₁ : ∀ x ∈ U, L₁.a x = κ₁ x • cplx (g₁ x)⁻¹)
    (hpr₂ : ∀ x ∈ U, L₂.a x = κ₂ x • cplx (g₂ x)⁻¹)
    (a : E n) {r : ℝ} (hr : 0 < r)
    (hΩ₁ : GB.affine a r '' X.Ω₁ ⊆ U) (hΩ₂ : GB.affine a r '' X.Ω₂ ⊆ U)
    (W : CrossCut X (metricAtScale g₁ (a,r)) (metricAtScale g₂ (a,r))) :
    ∃ σ₁ σ₂ : ℝ, σ₁ ∈ Ioo (0 : ℝ) 1 ∧ σ₂ ∈ Ioo (0 : ℝ) 1 ∧ 1 < σ₁ + σ₂ ∧
      Interp (opAtScale L₁ a r).appT X.Ω₁ X.S₁ X.O₁ σ₁ ∧
      Interp (opAtScale L₂ a r).app X.Ω₂ X.S₂ X.O₂ σ₂ := by
  let U' : Opens (E n) := ⟨GB.affine a r ⁻¹' U, U.isOpen.preimage (GB.affine_contDiff a r).continuous⟩
  let Ω₁' : Opens (E n) := ⟨X.Ω₁,X.open₁⟩
  let Ω₂' : Opens (E n) := ⟨X.Ω₂,X.open₂⟩
  have h₁' : (opAtScale L₁ a r).Admissible U' := admissible_opAtScale h₁ a hr
  have h₂' : (opAtScale L₂ a r).Admissible U' := admissible_opAtScale h₂ a hr
  have hI₁ := PG.interp_x h₁' (smoothElliptic_metricAtScale hg₁ a r)
    (κ := κ₁ ∘ GB.affine a r) (fun x hx => hpr₁ _ hx) i₀ (Ω := Ω₁') (image_subset_iff.mp hΩ₁) W.cut₁
  have hI₂ := PG.interp_y h₂' (smoothElliptic_metricAtScale hg₂ a r)
    (κ := κ₂ ∘ GB.affine a r) (fun x hx => hpr₂ _ hx) i₀ (Ω := Ω₂') (image_subset_iff.mp hΩ₂) W.cut₂
  have hσ {a b c : ℝ} (h₁ : a < b) (h₂ : b < c) :
      (b-a)/(c-a) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₁.trans h₂)),
      (div_lt_one (sub_pos.mpr (h₁.trans h₂))).mpr (by linarith)⟩
  exact ⟨_,_,hσ W.cut₁.h1 W.cut₁.h2,hσ W.cut₂.h1 W.cut₂.h2,W.exponents,hI₁,hI₂⟩

theorem pairAffine_diff (a : E n) (r : ℝ) (p : P n) :
    (pairAffine a r p).1 - (pairAffine a r p).2 = r • (p.1-p.2) := by
  change (r • p.1 + a) - (r • p.2 + a) = r • (p.1-p.2)
  module

theorem pairAffine_translate (a : E n) (r t : ℝ) (p w : P n) :
    pairAffine a r (p - t • w) = pairAffine a r p - (r*t) • w := by
  apply Prod.ext <;> simp [pairAffine, GB.affine, smul_sub, smul_smul] <;> abel

theorem pairAffine_dist (a : E n) {r : ℝ} (hr : 0 < r) (p q : P n) :
    dist (pairAffine a r p) (pairAffine a r q) = r * dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have he : pairAffine a r p - pairAffine a r q = r • (p - q) := by
    apply Prod.ext <;> simp [pairAffine, GB.affine, smul_sub]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hr]

theorem pairAffine_ball_image (a : E n) {r : ℝ} (hr : 0 < r) (p : P n) (δ : ℝ) :
    pairAffine a r '' ball p δ = ball (pairAffine a r p) (r*δ) := by
  ext q
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [mem_ball,pairAffine_dist a hr]
    exact mul_lt_mul_of_pos_left (mem_ball.mp hq) hr
  · intro hq
    let q' := pairAffine (inverseCentre a r) r⁻¹ q
    have hq' : pairAffine a r q' = q := pairAffine_inverse_right a hr.ne' q
    refine ⟨q',?_ ,hq'⟩
    rw [← hq', mem_ball,pairAffine_dist a hr] at hq
    exact mem_ball.mpr (lt_of_mul_lt_mul_left hq hr.le)

theorem affine_homeo_open (a : E n) {r : ℝ} (hr : r ≠ 0) : IsOpenMap (GB.affine a r) :=
  ((Homeomorph.smul (isUnit_iff_ne_zero.mpr hr).unit).trans (Homeomorph.addRight a)).isOpenMap

theorem physical_positive_margin (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    {a : E n} {d c : ℝ} (hd : 0 < d) (ha : I.ρ a = c*d) {q : P n}
    (hpos : 0 < c * (nrm G (q.1-q.2) - 1) - heightAtScale I.ρ a d q.2) :
    min (I.ρ (pairAffine a d q).1) (I.ρ (pairAffine a d q).2) <
      c * nrm G ((pairAffine a d q).1 - (pairAffine a d q).2) := by
  have hq := sub_pos.mp hpos
  rw [heightAtScale, ite_eq_right hd.ne', div_lt_iff₀ hd, ha] at hq
  refine (min_le_right ..).trans_lt ?_
  rw [pairAffine_diff, nrm_smul, abs_of_pos hd]
  change I.ρ (GB.affine a d q.2) < _
  linarith only [hq, show c * (nrm G (q.1-q.2) - 1) * d =
    c * (d * nrm G (q.1-q.2)) - c*d by ring]

end LocalCalderon.Thm21.Geom.C8
