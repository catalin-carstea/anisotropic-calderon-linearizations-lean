module

public import Proof.LocalCalderon.GlobalT12DefiningFlow
import Proof.LocalCalderon.CollarD1Tools
import Proof.LocalCalderon.GlobalCapTensorL2
import Mathlib

/-! # T12: orthogonal flow coordinates for the defining function -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Set Filter Matrix
open scoped ContDiff Topology
open LocalCalderon.Thm21.Geom.Construct

variable {n : ℕ}

theorem defining_fderiv_face {k : Fin n} {a : E n} (ha : a k = 0)
    {Ω : Set (E n)} (hΩ : IsOpen Ω) (haΩ : a ∈ Ω)
    {t : E n → ℝ} (ht : DifferentiableAt ℝ t a)
    (hface : ∀ x ∈ Ω, x k = 0 → t x = 0) (w : E n) :
    fderiv ℝ t a w = partialD k t a * w k := by
  have hzero (u : E n) (hu : u k = 0) : fderiv ℝ t a u = 0 := by
    have hline : HasDerivAt (fun s : ℝ => a + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add a
    have ht' : HasFDerivAt t (fderiv ℝ t a) (a + (0 : ℝ) • u) := by
      simpa using ht.hasFDerivAt
    have hchain := ht'.comp_hasDerivAt 0 hline
    have hev : (t ∘ fun s : ℝ => a + s • u) =ᶠ[𝓝 0] fun _ => 0 := by
      have hnear : ∀ᶠ s : ℝ in 𝓝 0, a + s • u ∈ Ω :=
        hline.continuousAt.preimage_mem_nhds (by simpa using hΩ.mem_nhds haΩ)
      filter_upwards [hnear] with s hs
      exact hface _ hs (by simp [ha, hu])
    exact (hchain.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const _ _)
  have heq : w = (w - w k • axis k) + w k • axis k := by abel
  conv_lhs => rw [heq]
  rw [map_add, map_smul, hzero _ (by simp [axis]), zero_add, smul_eq_mul, partialD, mul_comm]

/-- The metric pairs a tangent vector with the normalized gradient, with the tangent vector
taken in the first slot. -/
def metricDot (G : Matrix (Fin n) (Fin n) ℝ) (w v : E n) : ℝ :=
  WithLp.ofLp w ⬝ᵥ (G *ᵥ WithLp.ofLp v)

/-- Take the flow of the normalized gradient of a smooth defining function. The transverse
metric products then vanish in the resulting local coordinates. -/
theorem exists_orthogonal_defining_flow_chart {k : Fin n} {a : E n} (ha : a k = 0)
    {Ω : Set (E n)} (hΩ : IsOpen Ω) (haΩ : a ∈ Ω)
    {t : E n → ℝ} (ht : ContDiffOn ℝ ∞ t Ω)
    (htface : ∀ x ∈ Ω, x k = 0 → t x = 0) (ht₀ : 0 < partialD k t a)
    {G : E n → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) Ω) (hGa : (G a).PosDef) :
    ∃ (r : ℝ) (Ψ Φ : E n → E n), 0 < r ∧
      ContDiffOn ℝ ∞ Ψ (Metric.ball a r) ∧ IsOpen (Ψ '' Metric.ball a r) ∧
      ContDiffOn ℝ ∞ Φ (Ψ '' Metric.ball a r) ∧
      (∀ y ∈ Metric.ball a r, Φ (Ψ y) = y) ∧ Ψ '' Metric.ball a r ⊆ Ω ∧
      (∀ y, y k = 0 → Ψ y = y) ∧
      ∀ y ∈ Metric.ball a r, t (Ψ y) = y k ∧
        (0 < y k → 0 < Ψ y k) ∧ (y k < 0 → Ψ y k < 0) ∧
        (∀ u, fderiv ℝ t (Ψ y) (fderiv ℝ Ψ y u) = u k) ∧
        ∀ i ≠ k, metricDot (G (Ψ y)) (fderiv ℝ Ψ y (axis i)) (fderiv ℝ Ψ y (axis k)) = 0 := by
  let : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  let d : E n → Fin n → ℝ := fun x i => partialD i t x
  let B : E n → Fin n → ℝ := fun x => (G x)⁻¹ *ᵥ d x
  let s : E n → ℝ := fun x => d x ⬝ᵥ B x
  let v : E n → E n := fun x => (s x)⁻¹ • WithLp.toLp 2 (B x)
  have hd₀ : d a ≠ 0 := by
    intro h
    exact ht₀.ne' (congrFun h k)
  have hs₀ : 0 < s a := by simpa [s, B] using hGa.inv.dotProduct_mulVec_pos hd₀
  have hdet₀ : (G a).det ≠ 0 := hGa.det_pos.ne'
  let Ω₁ := Ω ∩ {x | (G x).det ≠ 0}
  have hΩ₁ : IsOpen Ω₁ := (contDiffOn_det hG).continuousOn.isOpen_inter_preimage hΩ
    isClosed_singleton.isOpen_compl
  have haΩ₁ : a ∈ Ω₁ := ⟨haΩ, hdet₀⟩
  have hd (i : Fin n) : ContDiffOn ℝ ∞ (fun x => d x i) Ω :=
    ((ht.fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have hB (i : Fin n) : ContDiffOn ℝ ∞ (fun x => B x i) Ω₁ :=
    ContDiffOn.sum (s := Finset.univ) fun j _ =>
      (contDiffOn_inv_entry (fun i j => (hG i j).mono (show Ω₁ ⊆ Ω from inter_subset_left))
        (fun x (hx : x ∈ Ω₁) => hx.2) i j).mul ((hd j).mono inter_subset_left)
  have hs : ContDiffOn ℝ ∞ s Ω₁ :=
    ContDiffOn.sum (s := Finset.univ) fun i _ => ((hd i).mono inter_subset_left).mul (hB i)
  let Ω₂ := Ω₁ ∩ {x | 0 < s x}
  have hΩ₂ : IsOpen Ω₂ := hs.continuousOn.isOpen_inter_preimage hΩ₁ isOpen_Ioi
  have haΩ₂ : a ∈ Ω₂ := ⟨haΩ₁, hs₀⟩
  have hv : ContDiffOn ℝ ∞ v Ω₂ :=
    ((hs.mono (show Ω₂ ⊆ Ω₁ from inter_subset_left)).inv (fun x hx => hx.2.ne')).smul
      ((contDiffOn_piLp 2).2 fun i => (hB i).mono inter_subset_left)
  have hvt (x : E n) (hx : x ∈ Ω₂) : fderiv ℝ t x (v x) = 1 := by
    have hsx : (s x) ≠ 0 := hx.2.ne'
    change fderiv ℝ t x ((s x)⁻¹ • WithLp.toLp 2 (B x)) = 1
    rw [map_smul, smul_eq_mul, Global.Cap.clm_exp]
    have heq : (∑ i, (WithLp.toLp 2 (B x) : E n) i * (fderiv ℝ t x) (axis i)) = s x := by
      simp [s, d, dotProduct, partialD, mul_comm]
    rw [heq, inv_mul_cancel₀ hsx]
  have hv₀ : 0 < v a k := by
    have hh := defining_fderiv_face ha hΩ haΩ ((ht.contDiffAt (hΩ.mem_nhds haΩ)).differentiableAt
      (by simp)) htface (v a)
    rw [hvt a haΩ₂] at hh
    exact pos_of_mul_pos_right (by linarith : 0 < partialD k t a * v a k) ht₀.le
  let Ω₃ := Ω₂ ∩ {x | 0 < v x k}
  have hΩ₃ : IsOpen Ω₃ := ((contDiffOn_piLp 2).1 hv k).continuousOn.isOpen_inter_preimage
    hΩ₂ isOpen_Ioi
  have haΩ₃ : a ∈ Ω₃ := ⟨haΩ₂, hv₀⟩
  have hsub₂ : Ω₃ ⊆ Ω₂ := inter_subset_left
  have hsub : Ω₃ ⊆ Ω := hsub₂.trans (inter_subset_left.trans inter_subset_left)
  obtain ⟨r, Ψ, Φ, hr, hΨ, hopen, hΦ, hΦΨ, himage, hface, hflow⟩ :=
    exists_defining_flow_chart ha hΩ₃ haΩ₃ (ht.mono hsub)
      (fun x hx => htface x (hsub hx)) (hv.mono hsub₂)
      (fun x hx => hvt x (hsub₂ hx)) (fun _ hx => hx.2)
  refine ⟨r, Ψ, Φ, hr, hΨ, hopen, hΦ, hΦΨ, himage.trans hsub, hface, ?_⟩
  intro y hy
  obtain ⟨height, speed, hpos, hneg, hder⟩ := hflow y hy
  refine ⟨height, hpos, hneg, hder, fun i hi => ?_⟩
  have hy₁ : Ψ y ∈ Ω₁ := (hsub₂ (himage ⟨y, hy, rfl⟩)).1
  have hscale : G (Ψ y) *ᵥ (WithLp.ofLp (v (Ψ y))) = (s (Ψ y))⁻¹ • d (Ψ y) := by
    change G (Ψ y) *ᵥ ((s (Ψ y))⁻¹ • B (Ψ y)) = _
    rw [Matrix.mulVec_smul]
    change (s (Ψ y))⁻¹ • (G (Ψ y) *ᵥ ((G (Ψ y))⁻¹ *ᵥ d (Ψ y))) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_ne_zero).2 hy₁.2),
      Matrix.one_mulVec]
  rw [speed, metricDot, hscale, dotProduct_smul]
  change (s (Ψ y))⁻¹ * (∑ j, fderiv ℝ Ψ y (axis i) j * fderiv ℝ t (Ψ y) (axis j)) = 0
  rw [← Global.Cap.clm_exp, hder (axis i)]
  simp [axis, Ne.symm hi]

end LocalCalderon.Global.T12
