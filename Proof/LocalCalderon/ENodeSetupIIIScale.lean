module

public import Proof.LocalCalderon.ENodeC8OpScale
public import Proof.LocalCalderon.Thm21LeavesMag
public import Proof.LocalCalderon.ENodeC8WeakScale
import Proof.LocalCalderon.GlobalPatchBasic
import Proof.LocalCalderon.GlobalPatchG5Adm
public import Proof.LocalCalderon.CollarD4Affine
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set TopologicalSpace MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open C8

variable {n : ℕ}

/-- Affine rescaling of the magnetic differential expression. The pullback
potential has one power of the scale, and the electric coefficient has two. -/
theorem magOp_atScale {U : Opens (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) {A : E n → Fin n → ℂ}
    (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U)
    (q : E n → ℂ) (a : E n) (r : ℝ) {z : E n} (hz : GB.affine a r z ∈ U) :
    let Ld := magOp (metricAtScale g (a,r))
      (fun x i => (r : ℂ) * A (GB.affine a r x) i)
      (fun x => (r : ℂ)^2 * q (GB.affine a r x))
    Ld.a z = (opAtScale (magOp g A q) a r).a z ∧
      Ld.b z = (opAtScale (magOp g A q) a r).b z ∧
      Ld.c z = (opAtScale (magOp g A q) a r).c z := by
  let S := GB.affine a r
  have hD (i k : Fin n) :
      d1 (fun x => (Dg (metricAtScale g (a,r)) x i k : ℂ)) i z =
        (r : ℂ) * d1 (fun x => (Dg g x i k : ℂ)) i (S z) := by
    have hd := ((contDiffOn_Dg_cplx hg i k).contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt
      (by simp)
    exact d1_affine (a := a) (r := r) hd i
  have hDA (i k : Fin n) :
      d1 (fun x => (Dg (metricAtScale g (a,r)) x i k : ℂ) * ((r : ℂ) * A (S x) k)) i z =
        (r : ℂ)^2 * d1 (fun x => (Dg g x i k : ℂ) * A x k) i (S z) := by
    have hd := (((contDiffOn_Dg_cplx hg i k).mul (hA k)).contDiffAt
      (U.isOpen.mem_nhds hz)).differentiableAt (by simp)
    rw [show (fun x => (Dg (metricAtScale g (a,r)) x i k : ℂ) * ((r : ℂ) * A (S x) k)) =
        fun x => (r : ℂ) * (((fun y => (Dg g y i k : ℂ) * A y k) ∘ S) x) by
      funext x
      change (Dg g (S x) i k : ℂ) * (_ * _) = _
      simp only [Function.comp_apply]
      ring]
    rw [d1_const_mul, d1_affine (a := a) (r := r) hd]
    change (r : ℂ) * ((r : ℂ) * _) = _
    ring
  refine ⟨rfl, funext fun k => ?_, ?_⟩
  · simp only [magOp, opAtScale, hD, Pi.smul_apply, smul_eq_mul]
    change -(∑ j, (r : ℂ) * _) - 2 * Complex.I *
      (∑ j, (Dg g (S z) j k : ℂ) * ((r : ℂ) * A (S z) j)) = _
    simp only [← Finset.mul_sum, mul_left_comm _ (r : ℂ)]
    ring
  · dsimp only [S] at hDA
    simp only [magOp, opAtScale, hDA]
    have hquad :
        (∑ j, ∑ k, (Dg (metricAtScale g (a,r)) z j k : ℂ) *
          ((r : ℂ) * A (S z) j) * ((r : ℂ) * A (S z) k)) =
        (r : ℂ)^2 * ∑ j, ∑ k, (Dg g (S z) j k : ℂ) * A (S z) j * A (S z) k := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      have hd : Dg (metricAtScale g (a,r)) z j k = Dg g (S z) j k := rfl
      rw [hd]
      ring
    dsimp only [S] at hquad
    have hJ : Jg (metricAtScale g (a,r)) z = Jg g (GB.affine a r z) := rfl
    rw [hquad, hJ]
    simp only [← Finset.mul_sum]
    ring

/-- Pullback preserves every compact-set Lᵖ bound, including the two exponents used for
the electric coefficient and the forcing. -/
theorem local_memLp_atScale {U : Set (E n)} {f : E n → ℂ} {p : ℝ≥0∞}
    (hf : ∀ Q ⊆ U, IsCompact Q → MemLp f p (volume.restrict Q))
    (a : E n) {r : ℝ} (hr : 0 < r) (c : ℂ) :
    ∀ Q ⊆ GB.affine a r ⁻¹' U, IsCompact Q →
      MemLp (fun x => c * f (GB.affine a r x)) p (volume.restrict Q) := by
  intro Q hQU hQ
  have hsrc := hf (GB.affine a r '' Q) (image_subset_iff.mpr hQU)
    (hQ.image (GB.affine_contDiff a r).continuous)
  have h := GB.affine_memLp_pullback (x := a) hr hsrc
  rw [(GB.affine_measurableEmbedding a hr.ne').injective.preimage_image] at h
  exact h.const_mul c

/-- A nonzero constant and a positive dilation preserve the germ of a.e. vanishing. -/
theorem ae_zero_germ_of_dilation {f : E n → ℂ} {r : ℝ} (hr : 0 < r)
    {c : ℂ} (hc : c ≠ 0)
    (h : ∃ V ∈ 𝓝 (0 : E n), (fun x => c * f (r • x)) =ᵐ[volume.restrict V] 0) :
    ∃ V ∈ 𝓝 (0 : E n), f =ᵐ[volume.restrict V] 0 := by
  obtain ⟨V, hV, h⟩ := h
  have hv : ∀ᵐ x ∂(volume.restrict V), f (r • x) = 0 := by
    filter_upwards [h] with x hx
    exact (mul_eq_zero.mp hx).resolve_left hc
  let W := GB.affine (0 : E n) r⁻¹ ⁻¹' V
  have hR : 0 < r⁻¹ := inv_pos.mpr hr
  refine ⟨W, ?_, ?_⟩
  · have hc0 := (GB.affine_contDiff (0 : E n) r⁻¹).continuous.continuousAt (x := 0)
    apply hc0.preimage_mem_nhds
    simpa [GB.affine] using hV
  · have hback := GB.affine_ae_pullback (x := (0 : E n)) hR hv
    change ∀ᵐ x ∂(volume.restrict W), f x = 0
    simpa [W, GB.affine, smul_smul, mul_inv_cancel₀ hr.ne'] using hback

/-- Uniform scaled derivatives on the preimage of a compact set. The same bound
works for every order listed in the finite index type. -/
theorem finite_jet_bounds_atScale {ι : Type*} [Fintype ι] {U : Opens (E n)}
    {Q : Set (E n)} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    {f : ι → E n → ℂ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (k : ι → ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ i a r, 0 ≤ r → r ≤ 1 → ∀ z,
      GB.affine a r z ∈ Q →
      ‖iteratedFDeriv ℝ (k i) (f i ∘ GB.affine a r) z‖ ≤ M := by
  have h_cont (i : ι) : ContinuousOn (iteratedFDeriv ℝ (k i) (f i)) Q := by
    apply ContinuousOn.mono _ hQU
    intro z hz
    exact (((hf i).contDiffAt (U.isOpen.mem_nhds hz)).iteratedFDeriv_right
      (m := 0) (i := k i) (by simp)).continuousAt.continuousWithinAt
  choose M hM using fun i => hQ.exists_bound_of_continuousOn (h_cont i)
  let B := ∑ i, max 0 (M i)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  refine ⟨B, hB, fun i a r hr hr1 z hz => ?_⟩
  have hz' : a + r • z ∈ U := by simpa [GB.affine, add_comm] using hQU hz
  have h1 := D4Local.norm_iteratedFDeriv_affine_le U.isOpen (k i)
    ((hf i).of_le (by simp)) a hr hz'
  calc
    ‖iteratedFDeriv ℝ (k i) (f i ∘ GB.affine a r) z‖ ≤
        r ^ (k i) * ‖iteratedFDeriv ℝ (k i) (f i) (GB.affine a r z)‖ := by simpa [GB.affine, add_comm, Function.comp_def] using h1
    _ ≤ ‖iteratedFDeriv ℝ (k i) (f i) (GB.affine a r z)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr hr1)
    _ ≤ M i := hM i _ hz
    _ ≤ max 0 (M i) := le_max_right _ _
    _ ≤ B := Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ _)

/-- The magnetic mixed equation is preserved by affine rescaling. The Green and
mixed kernels may be multiplied by the same constant. -/
theorem caseIII_mixed_atScale {U : Opens (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) {A : Fin 2 → E n → Fin n → ℂ}
    (hA : ∀ j i, ContDiffOn ℝ ∞ (fun x => A j x i) U)
    {q : Fin 2 → E n → ℂ} (hq : ∀ j, LInfLoc (U : Set (E n)) (q j))
    {f : E n → ℂ} {G H : P n → ℂ} {D : Set (P n)} (hD : IsOpen D)
    (hDU : D ⊆ (U : Set (E n)) ×ˢ (U : Set (E n)))
    (hH : WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
      (fun φ y => (Jg g y : ℂ) * f y * φ y) D G H)
    (a : E n) {r : ℝ} (hr : 0 < r) (c : ℂ) :
    let gd := metricAtScale g (a,r)
    let Ad := fun j x i => (r : ℂ) * A j (GB.affine a r x) i
    let qd := fun j x => (r : ℂ)^2 * q j (GB.affine a r x)
    let fd := fun x => (r : ℂ)^2 * f (GB.affine a r x)
    WeakMixed (magOp gd (Ad 0) (qd 0)) (magOp gd (Ad 1) (qd 1))
      (fun φ y => (Jg gd y : ℂ) * fd y * φ y) (pairAffine a r ⁻¹' D)
      (fun p => c * G (pairAffine a r p)) (fun p => c * H (pairAffine a r p)) := by
  let L := fun j => magOp g (A j) (q j)
  let gd := metricAtScale g (a,r)
  let Ad := fun j x i => (r : ℂ) * A j (GB.affine a r x) i
  let qd := fun j x => (r : ℂ)^2 * q j (GB.affine a r x)
  let fd := fun x => (r : ℂ)^2 * f (GB.affine a r x)
  let M := fun j => magOp gd (Ad j) (qd j)
  let N := fun j => opAtScale (L j) a r
  let Pmap := pairAffine a r
  let src := fun p => G p * ((Jg g p.2 : ℂ) * f p.2)
  have hsrc : Src.WeakSrc (L 0) (L 1) src D H := by
    refine ⟨hH.1, fun φ hφ => ⟨(hH.2 φ hφ).1, (hH.2 φ hφ).2.trans ?_⟩⟩
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by simp only [inY, src, mul_assoc]
  have hL := Global.GP.magOp_admissible U.isOpen hg (hA 0) (hq 0)
  have hw := weakSrc_scale hL hDU hD hsrc a hr
  let V := GB.affine a r ⁻¹' (U : Set (E n))
  have hV : IsOpen V := U.isOpen.preimage (GB.affine_contDiff a r).continuous
  have he (j : Fin 2) (x) (hx : x ∈ V) :
      (M j).a x = (N j).a x ∧ (M j).b x = (N j).b x ∧ (M j).c x = (N j).c x :=
    magOp_atScale hg (hA j) (q j) a r hx
  refine ⟨fun Q hQ hQc => (hw.1 Q hQ hQc).const_mul c, fun φ hφ => ?_⟩
  have hx : ∀ p ∈ tsupport φ, p.1 ∈ V := fun p hp => (hDU (hφ.2.2 hp)).1
  have hy : ∀ p ∈ tsupport φ, p.2 ∈ V := fun p hp => (hDU (hφ.2.2 hp)).2
  have hX : ∀ p, inX (M 0).appT φ p = inX (N 0).appT φ p := by
    intro p
    by_cases hp : p ∈ tsupport φ
    · have hnear : ∀ᶠ x in 𝓝 p.1, x ∈ V := hV.mem_nhds (hx p hp)
      apply Global.Thm21.appT_congr_eventually
      · intro i k
        exact hnear.mono fun x hx =>
          congrArg (fun C : Matrix (Fin n) (Fin n) ℂ => C i k) (he 0 x hx).1
      · intro i
        exact hnear.mono fun x hx => congrFun (he 0 x hx).2.1 i
      · exact (he 0 p.1 (hx p hp)).2.2
    · simp only [inX, Cross.appT_local _ (Cross.ev_slice_x hp)]
  have hY : ∀ p, inY (M 1).app φ p = inY (N 1).app φ p := by
    intro p
    by_cases hp : p ∈ tsupport φ
    · obtain ⟨ha, hb, hc⟩ := he 1 p.2 (hy p hp)
      simp only [inY, Op.app, Op.jet, ha, hb, hc]
    · simp only [inY, Cross.app_local _ (Cross.ev_slice_y hp)]
  obtain ⟨h0, h1⟩ := hw.2 φ hφ
  change (∫ p, (c * H (Pmap p)) * inX (M 0).appT φ p = 0) ∧
    (∫ p, (c * H (Pmap p)) * inY (M 1).app φ p =
      ∫ p, (c * G (Pmap p)) * ((Jg gd p.2 : ℂ) * fd p.2 * φ p))
  constructor
  · simp only [hX, mul_assoc, integral_const_mul]
    exact mul_eq_zero_of_right _ h0
  · simp only [hY, mul_assoc, integral_const_mul]
    rw [show (∫ p, H (Pmap p) * inY (N 1).app φ p) =
      ∫ p, ((r : ℂ)^2 * src (Pmap p)) * φ p from h1]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      dsimp only
      have hJ : Jg gd p.2 = Jg g (Pmap p).2 := rfl
      rw [hJ]
      change ((r : ℂ)^2 * (G (Pmap p) * ((Jg g (Pmap p).2 : ℂ) * f (Pmap p).2))) * φ p =
        G (Pmap p) * ((Jg g (Pmap p).2 : ℂ) * (((r : ℂ)^2 * f (Pmap p).2) * φ p))
      ring

end LocalCalderon.Thm21.Geom
