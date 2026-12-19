module

public import Proof.LocalCalderon.CollarF2Density
public import Proof.LocalCalderon.ProductUCPEquiv
import Proof.LocalCalderon.CollarD4Comp
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter Matrix LocalCalderon.Thm21
open scoped ContDiff Topology Matrix.Norms.Elementwise
variable {n : ℕ}
set_option backward.isDefEq.respectTransparency false

private abbrev M (n : ℕ) := Fin n → Fin n → ℝ

private theorem det_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {f : X → M n} (hf : ∀ i j, ContDiffOn ℝ ∞ (fun y => f y i j) S) :
    ContDiffOn ℝ ∞ (fun y => Matrix.det (f y)) S := by
  simp_rw [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hf _ _)

private theorem adjugate_entry_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {f : X → M n} (hf : ∀ i j, ContDiffOn ℝ ∞ (fun y => f y i j) S) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => Matrix.adjugate (f y) i j) S := by
  simp_rw [Matrix.adjugate_apply]
  apply det_contDiff
  intro a b
  simp only [Matrix.updateRow_apply]
  by_cases ha : a = j
  · simp only [ha, ite_true]
    exact contDiffOn_const
  · simp only [ha, ite_false]
    exact hf a b

private theorem inv_entry_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {f : X → M n} (hf : ∀ i j, ContDiffOn ℝ ∞ (fun y => f y i j) S)
    (hdet : ∀ y ∈ S, Matrix.det (f y) ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => (Matrix.inv.inv (f y)) i j) S := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((det_contDiff hf).inv hdet).mul (adjugate_entry_contDiff hf i j)

private noncomputable def densityEntry (i j : Fin (n + n)) (p : M n × M n) : ℝ :=
  (Real.sqrt (Matrix.det p.1) * Real.sqrt (Matrix.det p.2)) *
    Matrix.fromBlocks (Matrix.inv.inv p.1) 0 0 (Matrix.inv.inv p.2) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

private theorem densityEntry_contDiff (i j : Fin (n + n)) :
    ContDiffOn ℝ ∞ (densityEntry i j) {p | 0 < Matrix.det p.1 ∧ 0 < Matrix.det p.2} := by
  let S : Set (M n × M n) := {p | 0 < Matrix.det p.1 ∧ 0 < Matrix.det p.2}
  have h₀ (i j : Fin n) : ContDiffOn ℝ ∞ (fun p : M n × M n => p.1 i j) S :=
    (contDiff_pi.mp (contDiff_pi.mp contDiff_fst i) j).contDiffOn
  have h₁ (i j : Fin n) : ContDiffOn ℝ ∞ (fun p : M n × M n => p.2 i j) S :=
    (contDiff_pi.mp (contDiff_pi.mp contDiff_snd i) j).contDiffOn
  have hSq0 := (det_contDiff h₀).sqrt (fun p (hp : p ∈ S) => hp.1.ne')
  have hSq1 := (det_contDiff h₁).sqrt (fun p (hp : p ∈ S) => hp.2.ne')
  unfold densityEntry
  apply (hSq0.mul hSq1).mul
  rcases finSumFinEquiv.symm i with i' | i' <;> rcases finSumFinEquiv.symm j with j' | j'
  · simpa only [Matrix.fromBlocks_apply₁₁] using inv_entry_contDiff h₀ (fun p hp => hp.1.ne') i' j'
  · simpa only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] using contDiffOn_const (c := (0 : ℝ))
  · simpa only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using contDiffOn_const (c := (0 : ℝ))
  · simpa only [Matrix.fromBlocks_apply₂₂] using inv_entry_contDiff h₁ (fun p hp => hp.2.ne') i' j'

private theorem gm_fderiv_bound (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K)
    {x : E n} (hx : x ∈ C.Ω) (i : Fin 2) :
    let f : E n → M n := fun y a b => C.gm i y a b;
    ContDiffAt ℝ ∞ f x ∧ ‖fderiv ℝ f x‖ ≤ |K 1| := by
  dsimp only
  have hdiff : ContDiffAt ℝ ∞ (fun y a b => C.gm i y a b) x :=
    contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun b =>
      (C.gm_smooth i a b).contDiffAt (C.Ω.isOpen.mem_nhds hx)
  refine ⟨hdiff, ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_⟩
  apply (Matrix.norm_le_iff (mul_nonneg (abs_nonneg _) (norm_nonneg _))).2
  intro a b
  have ha : DifferentiableAt ℝ (fun y => C.gm i y a) x :=
    (contDiffAt_pi.mp hdiff a).differentiableAt (by simp)
  have h := (fderiv ℝ (fun y => C.gm i y a b) x).le_opNorm v
  rw [← norm_iteratedFDeriv_one] at h
  apply le_trans ?_ (mul_le_mul_of_nonneg_right ((hC.1 1 i a b x hx).trans (le_abs_self _)) (norm_nonneg _))
  rw [fderiv_apply ha b, fderiv_apply (hdiff.differentiableAt (by simp)) a] at h
  exact h

/-- Uniform first derivative bound for every entry of the normalized product
density in the actual Euclidean chart. Compactness is on a fixed family of
positive-determinant matrices, not on a family of spatial collars. -/
theorem normalizedProductMatrix_fderiv_bound (K : ℕ → ℝ) :
    ∃ D ≥ 0, ∀ C : Collar n, C.Bounded K → ∀ p : P n, p.1 ∈ C.Ω → p.2 ∈ C.Ω →
      ∀ i j, ‖fderiv ℝ (fun x => normalizedProductMatrix C (PU.peInv x) i j) (PU.pe n p)‖ ≤ D := by
  by_cases hK : 0 < K 0
  · let ρ := (K 0)⁻¹ ^ n
    have hρ : 0 < ρ := by positivity
    let T : Set (M n) := Metric.closedBall 0 (K 0) ∩ {A | ρ ≤ Matrix.det A}
    let S := T ×ˢ T
    have hc : IsCompact T := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_id.matrix_det)
    have hS : IsCompact S := hc.prod hc
    let V : Set (M n × M n) := {p | 0 < Matrix.det p.1 ∧ 0 < Matrix.det p.2}
    have hV : IsOpen V := (isOpen_lt continuous_const continuous_fst.matrix_det).inter
      (isOpen_lt continuous_const continuous_snd.matrix_det)
    have hSV : S ⊆ V := fun p hp => ⟨hρ.trans_le hp.1.2, hρ.trans_le hp.2.2⟩
    have hb (i j : Fin (n + n)) : ∃ D : ℝ, ∀ p ∈ S, ‖fderiv ℝ (densityEntry i j) p‖ ≤ D :=
      hS.exists_bound_of_continuousOn
        (((densityEntry_contDiff i j).continuousOn_fderiv_of_isOpen hV (by simp)).mono hSV)
    choose d hd using hb
    let D₀ := ∑ i : Fin (n + n), ∑ j : Fin (n + n), |d i j|
    have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨D₀ * |K 1| * ‖(PU.pe n).symm.toContinuousLinearMap‖, by positivity,
      fun C hC p hx hy i j => ?_⟩
    have hT (i : Fin 2) (y : E n) (hy : y ∈ C.Ω) : C.gm i y ∈ T := by
      refine ⟨?_, ?_⟩
      · change (fun a b => C.gm i y a b) ∈ Metric.closedBall (0 : M n) (K 0)
        rw [Metric.mem_closedBall, dist_zero_right]
        apply (Matrix.norm_le_iff hK.le).2
        intro a b
        simpa only [norm_iteratedFDeriv_zero] using hC.1 0 i a b y hy
      · exact (metric_determinant_bounds (C.gm_posDef i y hy) (inv_nonneg.2 hK.le)
          (fun v => (original_metric_bounds C hC i hy v).1)
          (fun v => (original_metric_bounds C hC i hy v).2)).1
    let g (p : P n) : M n × M n := ((fun a b => C.gm 0 p.1 a b), (fun a b => C.gm 1 p.2 a b))
    have hgS : g p ∈ S := ⟨hT 0 _ hx, hT 1 _ hy⟩
    have hfd := ((densityEntry_contDiff i j).contDiffAt (hV.mem_nhds (hSV hgS))).differentiableAt (by simp)
    have hg0 := gm_fderiv_bound C hC hx 0
    have hg1 := gm_fderiv_bound C hC hy 1
    have hDp : HasFDerivAt g (((fderiv ℝ (fun y a b => C.gm 0 y a b) p.1).comp (ContinuousLinearMap.fst ℝ (E n) (E n))).prod
        ((fderiv ℝ (fun y a b => C.gm 1 y a b) p.2).comp (ContinuousLinearMap.snd ℝ (E n) (E n)))) p :=
      ((hg0.1.differentiableAt (by simp)).hasFDerivAt.comp p
        (ContinuousLinearMap.fst ℝ (E n) (E n)).hasFDerivAt).prodMk
        ((hg1.1.differentiableAt (by simp)).hasFDerivAt.comp p
          (ContinuousLinearMap.snd ℝ (E n) (E n)).hasFDerivAt)
    have hgd : ‖fderiv ℝ g p‖ ≤ |K 1| := by
      rw [hDp.fderiv]
      apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
      intro v
      rw [ContinuousLinearMap.prod_apply, Prod.norm_def, max_le_iff]
      constructor
      · refine ((fderiv ℝ (fun y a b => C.gm 0 y a b) p.1).le_opNorm v.1).trans ?_
        exact mul_le_mul hg0.2 (norm_fst_le v) (norm_nonneg _) (abs_nonneg _)
      · refine ((fderiv ℝ (fun y a b => C.gm 1 y a b) p.2).le_opNorm v.2).trans ?_
        exact mul_le_mul hg1.2 (norm_snd_le v) (norm_nonneg _) (abs_nonneg _)
    have hδ : ‖fderiv ℝ (densityEntry i j) (g p)‖ ≤ D₀ := by
      refine (hd i j _ hgS).trans ((le_abs_self _).trans ?_)
      exact (Finset.single_le_sum (fun j' _ => abs_nonneg (d i j')) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg (d i' j'))
          (Finset.mem_univ i))
    have hEq : (fun x => normalizedProductMatrix C (PU.peInv x) i j) =
        (densityEntry i j ∘ g) ∘ (PU.pe n).symm := by
      funext x
      rfl
    have hd' (G : P n → ℝ) (hG : DifferentiableAt ℝ G p) :
        fderiv ℝ (G ∘ (PU.pe n).symm) (PU.pe n p) =
          (fderiv ℝ G p).comp (PU.pe n).symm.toContinuousLinearMap := by
      have he := (PU.pe n).symm_apply_apply p
      have hG' : DifferentiableAt ℝ G ((PU.pe n).symm (PU.pe n p)) := by rwa [he]
      rw [(hG'.hasFDerivAt.comp _ (PU.pe n).symm.hasFDerivAt).fderiv, he]
    rw [hEq, hd' _ (hfd.comp p hDp.differentiableAt),
      (hfd.hasFDerivAt.comp p hDp.differentiableAt.hasFDerivAt).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hδ hgd (norm_nonneg _) hD₀)) (norm_nonneg _))
  · exact ⟨0, le_rfl, fun C hC => (hK (D4Local.K0_pos C hC)).elim⟩


/-- The actual normalized product metric density is smooth on the chart. -/
theorem normalizedProductMatrix_contDiffOn (C : Collar n) (i j : Fin (n + n)) :
    ContDiffOn ℝ ∞ (fun x => normalizedProductMatrix C (PU.peInv x) i j)
      {x | (PU.peInv x).1 ∈ C.Ω ∧ (PU.peInv x).2 ∈ C.Ω} := by
  let S : Set (P n) := (C.Ω : Set (E n)) ×ˢ (C.Ω : Set (E n))
  let g (p : P n) : M n × M n :=
    ((fun a b => C.gm 0 p.1 a b), (fun a b => C.gm 1 p.2 a b))
  have hg : ContDiffOn ℝ ∞ g S := by
    apply ContDiffOn.prodMk
    · exact contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b =>
        (C.gm_smooth 0 a b).comp contDiffOn_fst (fun p hp => hp.1)
    · exact contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b =>
        (C.gm_smooth 1 a b).comp contDiffOn_snd (fun p hp => hp.2)
  have hmap : MapsTo g S {p | 0 < Matrix.det p.1 ∧ 0 < Matrix.det p.2} :=
    fun p hp => ⟨(C.gm_posDef 0 p.1 hp.1).det_pos, (C.gm_posDef 1 p.2 hp.2).det_pos⟩
  exact ((densityEntry_contDiff i j).comp hg hmap).comp (PU.pe n).symm.contDiff.contDiffOn
    (fun p hp => hp)

/-- Extend the density entries smoothly around a compact transition test
support. The extension agrees on a neighborhood, preserving its first jets. -/
theorem normalizedProductMatrix_extension (C : Collar n) {Q : Set (E (n + n))}
    (hQ : IsCompact Q) (hQΩ : ∀ x ∈ Q, (PU.peInv x).1 ∈ C.Ω ∧ (PU.peInv x).2 ∈ C.Ω) :
    ∃ A : E (n + n) → Matrix (Fin (n + n)) (Fin (n + n)) ℝ,
      (∀ i j, ContDiff ℝ ∞ (fun y => A y i j)) ∧
      ∀ x ∈ Q, A =ᶠ[𝓝 x] (fun y => normalizedProductMatrix C (PU.peInv y)) := by
  let V : Set (E (n + n)) := {x | (PU.peInv x).1 ∈ C.Ω ∧ (PU.peInv x).2 ∈ C.Ω}
  have hV : IsOpen V := (C.Ω.isOpen.prod C.Ω.isOpen).preimage (PU.pe n).symm.continuous
  have hExt (i j : Fin (n + n)) : ∃ f : E (n+n) → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x ∈ Q, f =ᶠ[𝓝 x] (fun y => normalizedProductMatrix C (PU.peInv y) i j) := by
    obtain ⟨f, hf, -, -, -, heq⟩ := (normalizedProductMatrix_contDiffOn C i j).exists_contDiff_eventuallyEq_on_isCompact hQ hV hQΩ
    exact ⟨f, hf, heq⟩
  choose f hf hfe using hExt
  refine ⟨fun y i j => f i j y, hf, fun x hx => ?_⟩
  have heq := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hfe i j x hx
  filter_upwards [heq] with y hy
  exact funext fun i => funext fun j => hy i j

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.normalizedProductMatrix_fderiv_bound

#print axioms LocalCalderon.Thm21.Geom.Trace.normalizedProductMatrix_contDiffOn
#print axioms LocalCalderon.Thm21.Geom.Trace.normalizedProductMatrix_extension
