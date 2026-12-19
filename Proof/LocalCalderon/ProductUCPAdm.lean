module

public import Proof.LocalCalderon.ProductUCPSum
import Mathlib

/-! Node A2 support: admissibility of the sum operator on `E (n+n)`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PU
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21.IH
open scoped ContDiff Topology Matrix

variable {n : ℕ}

theorem blkM_ll {α : Type*} [Zero α] (A B : Matrix (Fin n) (Fin n) α) (i k : Fin n) :
    blkM A B (Fin.castAdd n i) (Fin.castAdd n k) = A i k := by
  simp [blkM, finSumFinEquiv_symm_apply_castAdd, blkF]

theorem blkM_lr {α : Type*} [Zero α] (A B : Matrix (Fin n) (Fin n) α) (i k : Fin n) :
    blkM A B (Fin.castAdd n i) (Fin.natAdd n k) = 0 := by
  have := blkM_apply A B (Sum.inl i) (Sum.inr k)
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at this
  rw [this]; rfl

theorem blkM_rl {α : Type*} [Zero α] (A B : Matrix (Fin n) (Fin n) α) (i k : Fin n) :
    blkM A B (Fin.natAdd n i) (Fin.castAdd n k) = 0 := by
  have := blkM_apply A B (Sum.inr i) (Sum.inl k)
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at this
  rw [this]; rfl

theorem blkM_rr {α : Type*} [Zero α] (A B : Matrix (Fin n) (Fin n) α) (i k : Fin n) :
    blkM A B (Fin.natAdd n i) (Fin.natAdd n k) = B i k := by
  have := blkM_apply A B (Sum.inr i) (Sum.inr k)
  simp only [finSumFinEquiv_apply_right] at this
  rw [this]; rfl

theorem blkM_posDef {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (blkM A B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext I K
    refine Fin.addCases (fun i => ?_) (fun i => ?_) I <;>
      refine Fin.addCases (fun k => ?_) (fun k => ?_) K
    · simp only [Matrix.conjTranspose_apply]
      rw [blkM_ll, blkM_ll]; exact hA.1.apply i k
    · simp only [Matrix.conjTranspose_apply]
      rw [blkM_lr, blkM_rl]; simp
    · simp only [Matrix.conjTranspose_apply]
      rw [blkM_lr, blkM_rl]; simp
    · simp only [Matrix.conjTranspose_apply]
      rw [blkM_rr, blkM_rr]; exact hB.1.apply i k
  · intro x hx
    set u : Fin n → ℝ := fun i => x (Fin.castAdd n i)
    set v : Fin n → ℝ := fun i => x (Fin.natAdd n i)
    have key : star x ⬝ᵥ (blkM A B *ᵥ x) = star u ⬝ᵥ (A *ᵥ u) + star v ⬝ᵥ (B *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_add,
        blkM_ll, blkM_lr, blkM_rl, blkM_rr, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
        mul_add, Finset.mul_sum, u, v]
    rw [key]
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv
        apply hx
        funext I
        refine Fin.addCases (fun i => ?_) (fun i => ?_) I
        · exact congrFun hu i
        · exact congrFun hv i
      have : star u ⬝ᵥ (A *ᵥ u) = 0 := by simp [hu]
      rw [this, zero_add]
      exact hB.dotProduct_mulVec_pos hv
    · have h1 := hA.dotProduct_mulVec_pos hu
      by_cases hv : v = 0
      · have : star v ⬝ᵥ (B *ᵥ v) = 0 := by simp [hv]
        rw [this, add_zero]; exact h1
      · exact add_pos h1 (hB.dotProduct_mulVec_pos hv)

theorem contDiffOn_blkM {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {Ω' : Set (E (n + n))}
    {A B : E (n + n) → Matrix (Fin n) (Fin n) α}
    (hA : ∀ i k, ContDiffOn ℝ ∞ (fun w => A w i k) Ω')
    (hB : ∀ i k, ContDiffOn ℝ ∞ (fun w => B w i k) Ω') (I K : Fin (n + n)) :
    ContDiffOn ℝ ∞ (fun w => blkM (A w) (B w) I K) Ω' := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) I <;>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) K
  · simp only [blkM_ll]; exact hA i k
  · simp only [blkM_lr]; exact contDiffOn_const
  · simp only [blkM_rl]; exact contDiffOn_const
  · simp only [blkM_rr]; exact hB i k

theorem pe_symm_measurePreserving : MeasurePreserving (pe n).symm volume volume :=
  MeasurePreserving.symm (e := (pe n).toHomeomorph.toMeasurableEquiv) pe_measurePreserving

theorem proj1_qmp : QuasiMeasurePreserving (proj1 : E (n + n) → E n) volume volume :=
  (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (E n)))
    (ν := (volume : Measure (E n)))).comp pe_symm_measurePreserving.quasiMeasurePreserving

theorem proj2_qmp : QuasiMeasurePreserving (proj2 : E (n + n) → E n) volume volume :=
  (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (E n)))
    (ν := (volume : Measure (E n)))).comp pe_symm_measurePreserving.quasiMeasurePreserving

theorem contDiff_proj1 : ContDiff ℝ ∞ (proj1 : E (n + n) → E n) :=
  contDiff_fst.comp (pe n).symm.contDiff

theorem contDiff_proj2 : ContDiff ℝ ∞ (proj2 : E (n + n) → E n) :=
  contDiff_snd.comp (pe n).symm.contDiff

theorem memLp_top_comp {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [T2Space X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {U : Set (E n)} {g : E n → ℂ}
    (hg : LInfLoc U g) (π : X → E n) (hπc : Continuous π) (hπ : QuasiMeasurePreserving π μ volume)
    {K : Set X} (hKc : IsCompact K) (hKU : ∀ w ∈ K, π w ∈ U) :
    MemLp (fun w => g (π w)) ⊤ (μ.restrict K) := by
  have hK1c : IsCompact (π '' K) := hKc.image hπc
  have hK1U : π '' K ⊆ U := by rintro _ ⟨w, hw, rfl⟩; exact hKU w hw
  have hm := hg _ hK1U hK1c
  have hK1m : MeasurableSet (π '' K) := hK1c.isClosed.measurableSet
  have hmono : μ.restrict K ≤ μ.restrict (π ⁻¹' (π '' K)) :=
    Measure.restrict_mono (subset_preimage_image π K) le_rfl
  have hfin : eLpNormEssSup g (volume.restrict (π '' K)) ≠ ⊤ := by
    have := hm.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable] at this
    exact this.ne
  have hae : ∀ᵐ x ∂(volume.restrict (π '' K)),
      ‖g x‖ ≤ (eLpNormEssSup g (volume.restrict (π '' K))).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume.restrict (π '' K))] with x hx
    have := ENNReal.toReal_mono hfin hx
    simpa using this
  have hq : QuasiMeasurePreserving π (μ.restrict (π ⁻¹' (π '' K)))
      (volume.restrict (π '' K)) :=
    ⟨hπc.measurable.aemeasurable, by
      rw [← Measure.restrict_map hπc.measurable hK1m]
      exact hπ.absolutelyContinuous.restrict _⟩
  have haem : AEStronglyMeasurable (fun w => g (π w)) (μ.restrict K) :=
    ((hm.aestronglyMeasurable.comp_quasiMeasurePreserving hq)).mono_measure hmono
  have hae' : ∀ᵐ w ∂(μ.restrict K),
      ‖g (π w)‖ ≤ (eLpNormEssSup g (volume.restrict (π '' K))).toReal :=
    ae_mono hmono (hq.ae hae)
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  exact MemLp.of_bound haem _ hae'

theorem lInfLoc_comp_proj {U : Set (E n)} {g : E n → ℂ} (hg : LInfLoc U g)
    (π : E (n + n) → E n) (hπc : Continuous π) (hπ : QuasiMeasurePreserving π volume volume)
    {Ω' : Set (E (n + n))} (hΩ' : ∀ w ∈ Ω', π w ∈ U) : LInfLoc Ω' (fun w => g (π w)) :=
  fun _ hKΩ hKc => memLp_top_comp hg π hπc hπ hKc (fun w hw => hΩ' w (hKΩ hw))

theorem vcat_ll {α : Type*} (u v : Fin n → α) (i : Fin n) : vcat u v (Fin.castAdd n i) = u i := by
  have := vcat_apply u v (Sum.inl i)
  simp only [finSumFinEquiv_apply_left] at this
  rw [this]; rfl

theorem vcat_rr {α : Type*} (u v : Fin n → α) (i : Fin n) : vcat u v (Fin.natAdd n i) = v i := by
  have := vcat_apply u v (Sum.inr i)
  simp only [finSumFinEquiv_apply_right] at this
  rw [this]; rfl

theorem SumOp_elliptic (N₁ N₂ : Op n) (m₁ m₂ : E n → Matrix (Fin n) (Fin n) ℝ)
    {U₁ U₂ : Set (E n)} {Ω' : Set (E (n + n))}
    (hΩ₁ : ∀ w ∈ Ω', proj1 w ∈ U₁) (hΩ₂ : ∀ w ∈ Ω', proj2 w ∈ U₂)
    (hm₁ : SmoothElliptic U₁ m₁) (hm₂ : SmoothElliptic U₂ m₂)
    (hN₁ : ∀ x ∈ U₁, N₁.a x = cplx (m₁ x)) (hN₂ : ∀ x ∈ U₂, N₂.a x = cplx (m₂ x)) :
    ∃ m : E (n + n) → Matrix (Fin (n + n)) (Fin (n + n)) ℝ, SmoothElliptic Ω' m ∧
      ∀ w ∈ Ω', (SumOp N₁ N₂).a w = cplx (m w) := by
  refine ⟨fun w => blkM (m₁ (proj1 w)) (m₂ (proj2 w)), ⟨?_, ?_⟩, ?_⟩
  · intro I K
    exact contDiffOn_blkM (A := fun w => m₁ (proj1 w)) (B := fun w => m₂ (proj2 w))
      (fun i k => (hm₁.1 i k).comp contDiff_proj1.contDiffOn (fun w hw => hΩ₁ w hw))
      (fun i k => (hm₂.1 i k).comp contDiff_proj2.contDiffOn (fun w hw => hΩ₂ w hw)) I K
  · intro w hw
    exact blkM_posDef (hm₁.2 _ (hΩ₁ w hw)) (hm₂.2 _ (hΩ₂ w hw))
  · intro w hw
    ext I K
    refine Fin.addCases (fun i => ?_) (fun i => ?_) I <;>
      refine Fin.addCases (fun k => ?_) (fun k => ?_) K
    · show blkM (N₁.a (proj1 w)) (N₂.a (proj2 w)) (Fin.castAdd n i) (Fin.castAdd n k) =
        ((blkM (m₁ (proj1 w)) (m₂ (proj2 w)) (Fin.castAdd n i) (Fin.castAdd n k) : ℝ) : ℂ)
      rw [blkM_ll, blkM_ll, hN₁ _ (hΩ₁ w hw)]; rfl
    · show blkM (N₁.a (proj1 w)) (N₂.a (proj2 w)) (Fin.castAdd n i) (Fin.natAdd n k) =
        ((blkM (m₁ (proj1 w)) (m₂ (proj2 w)) (Fin.castAdd n i) (Fin.natAdd n k) : ℝ) : ℂ)
      rw [blkM_lr, blkM_lr]; simp
    · show blkM (N₁.a (proj1 w)) (N₂.a (proj2 w)) (Fin.natAdd n i) (Fin.castAdd n k) =
        ((blkM (m₁ (proj1 w)) (m₂ (proj2 w)) (Fin.natAdd n i) (Fin.castAdd n k) : ℝ) : ℂ)
      rw [blkM_rl, blkM_rl]; simp
    · show blkM (N₁.a (proj1 w)) (N₂.a (proj2 w)) (Fin.natAdd n i) (Fin.natAdd n k) =
        ((blkM (m₁ (proj1 w)) (m₂ (proj2 w)) (Fin.natAdd n i) (Fin.natAdd n k) : ℝ) : ℂ)
      rw [blkM_rr, blkM_rr, hN₂ _ (hΩ₂ w hw)]; rfl

theorem SumOp_smooth (N₁ N₂ : Op n) {U₁ U₂ : Set (E n)} {Ω' : Set (E (n + n))}
    (hΩ₁ : ∀ w ∈ Ω', proj1 w ∈ U₁) (hΩ₂ : ∀ w ∈ Ω', proj2 w ∈ U₂)
    (ha₁ : ∀ i k, ContDiffOn ℝ ∞ (fun x => N₁.a x i k) U₁)
    (hb₁ : ∀ i, ContDiffOn ℝ ∞ (fun x => N₁.b x i) U₁) (hc₁ : LInfLoc U₁ N₁.c)
    (ha₂ : ∀ i k, ContDiffOn ℝ ∞ (fun x => N₂.a x i k) U₂)
    (hb₂ : ∀ i, ContDiffOn ℝ ∞ (fun x => N₂.b x i) U₂) (hc₂ : LInfLoc U₂ N₂.c) :
    (∀ i k, ContDiffOn ℝ ∞ (fun w => (SumOp N₁ N₂).a w i k) Ω') ∧
      (∀ i, ContDiffOn ℝ ∞ (fun w => (SumOp N₁ N₂).b w i) Ω') ∧ LInfLoc Ω' (SumOp N₁ N₂).c := by
  have c1 : ∀ {g : E n → ℂ}, ContDiffOn ℝ ∞ g U₁ → ContDiffOn ℝ ∞ (fun w => g (proj1 w)) Ω' :=
    fun h => h.comp contDiff_proj1.contDiffOn (fun w hw => hΩ₁ w hw)
  have c2 : ∀ {g : E n → ℂ}, ContDiffOn ℝ ∞ g U₂ → ContDiffOn ℝ ∞ (fun w => g (proj2 w)) Ω' :=
    fun h => h.comp contDiff_proj2.contDiffOn (fun w hw => hΩ₂ w hw)
  refine ⟨?_, ?_, ?_⟩
  · intro I K
    exact contDiffOn_blkM (A := fun w => N₁.a (proj1 w)) (B := fun w => N₂.a (proj2 w))
      (fun i k => c1 (ha₁ i k)) (fun i k => c2 (ha₂ i k)) I K
  · intro I
    refine Fin.addCases (fun i => ?_) (fun i => ?_) I
    · show ContDiffOn ℝ ∞ (fun w => vcat (N₁.b (proj1 w)) (N₂.b (proj2 w)) (Fin.castAdd n i)) Ω'
      simp only [vcat_ll]; exact c1 (hb₁ i)
    · show ContDiffOn ℝ ∞ (fun w => vcat (N₁.b (proj1 w)) (N₂.b (proj2 w)) (Fin.natAdd n i)) Ω'
      simp only [vcat_rr]; exact c2 (hb₂ i)
  · exact LInfLoc.add' (lInfLoc_comp_proj hc₁ proj1 contDiff_proj1.continuous proj1_qmp hΩ₁)
      (lInfLoc_comp_proj hc₂ proj2 contDiff_proj2.continuous proj2_qmp hΩ₂)

end LocalCalderon.Thm21.PU
