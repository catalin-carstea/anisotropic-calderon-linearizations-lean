module

public import Proof.LocalCalderon.GlobalCapLocal
import Mathlib

/-! # C2/C3, steps B and C: local push-forward and gluing by a partition of unity -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.Cap
open Set Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, LocalCalderon.E n)

/-- **Step B.** Push-forward of a field near `emb x`, given an extension `ã` of its chart
representative at `x` across the face. -/
theorem exists_local_push (Pb : PullOp n W) {s : M → W} {Γ : Set M} (c : Cap n Γ) (x : M)
    {ã : LocalCalderon.E n → W} (hã : ContDiff ℝ ∞ ã) {N : Set (LocalCalderon.E n)}
    (hN : N ∈ 𝓝 (extChartAt J x x))
    (hEq : ∀ z ∈ N, z ∈ (extChartAt J x).target → ã z = fieldRep Pb s x z) :
    ∃ O : Set M, IsOpen O ∧ c.emb x ∈ O ∧ ∃ Ψ : M → LocalCalderon.E n,
      ContMDiffOn J Ie ∞ Ψ O ∧ (∀ y ∈ O, Ψ y ∈ N) ∧
      (∀ y ∈ O, Function.Injective (mfderiv J Ie Ψ y)) ∧
      SmoothOn Pb (pullField Pb ã Ψ) O ∧
      ∀ x', c.emb x' ∈ O → Pb.P (mfderiv J J c.emb x') (pullField Pb ã Ψ (c.emb x')) = s x' := by
  obtain ⟨O, hO, hxO, Ψ, hΨ, hΨN, hinj, hprop⟩ := exists_local_inverse c x hN
  refine ⟨O, hO, hxO, Ψ, hΨ, hΨN, hinj, smoothOn_pullField Pb hã hO hΨ, fun x' hx' => ?_⟩
  obtain ⟨hsrc, hval, hder⟩ := hprop x' hx'
  have hN' : extChartAt J x x' ∈ N := hval ▸ hΨN _ hx'
  have htgt : extChartAt J x x' ∈ (extChartAt J x).target := (extChartAt J x).map_source hsrc
  simp only [pullField]
  calc _ = Pb.P ((mfderiv J Ie Ψ (c.emb x')).comp (mfderiv J J c.emb x'))
        (ã (Ψ (c.emb x'))) := (Pb.comp _ _ _).symm
    _ = Pb.P (mfderiv J Ie (extChartAt J x) x') (fieldRep Pb s x (extChartAt J x x')) := by
        rw [hder, hval, hEq _ hN' htgt]
    _ = s x' := pull_fieldRep Pb s x hsrc

/-- **Step C.** Gluing finitely many local fields covering a compact set `K` with a background
field `s₀`, by a smooth partition of unity. -/
theorem exists_glue [CompactSpace M] (Pb : PullOp n W) {K : Set M} (hK : IsCompact K)
    (O : M → Set M) (hO : ∀ x, IsOpen (O x)) (hcov : K ⊆ ⋃ x, O x)
    (S : M → M → W) (hS : ∀ x, SmoothOn Pb (S x) (O x)) (s₀ : M → W)
    (hs₀ : SmoothOn Pb s₀ univ) :
    ∃ (t : Finset M) (ρ : SmoothPartitionOfUnity (Option t) J M univ),
      (∀ k : t, tsupport (ρ (some k)) ⊆ O k) ∧ tsupport (ρ none) ⊆ Kᶜ ∧
      SmoothOn Pb (fun y => ρ none y • s₀ y + ∑ k : t, ρ (some k) y • S k y) univ := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover O hO hcov
  let U : Option t → Set M := fun i => match i with
    | none => Kᶜ
    | some k => O k
  have hUo : ∀ i, IsOpen (U i) := by
    intro i; cases i with
    | none => exact hK.isClosed.isOpen_compl
    | some k => exact hO k
  have hUcov : univ ⊆ ⋃ i, U i := by
    intro y _
    by_cases hy : y ∈ K
    · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp (ht hy)
      exact mem_iUnion.mpr ⟨some ⟨k, hk⟩, hyk⟩
    · exact mem_iUnion.mpr ⟨none, hy⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := J) isClosed_univ U hUo hUcov
  refine ⟨t, ρ, fun k => hρ (some k), hρ none, ?_⟩
  refine smoothOn_add Pb (smoothOn_smul Pb (ρ none).contMDiff isOpen_univ hs₀ (subset_univ _))
    (smoothOn_sum Pb Finset.univ fun k _ => ?_)
  exact (smoothOn_smul Pb (ρ (some k)).contMDiff (hO k) (hS k) (hρ (some k))).mono (subset_univ _)

/-- The glued field pulls back correctly at points of `K`. -/
theorem glue_pull (Pb : PullOp n W) {K : Set M} {t : Finset M}
    (ρ : SmoothPartitionOfUnity (Option t) J M univ) (hnone : tsupport (ρ none) ⊆ Kᶜ)
    (S : M → M → W) (s₀ : M → W) {y : M} (hy : y ∈ K)
    (Lin : LocalCalderon.E n →L[ℝ] LocalCalderon.E n) (w : W)
    (H : ∀ k : t, ρ (some k) y ≠ 0 → Pb.P Lin (S k y) = w) :
    Pb.P Lin (ρ none y • s₀ y + ∑ k : t, ρ (some k) y • S k y) = w := by
  classical
  have h0 : ρ none y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnone h hy)
  have hsum : ρ none y + ∑ k : t, ρ (some k) y = 1 := by
    have h := ρ.sum_eq_one (mem_univ y)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_option] at h
    exact h
  rw [h0, zero_add] at hsum
  rw [h0, zero_smul, zero_add, map_sum]
  calc ∑ k : t, Pb.P Lin (ρ (some k) y • S k y) = ∑ k : t, ρ (some k) y • w := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul]
        by_cases hk : ρ (some k) y = 0
        · rw [hk, zero_smul, zero_smul]
        · rw [H k hk]
    _ = w := by rw [← Finset.sum_smul, hsum, one_smul]

end LocalCalderon.Global.Cap
