module

public import Proof.LocalCalderon.TransportGlue
public import Proof.LocalCalderon.TransportMult
public import Proof.LocalCalderon.WeakGreenHalf
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-! # T1, piece B3 (tools): linear vanishing at the face, and gluing `ByParts` from two pieces. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.T1Div
open Set MeasureTheory Filter TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

/-- A function smooth on a relatively open `R` and vanishing on the face part of `R` vanishes
linearly in `y 0` on compact subsets of `R`. -/
theorem exists_lip_of_vanish_face {R : Set (E n)} (hR : RelOpen R) {ψ : E n → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ R) (h0 : ∀ y ∈ R, y 0 = 0 → ψ y = 0) {K : Set (E n)}
    (hK : IsCompact K) (hKR : K ⊆ R) : ∃ L : ℝ, ∀ y ∈ K, ‖ψ y‖ ≤ L * y 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hR' := hR
  obtain ⟨O, hO, rfl⟩ := hR
  obtain ⟨ζ, hζ, hζ1, hζc, hζO, -⟩ :=
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E (m + 1)) hK hO
      (hKR.trans inter_subset_left)
  have hζ' : ContDiff ℝ ∞ ζ := contMDiff_iff_contDiff.mp hζ
  obtain ⟨Ψ, hΨ, hΨc, -, hΨe⟩ := exists_test_mul hR' hψ hζ' hζc
    (fun y hy => ⟨hζO hy.1, hy.2⟩)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hΨc hΨ (by simp)
  refine ⟨C, fun y hy => ?_⟩
  have hyH : 0 ≤ y 0 := by
    have := (hKR hy).2; rwa [mem_range_iff] at this
  set y' : E (m + 1) := y - (y 0) • axis 0 with hy'
  have hy'0 : y' 0 = 0 := by simp [hy', axis]
  have hy'H : y' ∈ range (𝓡∂ (m + 1)) := mem_range_iff.mpr (by rw [hy'0])
  have hΨy' : Ψ y' = 0 := by
    rw [hΨe hy'H]
    by_cases hyR : y' ∈ O ∩ range (𝓡∂ (m + 1))
    · simp [h0 y' hyR hy'0]
    · have : ζ y' = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyR ⟨hζO h, hy'H⟩)
      simp [this]
  have hΨy : Ψ y = ψ y := by
    rw [hΨe (hKR hy).2]
    show ζ y * ψ y = ψ y
    rw [hζ1.self_of_nhdsSet y hy, one_mul]
  have hd : dist y y' = y 0 := by
    rw [dist_eq_norm, hy']
    simp [norm_smul, abs_of_nonneg hyH, axis]
  have := hC.dist_le_mul y y'
  rw [hΨy, hΨy', hd, Real.dist_eq, sub_zero] at this
  simpa using this

/-- Generic-codomain version of `byParts_of_local`. -/
theorem byParts_of_local' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : Set (E n)} (hT : RelOpen T) {f v : E n → F} {i : Fin n}
    (h : ∀ y ∈ T, ∃ r : ℝ, 0 < r ∧
      TauCeti.HasWeakLineDerivOn volume ⟨ball y r, isOpen_ball⟩ (T.indicator f) (T.indicator v)
        (axis i)) : ByParts T i f v := by
  obtain ⟨O, hO, rfl⟩ := hT
  refine byParts_of_hasWeakLineDerivOn_ghost hO ?_
  rw [TauCeti.hasWeakLineDerivOn_iff_locally]
  intro x hx
  by_cases hx0 : 0 ≤ x 0
  · have hxT : x ∈ O ∩ range (𝓡∂ n) := by
      refine ⟨?_, mem_range_iff.mpr hx0⟩
      rcases hx with hx | hx
      · exact hx
      · exact absurd hx (not_lt.mpr hx0)
    obtain ⟨r, hr, hw⟩ := h x hxT
    exact ⟨⟨ball x r, isOpen_ball⟩, mem_ball_self hr, hw⟩
  · have hx0' : x 0 < 0 := not_le.mp hx0
    refine ⟨⟨{y | y 0 < 0}, isOpen_lt_zero⟩, hx0', ?_⟩
    have hz : ∀ z : E n, z 0 < 0 → (O ∩ range (𝓡∂ n)).indicator f z = 0 ∧
        (O ∩ range (𝓡∂ n)).indicator v z = 0 := by
      intro z hz
      have : z ∉ O ∩ range (𝓡∂ n) := fun hzm => absurd (mem_range_iff.mp hzm.2) (not_le.mpr hz)
      simp [this]
    have hm : MeasurableSet {y : E n | y 0 < 0} := isOpen_lt_zero.measurableSet
    refine ((TauCeti.hasWeakLineDerivOn_zero (μ := (volume : Measure (E n)))
      (Ω := ⟨{y | y 0 < 0}, isOpen_lt_zero⟩) (F := F) (v := axis i)).congr_ae ?_).congr_ae_deriv ?_
    · exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun z hz' => by
        simp [(hz z hz').1])
    · exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun z hz' => by
        simp [(hz z hz').2])

/-- **Gluing.** `ByParts` on two relatively open pieces covering `T` gives `ByParts` on `T`. -/
theorem byParts_glue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T R₁ R₂ : Set (E n)} (hT : RelOpen T) (h₁ : RelOpen R₁) (h₂ : RelOpen R₂)
    (hs₁ : R₁ ⊆ T) (hs₂ : R₂ ⊆ T) (hcov : T ⊆ R₁ ∪ R₂) {i : Fin n} {f v : E n → F}
    (hf₁ : LocalL2 R₁ f) (hv₁ : LocalL2 R₁ v) (hf₂ : LocalL2 R₂ f) (hv₂ : LocalL2 R₂ v)
    (b₁ : ByParts R₁ i f v) (b₂ : ByParts R₂ i f v) : ByParts T i f v := by
  have key : ∀ {R : Set (E n)}, RelOpen R → R ⊆ T → LocalL2 R f → LocalL2 R v →
      ByParts R i f v → ∀ y ∈ R, ∃ r : ℝ, 0 < r ∧
        TauCeti.HasWeakLineDerivOn volume ⟨ball y r, isOpen_ball⟩ (T.indicator f)
          (T.indicator v) (axis i) := by
    intro R hR hRT hf hv hb y hy
    have hTH := hT.subset_range
    obtain ⟨O, hO, rfl⟩ := hR
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO y hy.1
    have g := hasWeakLineDerivOn_ghost hO hf hv hb
    have hle : (⟨ball y r, isOpen_ball⟩ : Opens (E n)) ≤ ghostOpen hO := fun z hz => Or.inl (hrO hz)
    have g2 := g.mono hle
    have hm : MeasurableSet (ball y r) := isOpen_ball.measurableSet
    have hind : ∀ z ∈ ball y r, (O ∩ range (𝓡∂ n)).indicator f z = T.indicator f z ∧
        (O ∩ range (𝓡∂ n)).indicator v z = T.indicator v z := by
      intro z hz
      by_cases hzH : z ∈ range (𝓡∂ n)
      · have h1 : z ∈ O ∩ range (𝓡∂ n) := ⟨hrO hz, hzH⟩
        simp [indicator_of_mem h1, indicator_of_mem (hRT h1)]
      · have h1 : z ∉ O ∩ range (𝓡∂ n) := fun h => hzH h.2
        have h2 : z ∉ T := fun h => hzH (hTH h)
        simp [indicator_of_notMem h1, indicator_of_notMem h2]
    refine ⟨r, hr, (g2.congr_ae ?_).congr_ae_deriv ?_⟩
    · exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun z hz => (hind z hz).1)
    · exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun z hz => (hind z hz).2)
  refine byParts_of_local' hT fun y hy => ?_
  rcases hcov hy with h | h
  · exact key h₁ hs₁ hf₁ hv₁ b₁ y h
  · exact key h₂ hs₂ hf₂ hv₂ b₂ y h

theorem byParts_finsetSum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : Set (E n)} (hT : RelOpen T) {i : Fin n} {ι : Type*} (s : Finset ι)
    {f v : ι → E n → F} (hf : ∀ a ∈ s, LocalL2 T (f a)) (hv : ∀ a ∈ s, LocalL2 T (v a))
    (h : ∀ a ∈ s, ByParts T i (f a) (v a)) :
    ByParts T i (fun y => ∑ a ∈ s, f a y) (fun y => ∑ a ∈ s, v a y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro φ _ _ _
    simp
  | insert b s hb ih =>
    have h1 := byParts_add hT (hf b (Finset.mem_insert_self b s))
      (LocalL2.sum s fun a ha => hf a (Finset.mem_insert_of_mem ha))
      (hv b (Finset.mem_insert_self b s))
      (LocalL2.sum s fun a ha => hv a (Finset.mem_insert_of_mem ha))
      (h b (Finset.mem_insert_self b s))
      (ih (fun a ha => hf a (Finset.mem_insert_of_mem ha))
        (fun a ha => hv a (Finset.mem_insert_of_mem ha))
        (fun a ha => h a (Finset.mem_insert_of_mem ha)))
    simpa only [Finset.sum_insert hb] using h1

end LocalCalderon.T1Div
