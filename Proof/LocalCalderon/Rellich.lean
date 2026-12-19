module

public import Proof.LocalCalderon.DirichletDefs
public import Proof.LocalCalderon.RellichPiece
import Mathlib

/-! Rellich compactness on a compact manifold with boundary: assembly of the chart pieces. -/

@[expose] public section
noncomputable section
namespace LocalCalderon
open Set MeasureTheory Filter Metric
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ n

/-- A finite cover by cutoff chart pieces, with the transfer constants. -/
structure Cover (g : Metric n M) (μ : Measure M) where
  t : Finset M
  χ : M → E n → ℝ
  r : M → ℝ
  ok : ∀ p, CutoffOK p (χ p) (r p)
  B : M → ℝ≥0∞
  hB : ∀ p, B p ≠ ⊤
  bound : ∀ (p : M) (f : M → ℂ), AEStronglyMeasurable f μ →
    AEStronglyMeasurable (f ∘ (extChartAt J p).symm) (volume.restrict (tsupport (χ p) ∩ hs n)) →
    eLpNorm (fun x => psi p (χ p) x • f x) 2 μ ≤
      B p * eLpNorm (zext (χ p) (f ∘ (extChartAt J p).symm)) 2 volume
  cover : ∀ x : M, ∃ p ∈ t, x ∈ (extChartAt J p).source ∧
    extChartAt J p x ∈ closedBall (extChartAt J p p) (r p)

theorem exists_cover [CompactSpace M] (g : Metric n M) {μ : Measure M} (hμ : MetricVolume g μ) :
    Nonempty (Cover g μ) := by
  choose χ r ok using fun p : M => exists_cutoff (n := n) p
  choose B hB bound using fun p : M => transfer_eLpNorm g hμ p (ok p)
  let W : M → Set M := fun p => (extChartAt J p).source ∩ extChartAt J p ⁻¹' ball (extChartAt J p p) (r p)
  have hW : ∀ p, W p ∈ 𝓝 p := fun p =>
    inter_mem ((isOpen_extChartAt_source (I := J) p).mem_nhds (mem_extChartAt_source (I := J) p))
      ((continuousAt_extChartAt (I := J) p).preimage_mem_nhds
        (ball_mem_nhds _ (ok p).rpos))
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover W (fun p _ => hW p)
  refine ⟨⟨t, χ, r, ok, B, hB, bound, fun x => ?_⟩⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact ⟨p, hp, hxp.1, ball_subset_closedBall hxp.2⟩

namespace Cover

variable {g : Metric n M} {μ : Measure M} (cov : Cover g μ)

theorem psi_eq_one {p : M} {x : M} (hx : x ∈ (extChartAt J p).source)
    (hb : extChartAt J p x ∈ closedBall (extChartAt J p p) (cov.r p)) : psi p (cov.χ p) x = 1 := by
  unfold psi
  rw [indicator_of_mem hx]
  exact (cov.ok p).one _ hb

theorem aesm (hμ : MetricVolume g μ) {f : M → ℂ}
    (hchart : ∀ p, AEStronglyMeasurable (f ∘ (extChartAt J p).symm)
      (volume.restrict (tsupport (cov.χ p) ∩ hs n))) : AEStronglyMeasurable f μ := by
  have hP : ∀ p : M, AEStronglyMeasurable f
      (μ.restrict ((extChartAt J p).symm '' (tsupport (cov.χ p) ∩ hs n))) := fun p =>
    aestronglyMeasurable_of_chart hμ p ((cov.ok p).compact.inter_right isClosed_hs)
      (cov.ok p).subT (hchart p)
  have h1 : AEStronglyMeasurable f
      (μ.restrict (⋃ p : cov.t, (extChartAt J p.1).symm '' (tsupport (cov.χ p.1) ∩ hs n))) :=
    AEStronglyMeasurable.iUnion fun p => hP p.1
  have hsub : (univ : Set M) ⊆
      ⋃ p : cov.t, (extChartAt J p.1).symm '' (tsupport (cov.χ p.1) ∩ hs n) := by
    intro x _
    obtain ⟨p, hp, hxs, hxb⟩ := cov.cover x
    refine mem_iUnion.2 ⟨⟨p, hp⟩, extChartAt J p x, ⟨?_, ?_⟩, (extChartAt J p).left_inv hxs⟩
    · have h1 : (cov.χ p) (extChartAt J p x) = 1 := (cov.ok p).one _ hxb
      exact subset_tsupport _ (by rw [Function.mem_support, h1]; exact one_ne_zero)
    · have hy := (extChartAt J p).map_source hxs
      rw [target_eq] at hy
      exact hy.2
  rw [← Measure.restrict_univ (μ := μ)]
  exact h1.mono_measure (Measure.restrict_mono hsub le_rfl)

theorem eLpNorm_le (hμ : MetricVolume g μ) {f : M → ℂ}
    (hchart : ∀ p, AEStronglyMeasurable (f ∘ (extChartAt J p).symm)
      (volume.restrict (tsupport (cov.χ p) ∩ hs n))) :
    eLpNorm f 2 μ ≤ ∑ p ∈ cov.t, cov.B p *
      eLpNorm (zext (cov.χ p) (f ∘ (extChartAt J p).symm)) 2 volume := by
  have hfm := cov.aesm hμ hchart
  have hpm : ∀ p, AEStronglyMeasurable (fun x => psi p (cov.χ p) x • f x) μ := fun p =>
    aesm_psi p (cov.ok p).contDiff.continuous hfm
  calc eLpNorm f 2 μ
      ≤ eLpNorm (∑ p ∈ cov.t, fun x => ‖psi p (cov.χ p) x • f x‖) 2 μ := by
        refine eLpNorm_mono_ae_real hfm (Eventually.of_forall fun x => ?_)
        obtain ⟨p, hp, hxs, hxb⟩ := cov.cover x
        rw [Finset.sum_apply]
        have h1 : psi p (cov.χ p) x = 1 := cov.psi_eq_one hxs hxb
        have h2 : ‖f x‖ = ‖psi p (cov.χ p) x • f x‖ := by rw [h1]; simp
        rw [h2]
        exact Finset.single_le_sum (f := fun q => ‖psi q (cov.χ q) x • f x‖)
          (fun q _ => norm_nonneg _) hp
    _ ≤ ∑ p ∈ cov.t, eLpNorm (fun x => ‖psi p (cov.χ p) x • f x‖) 2 μ :=
        eLpNorm_sum_le (by norm_num)
    _ = ∑ p ∈ cov.t, eLpNorm (fun x => psi p (cov.χ p) x • f x) 2 μ :=
        Finset.sum_congr rfl fun p _ => eLpNorm_norm _ (hpm p)
    _ ≤ _ := Finset.sum_le_sum fun p _ => cov.bound p f hfm (hchart p)

theorem memLp (hμ : MetricVolume g μ) {f : M → ℂ}
    (hchart : ∀ p, AEStronglyMeasurable (f ∘ (extChartAt J p).symm)
      (volume.restrict (tsupport (cov.χ p) ∩ hs n)))
    (hz : ∀ p, MemLp (zext (cov.χ p) (f ∘ (extChartAt J p).symm)) 2 volume) : MemLp f 2 μ := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  refine lt_of_le_of_lt (cov.eLpNorm_le hμ hchart) ?_
  refine ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top (cov.hB p).lt_top ?_
  exact ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1 (hz p))

end Cover


theorem diag_extract {ι : Type*} [DecidableEq ι] (Conv : ι → (ℕ → ℕ) → Prop)
    (hext : ∀ i (ψ : ℕ → ℕ), StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ Conv i (ψ ∘ φ))
    (hsub : ∀ i (φ σ : ℕ → ℕ), Conv i φ → StrictMono σ → Conv i (φ ∘ σ)) (s : Finset ι) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, Conv i φ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a s ha ih =>
    obtain ⟨φ, hφ, hc⟩ := ih
    obtain ⟨σ, hσ, hca⟩ := hext a φ hφ
    refine ⟨φ ∘ σ, hφ.comp hσ, ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hca
    · exact hsub i φ σ (hc i hi) hσ

theorem zext_sub (χ : E n → ℝ) (v w : E n → ℂ) :
    zext χ (v - w) = zext χ v - zext χ w := by
  ext y
  by_cases hy : y ∈ tsupport χ ∩ hs n
  · simp [zext, indicator_of_mem hy, smul_sub]
  · simp [zext, indicator_of_notMem hy]

theorem manifoldRellich [CompactSpace M] (g : Metric n M) {μ : Measure M}
    (hμ : MetricVolume g μ) : ManifoldRellich g μ := by
  classical
  intro u Du C hC hH hB
  obtain ⟨cov⟩ := exists_cover g hμ
  have hchart : ∀ k p, AEStronglyMeasurable (u k ∘ (extChartAt J p).symm)
      (volume.restrict (tsupport (cov.χ p) ∩ hs n)) := fun k p =>
    ((hH k p).1 _ (cov.ok p).subT ((cov.ok p).compact.inter_right isClosed_hs)).aestronglyMeasurable
  have hmem : ∀ k, MemLp (u k) 2 μ := fun k =>
    cov.memLp hμ (hchart k) fun p => piece_memLp g hμ p (cov.ok p) (u k) (Du k) C hC (hH k) (hB k)
  let Conv : M → (ℕ → ℕ) → Prop := fun p φ => ∃ z : E n → ℂ, MemLp z 2 volume ∧
    Tendsto (fun k => eLpNorm (zext (cov.χ p) (u (φ k) ∘ (extChartAt J p).symm) - z) 2 volume)
      atTop (𝓝 0)
  have hext : ∀ p (ψ : ℕ → ℕ), StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ Conv p (ψ ∘ φ) := by
    intro p ψ hψ
    obtain ⟨φ, hφ, z, hz, hlim⟩ := piece_rellich g hμ p (cov.ok p) (fun k => u (ψ k))
      (fun k => Du (ψ k)) C hC (fun k => hH _) (fun k => hB _)
    exact ⟨φ, hφ, z, hz, hlim⟩
  have hsub : ∀ p (φ σ : ℕ → ℕ), Conv p φ → StrictMono σ → Conv p (φ ∘ σ) := by
    rintro p φ σ ⟨z, hz, hlim⟩ hσ
    exact ⟨z, hz, hlim.comp hσ.tendsto_atTop⟩
  obtain ⟨φ, hφ, hconv⟩ := diag_extract Conv hext hsub cov.t
  choose! z hz hlim using hconv
  let T : ℕ → Lp ℂ 2 μ := fun k => (hmem (φ k)).toLp (u (φ k))
  let S : ℕ → ℝ≥0∞ := fun k => ∑ p ∈ cov.t, cov.B p *
    eLpNorm (zext (cov.χ p) (u (φ k) ∘ (extChartAt J p).symm) - z p) 2 volume
  have hS : Tendsto S atTop (𝓝 0) := by
    have := tendsto_finsetSum cov.t fun p hp =>
      ENNReal.Tendsto.const_mul (hlim p hp) (Or.inr (cov.hB p))
    simp only [mul_zero, Finset.sum_const_zero] at this
    exact this
  have hedist : ∀ a b, edist (T a) (T b) ≤ S a + S b := by
    intro a b
    rw [Lp.edist_def]
    have hae : (⇑(T a) - ⇑(T b)) =ᵐ[μ] u (φ a) - u (φ b) := by
      filter_upwards [(hmem (φ a)).coeFn_toLp, (hmem (φ b)).coeFn_toLp] with x ha hb
      simp [Pi.sub_apply, T, ha, hb]
    rw [eLpNorm_congr_ae hae]
    refine (cov.eLpNorm_le hμ (f := u (φ a) - u (φ b)) (fun p => (hchart (φ a) p).sub (hchart (φ b) p))).trans ?_
    simp only [S, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [← mul_add]
    gcongr
    have h1 : zext (cov.χ p) ((u (φ a) - u (φ b)) ∘ (extChartAt J p).symm) =
        (zext (cov.χ p) (u (φ a) ∘ (extChartAt J p).symm) - z p) -
          (zext (cov.χ p) (u (φ b) ∘ (extChartAt J p).symm) - z p) := by
      rw [sub_sub_sub_cancel_right, ← zext_sub]
      rfl
    rw [h1]
    exact eLpNorm_sub_le (by norm_num)
  have hcauchy : CauchySeq T := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    have hev := (tendsto_order.1 hS).2 (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun a ha b hb => ?_⟩
    calc edist (T a) (T b) ≤ S a + S b := hedist a b
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hN a ha) (hN b hb)
      _ = ε := ENNReal.add_halves ε
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨φ, hφ, ⇑ℓ, Lp.memLp ℓ, ?_⟩
  have h2 := (tendsto_iff_edist_tendsto_0.1 hℓ)
  refine h2.congr fun k => ?_
  rw [Lp.edist_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [(hmem (φ k)).coeFn_toLp] with x hx
  simp [Pi.sub_apply, T, hx]

end LocalCalderon
