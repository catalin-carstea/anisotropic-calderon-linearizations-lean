module

public import Proof.LocalCalderon.GlobalG11G8Complex
public import Proof.LocalCalderon.GlobalG11G8Equation

@[expose] public section
noncomputable section
namespace LocalCalderon.G8
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.G6
open scoped ContDiff Manifold Topology ENNReal Matrix

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
local notation "J" => 𝓡∂ (m + 1)

/-- A weak homogeneous Dirichlet solution is locally bounded in the preferred chart. -/
theorem chart_bound {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    {u F : M → ℂ} {Du : Form (m + 1) M} (hF : MemLp F 2 μ) (hu : WeakDirichlet g μ A q u Du F)
    (p : M) {O : Set (E (m + 1))} (hO : IsOpen O) (hT : (extChartAt J p).target = O ∩ range J)
    {B : Opens (E (m + 1))} (hBO : closure (B : Set (E (m + 1))) ⊆ O)
    (hBc : IsCompact (closure (B : Set (E (m + 1)))))
    (hF0 : ∀ᵐ y ∂volume.restrict ((B ⊓ Hn (m + 1) : Opens (E (m + 1))) : Set (E (m + 1))),
      F ((extChartAt J p).symm y) = 0)
    {x₀ : E (m + 1)} (hx₀ : x₀ ∈ B) :
    ∃ r > 0, _root_.Metric.ball x₀ r ⊆ B ∧ ∃ C,
      ∀ᵐ y ∂volume.restrict ((Hn (m + 1) : Set (E (m + 1))) ∩ _root_.Metric.ball x₀ r),
        ‖u ((extChartAt J p).symm y)‖ ≤ C := by
  let e := extChartAt J p
  let U := u ∘ e.symm
  let D (i : Fin (m + 1)) y := Du (e.symm y) (frame p y i)
  let Jd y := Real.sqrt (coeff g p y).det
  let gi y := (coeff g p y)⁻¹
  let α (i : Fin (m + 1)) y := A (e.symm y) (frame p y i)
  let Q := q ∘ e.symm
  let Fc := F ∘ e.symm
  obtain ⟨hU, hD, hb⟩ := hu.1 p
  choose w hw using fun i j => chart_second hμ hA hq hF hu p i j
  have hJd := sqrtDet_contDiffOn g p
  have hgi := coeffInv_contDiffOn g p
  have hα (i) : ContDiffOn ℝ ∞ (α i) e.target := hA p i
  have hQU : LocalL2 e.target (fun y => Q y * U y) := localL2_chart_mul_top hμ p hq hU
  have hFc : LocalL2 e.target Fc := localL2_chart_of_memLp hμ p hF
  have heqC := fun (φ : E (m + 1) → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ e.target) (hpos : ∀ y ∈ tsupport φ, 0 < y 0) =>
    chart_weakEq hμ hu.2 p hφ hc hs hpos
  change LocalL2 e.target U at hU
  change ∀ i, WeakPartial e.target i U (D i) at hD
  change ∀ i j, WeakPartial e.target j (D i) (w i j) at hw
  change ByParts e.target 0 U (D 0) at hb
  change ContDiffOn ℝ ∞ Jd e.target at hJd
  change ∀ i j, ContDiffOn ℝ ∞ (fun y => gi y i j) e.target at hgi
  change e.target = _ at hT
  rw [hT] at hU hD hw hb hJd hgi hα hQU hFc heqC
  obtain ⟨hG, heq⟩ := forcing_eq hO hU hD hJd hgi hα hQU hFc heqC
  have ha (i j) : ContDiffOn ℝ ∞ (fun y => (principal Jd gi y i j : ℂ)) (O ∩ range J) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hJd.mul (hgi j i))
  have hp : ContinuousOn (principal Jd gi) (O ∩ range J) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hJd.mul (hgi j i)).continuousOn
  have hp' (y) (hy : y ∈ O ∩ range J) : (principal Jd gi y).PosDef := by
    have hy' : y ∈ e.target := hT ▸ hy
    exact ((coeff_posDef g p hy').inv.transpose).smul (Real.sqrt_pos.2 (coeff_det_pos g p hy'))
  let Ω := B ⊓ Hn (m + 1)
  let K := closure (B : Set (E (m + 1))) ∩ range J
  have hK : IsCompact K := hBc.inter_right (𝓡∂ (m + 1)).isClosed_range
  have hKT : K ⊆ O ∩ range J := inter_subset_inter hBO Subset.rfl
  have hΩK : (Ω : Set (E (m + 1))) ⊆ K := fun y hy =>
    ⟨subset_closure hy.1, mem_range_iff.2 (le_of_lt hy.2)⟩
  have hΩI : (Ω : Set (E (m + 1))) ⊆ O ∩ {y | 0 < y 0} :=
    inter_subset_inter (subset_closure.trans hBO) Subset.rfl
  let b := firstCoeff Jd gi α
  let c₀ := zeroCoeff Jd gi α
  let c := fun y => c₀ y + (Jd y : ℂ) * Q y
  have hpe := principal_ae hO ha (fun i => (hD i).1) hw hG
    (fun φ hφ hc hs => by
      simpa only [principal, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
        using heq φ hφ hc hs)
  have hce : ∀ᵐ y ∂volume.restrict (Ω : Set (E (m + 1))),
      (∑ i, ∑ j, (principal Jd gi y i j : ℂ) * w j i y) =
        c y * U y + ∑ j, b j y * D j y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩI hpe, hF0] with y hy hf
    rw [hy, principal_rhs]
    change Fc y = 0 at hf
    simp [hf, b, c, c₀]
  choose Cb hCb using fun j =>
    hK.exists_bound_of_continuousOn ((firstCoeff_continuous hO hJd hgi hα j).mono hKT)
  obtain ⟨Cc, hCc⟩ := hK.exists_bound_of_continuousOn
    ((zeroCoeff_continuous hO hJd hgi hα).mono hKT)
  obtain ⟨Cj, hCj⟩ := hK.exists_bound_of_continuousOn (hJd.continuousOn.mono hKT)
  obtain ⟨Cq, hCq⟩ := Thm21.GK0.ae_bound_of_memLp_top hq
  have hq' : ∀ᵐ y ∂volume.restrict (Ω : Set (E (m + 1))), ‖Q y‖ ≤ Cq :=
    chart_ae hμ p (show (Ω : Set (E (m + 1))) ⊆ e.target from hT ▸ hΩK.trans hKT) hCq
  let C := ∑ j, max 0 (Cb j) + (max 0 Cc + max 0 Cj * max 0 Cq)
  have hC : 0 ≤ C := by positivity
  have hc : ∀ᵐ y ∂volume.restrict (Ω : Set (E (m + 1))),
      (∀ j, ‖b j y‖ ≤ C) ∧ ‖c y‖ ≤ C := by
    filter_upwards [hq', ae_restrict_mem Ω.isOpen.measurableSet] with y hqy hy
    refine ⟨fun j => ?_, ?_⟩
    · calc
        ‖b j y‖ ≤ Cb j := hCb j y (hΩK hy)
        _ ≤ max 0 (Cb j) := le_max_right _ _
        _ ≤ ∑ i, max 0 (Cb i) := Finset.single_le_sum (fun i _ => le_max_left _ _) (Finset.mem_univ j)
        _ ≤ C := le_add_of_nonneg_right (by positivity)
    · calc
        ‖c y‖ ≤ ‖c₀ y‖ + ‖(Jd y : ℂ)‖ * ‖Q y‖ := by rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ max 0 Cc + max 0 Cj * max 0 Cq := by
          rw [Complex.norm_real]
          exact add_le_add ((hCc y (hΩK hy)).trans (le_max_right _ _))
            (mul_le_mul ((hCj y (hΩK hy)).trans (le_max_right _ _)) (hqy.trans (le_max_right _ _))
              (norm_nonneg _) (le_max_left _ _))
        _ ≤ C := le_add_of_nonneg_left (by positivity)
  exact bdry_complex hO hBO hBc hU hD hw hb hp hp' hC hc hce hx₀

end LocalCalderon.G8
