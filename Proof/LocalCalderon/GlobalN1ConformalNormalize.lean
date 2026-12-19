module

public import Proof.LocalCalderon.GlobalN1FlatPotential
import Proof.LocalCalderon.GlobalN1NormalLaplace
import Mathlib

/-! # Local flat real electric potential after an actual global conformal gauge -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Filter Matrix
open LocalCalderon.Global LocalCalderon.Global.Cap LocalCalderon.GlobalN1.Normal
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "X" => ((Fin m → ℝ) × ℝ)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

def normalMetricBlock (H : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i => Fin.cases (Fin.cases 1 fun _ => 0) (fun a => Fin.cases 0 (H a)) i

@[simp] theorem normalMetricBlock_zero_zero (H : Matrix (Fin m) (Fin m) ℝ) :
    normalMetricBlock H 0 0 = 1 := rfl

@[simp] theorem normalMetricBlock_zero_succ (H : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    normalMetricBlock H 0 i.succ = 0 := rfl

@[simp] theorem normalMetricBlock_succ_zero (H : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    normalMetricBlock H i.succ 0 = 0 := rfl

@[simp] theorem normalMetricBlock_succ_succ (H : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    normalMetricBlock H i.succ j.succ = H i j := rfl

theorem normalMetricBlock_posDef {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) :
    (normalMetricBlock H).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [conjTranspose_apply, star_trivial]
    refine Fin.cases ?_ (fun a => ?_) i
    · exact Fin.cases rfl (fun _ => rfl) j
    · refine Fin.cases rfl (fun b => ?_) j
      have hp := congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => A a b) hH.1
      simpa only [conjTranspose_apply, star_trivial, normalMetricBlock_succ_succ] using hp
  · intro v hv
    let w : Fin m → ℝ := fun i => v i.succ
    have hquad : star v ⬝ᵥ (normalMetricBlock H *ᵥ v) =
        (v 0)^2 + star w ⬝ᵥ (H *ᵥ w) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_succ, normalMetricBlock_zero_zero,
        normalMetricBlock_zero_succ, normalMetricBlock_succ_zero, normalMetricBlock_succ_succ,
        Pi.star_apply, star_trivial, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
        zero_add, w, pow_two]
    rw [hquad]
    by_cases h0 : v 0 = 0
    · have hw : w ≠ 0 := fun h => hv (funext (fun i => Fin.cases h0 (fun j => congrFun h j) i))
      have := hH.dotProduct_mulVec_pos hw
      simpa [h0] using this
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (hH.posSemidef.dotProduct_mulVec_nonneg w)

theorem magneticGaugeForm_one (A : Form (m + 1) M) :
    magneticGaugeForm A 1 = A := by
  funext x
  have hd : dform (n := m + 1) (1 : M → ℂ) x = 0 := mfderiv_const
  apply ContinuousLinearMap.ext
  intro v
  change A x v - (Complex.I * ((1 : M → ℂ) x)⁻¹) * dform (n := m + 1) (1 : M → ℂ) x v = A x v
  rw [hd]
  simp

theorem exists_conformal_normalization (D : ProductBoundaryChart (m + 1) M)
    (g : Metric (m + 1) M) {A : Form (m + 1) M} (hA : SmoothForm A)
    {q : M → ℂ} (hq : ContMDiff J Cc ∞ q) {Γ : Set M} (hΓ : Patch (m + 1) Γ)
    {y₀ : F} (hy₀ : y₀ ∈ modelChartTarget D)
    (h00 : ∀ y ∈ modelChartTarget D, modelChartGramWithin g D y 0 0 = 1)
    (h0i : ∀ y ∈ modelChartTarget D, ∀ i : Fin m, modelChartGramWithin g D y 0 i.succ = 0) :
    ∃ (g₀ : Metric (m + 1) M) (q₀ : M → ℂ) (W : Set F),
      Gauges g g₀ Γ id A A q q₀ ∧ ContMDiff J Cc ∞ q₀ ∧
      IsOpen W ∧ y₀ ∈ W ∧ ∀ y ∈ W ∩ modelChartTarget D, y 0 = 0 →
        FlatAgree (fun z => (q₀ (modelChartInverse D z)).re) 0 y := by
  obtain ⟨S, r, hr, hSp, hT, hreads⟩ := exists_signed_collar D g hA hq hy₀
  obtain ⟨c, c₀, W, hc, hp, hcB, hcN, hc₀, hc₀p, hj, hW, hyW, hcr⟩ :=
    exists_conformal_normalizing_weight D S hy₀
  let W₀ := W ∩ Metric.ball y₀ r
  have hW₀ : IsOpen W₀ := hW.inter Metric.isOpen_ball
  have hyW₀ : y₀ ∈ W₀ := ⟨hyW, Metric.mem_ball_self hr⟩
  let Φ := plainCollar m
  let G : F → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun y => normalMetricBlock (S.h (Φ.symm y).1 (Φ.symm y).2)
  let q₀ := electricGaugePotential g q c
  have hG (i j : Fin (m + 1)) : ContDiffOn ℝ ∞ (fun y => G y i j) W₀ := by
    refine Fin.cases ?_ (fun a => ?_) i
    · exact Fin.cases contDiffOn_const (fun _ => contDiffOn_const) j
    · exact Fin.cases contDiffOn_const (fun b => ((S.h_smooth a b).comp Φ.symm.contDiff).contDiffOn) j
  have hP (y : F) (_ : y ∈ W₀) : (G y).PosDef := normalMetricBlock_posDef (hSp (Φ.symm y))
  have hbase (y : F) (hy : y ∈ W₀ ∩ modelChartTarget D) :=
    hreads (Φ.symm y) (show Φ (Φ.symm y) ∈ Metric.ball y₀ r ∩ range J from
      (Φ.apply_symm_apply y).symm ▸ ⟨hy.1.2, (modelChartTarget_eq_range D ▸ hy.2).2⟩)
  have hGe : EqOn G (modelChartGramWithin g D) (W₀ ∩ modelChartTarget D) := by
    intro y hy
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i
    · exact Fin.cases (h00 y hy.2).symm (fun b => (h0i y hy.2 b).symm) j
    · refine Fin.cases ?_ (fun b => ?_) j
      · have he : modelChartGramWithin g D y a.succ 0 = modelChartGramWithin g D y 0 a.succ :=
          g.symm _ _ _
        exact (he.trans (h0i y hy.2 a)).symm
      · have hh := (hbase y hy).1 a b
        exact congrArg (fun w => w) (hh.trans (by rw [Φ.apply_symm_apply]))
  have hQr : EqOn (q ∘ modelChartInverse D) (fun y => S.q (Φ.symm y).1 (Φ.symm y).2)
      (W₀ ∩ modelChartTarget D) := by
    intro y hy
    have hh := (hbase y hy).2.2
    rw [Φ.apply_symm_apply] at hh
    exact hh.symm
  have hCr : EqOn (c ∘ modelChartInverse D) (c₀ ∘ Φ.symm) (W₀ ∩ modelChartTarget D) :=
    fun y hy => hcr ⟨hy.1.1, hy.2⟩
  have hT' (p : X) (_ : normalCollarCoordinates m p ∈ W₀) :
      (G (normalCollarCoordinates m p)).submatrix Fin.succ Fin.succ = S.h p.1 p.2 := by
    change (G (Φ p)).submatrix Fin.succ Fin.succ = S.h p.1 p.2
    ext i j
    change (normalMetricBlock (S.h (Φ.symm (Φ p)).1 (Φ.symm (Φ p)).2)) i.succ j.succ = _
    rw [Φ.symm_apply_apply]
    rfl
  have hLap : EqOn (laplace g c ∘ modelChartInverse D) (lapC S c₀ ∘ Φ.symm)
      (W₀ ∩ modelChartTarget D) := by
    intro y hy
    have hpp : normalCollarCoordinates m (Φ.symm y) ∈ W₀ ∩ modelChartTarget D := by
      change Φ (Φ.symm y) ∈ _
      rwa [Φ.apply_symm_apply]
    have h := normalized_chart_laplace D g hc S hW₀ hG hP hGe
      (fun _ _ => rfl) (fun _ _ _ => rfl) hT' (hc₀.comp Φ.symm.contDiff).contDiffOn
      (fun z hz => (hCr hz).symm) hpp
    have he : (c₀ ∘ Φ.symm) ∘ normalCollarCoordinates m = c₀ := by
      funext w
      change c₀ (Φ.symm (Φ w)) = _
      rw [Φ.symm_apply_apply]
    change laplace g c (modelChartInverse D (Φ (Φ.symm y))) = _ at h
    rw [Φ.apply_symm_apply, he] at h
    exact h
  have hunit : ContMDiff J Cc ∞ (1 : M → ℂ) := contMDiff_const
  have hGauge := gauges_realize_id g A q hΓ hc hunit hp (fun _ => one_ne_zero)
    (hcB.mono hΓ.2.1) (fun _ _ => rfl) (fun x h => hcN x (hΓ.2.1 h))
  rw [magneticGaugeForm_one A] at hGauge
  exact ⟨conformalGaugeMetric g hc hp, q₀, W₀, hGauge, contMDiff_electricGaugePotential g hq hc hp,
    hW₀, hyW₀, fun y hy hy₀ => electricGauge_flat_of_signed_laplace D g S q c hc₀ hc₀p hj
      hW₀ hCr hQr hLap hy hy₀⟩

end LocalCalderon.GlobalN1
