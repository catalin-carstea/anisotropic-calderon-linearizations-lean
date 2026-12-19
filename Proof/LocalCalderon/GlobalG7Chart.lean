module

public import Proof.LocalCalderon.GlobalG7Face
public import Proof.LocalCalderon.GlobalG6Main
public import Proof.LocalCalderon.GlobalG10aGlobal
import Mathlib

/-! **G7, one chart.** With smooth potential and source, the divergence-form chart equation of
G6 has forcing `f + Σⱼ βⱼ ∂ⱼU + c U` with smooth `f, βⱼ, c`; the Euclidean core then gives, near
the image of the chart centre, a function smooth up to the face that represents the solution,
whose classical partials are the weak ones, and which vanishes on the face at boundary points. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G7
open Set MeasureTheory Filter TopologicalSpace _root_.Metric LocalCalderon.G6
open scoped ContDiff Manifold Topology ENNReal

section Algebra

variable {n : ℕ} [NeZero n]

/-- First-order coefficients of the expanded forcing. -/
def bco (Jd : E n → ℝ) (gi : E n → Matrix (Fin n) (Fin n) ℝ) (α : Fin n → E n → ℂ) (j : Fin n)
    (y : E n) : ℂ :=
  cco Jd gi α j y + (Jd y : ℂ) * ∑ k, (gi y j k : ℂ) * (Complex.I * α k y)

/-- Zeroth-order coefficient of the expanded forcing. -/
def c0 (Jd : E n → ℝ) (gi : E n → Matrix (Fin n) (Fin n) ℝ) (α : Fin n → E n → ℂ)
    (Q : E n → ℂ) (y : E n) : ℂ :=
  ∑ j, dpart j (cco Jd gi α j) y -
    (Jd y : ℂ) * (∑ i, ∑ j, (gi y i j : ℂ) * (α i y * α j y) + Q y)

theorem forcing_expand (Jd : E n → ℝ) (gi : E n → Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → E n → ℂ) (Q Fc U : E n → ℂ) (D : Fin n → E n → ℂ) (y : E n) :
    forcing Jd gi α Q Fc U D y =
      (Jd y : ℂ) * Fc y + ∑ j, bco Jd gi α j y * D j y + c0 Jd gi α Q y * U y := by
  have h1 : ∑ i, ∑ j, (gi y i j : ℂ) * (-(Complex.I * α j y * D i y) + α i y * α j y * U y) =
      -(∑ i, (∑ k, (gi y i k : ℂ) * (Complex.I * α k y)) * D i y) +
        (∑ i, ∑ j, (gi y i j : ℂ) * (α i y * α j y)) * U y := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ j, bco Jd gi α j y * D j y = ∑ j, cco Jd gi α j y * D j y +
      (Jd y : ℂ) * ∑ j, (∑ k, (gi y j k : ℂ) * (Complex.I * α k y)) * D j y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold bco
    ring
  have h3 : ∑ j, (cco Jd gi α j y * D j y + dpart j (cco Jd gi α j) y * U y) =
      ∑ j, cco Jd gi α j y * D j y + (∑ j, dpart j (cco Jd gi α j) y) * U y := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  unfold forcing zco c0
  rw [h1, h2, h3]
  ring

end Algebra

section Chart

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

/-- **Chart data of G7** at a point `x`. -/
theorem chart_data {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J 𝓘(ℝ, ℂ) ∞ q)
    {u : M → ℂ} {Du : Form (m + 1) M} {F : M → ℂ} (hF : ContMDiff J 𝓘(ℝ, ℂ) ∞ F)
    (h : WeakDirichlet g μ A q u Du F) (x : M) :
    ∃ r : ℝ, 0 < r ∧ ∃ wl : E (m + 1) → ℂ,
      ball (extChartAt J x x) r ∩ range J ⊆ (extChartAt J x).target ∧
      ContDiffOn ℝ ∞ wl (ball (extChartAt J x x) r ∩ range J) ∧
      (∀ᵐ y ∂(volume.restrict (ball (extChartAt J x x) r ∩ range J)),
        u ((extChartAt J x).symm y) = wl y) ∧
      (∀ k, ∀ᵐ y ∂(volume.restrict (ball (extChartAt J x x) r ∩ range J)),
        Du ((extChartAt J x).symm y) (frame x y k) = dpart k wl y) ∧
      (x ∈ (J).boundary M → wl (extChartAt J x x) = 0) := by
  obtain ⟨O, hO, hT⟩ := extChartAt_target_eq_inter (m := m) (M := M) x
  obtain ⟨hU, hD, hb⟩ := h.1 x
  set Jd : E (m + 1) → ℝ := fun y => Real.sqrt (coeff g x y).det with hJdDef
  set gi : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun y => (coeff g x y)⁻¹
    with hgiDef
  have hJd : ContDiffOn ℝ ∞ Jd (extChartAt J x).target := sqrtDet_contDiffOn g x
  have hgi : ∀ i j, ContDiffOn ℝ ∞ (fun y => gi y i j) (extChartAt J x).target :=
    coeffInv_contDiffOn g x
  have hα : ∀ i, ContDiffOn ℝ ∞ (fun y => A ((extChartAt J x).symm y) (frame x y i))
      (extChartAt J x).target := hA x
  have hQs : ContDiffOn ℝ ∞ (fun y => q ((extChartAt J x).symm y)) (extChartAt J x).target :=
    contDiffOn_comp_symm hq x
  have hFs : ContDiffOn ℝ ∞ (fun y => F ((extChartAt J x).symm y)) (extChartAt J x).target :=
    contDiffOn_comp_symm hF x
  have hQU : LocalL2 (extChartAt J x).target
      (fun y => q ((extChartAt J x).symm y) * u ((extChartAt J x).symm y)) := by
    have := LocalL2.smul_continuousOn hQs.continuousOn hU
    simpa [smul_eq_mul] using this
  have hFc : LocalL2 (extChartAt J x).target (fun y => F ((extChartAt J x).symm y)) :=
    localL2_of_continuousOn hFs.continuousOn
  have heqC := fun (φ : E (m + 1) → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ (extChartAt J x).target) (hpos : ∀ y ∈ tsupport φ, 0 < y 0) =>
    chart_weakEq hμ h.2 x hφ hc hs hpos
  have hx0 : extChartAt J x x ∈ (extChartAt J x).target :=
    (extChartAt J x).map_source (mem_extChartAt_source x)
  have hxb : x ∈ (J).boundary M → (extChartAt J x x) 0 = 0 := fun hb =>
    LocalCalderon.G10a.frontier_range_zero
      (LocalCalderon.Global.G2.extChart_boundary_mem_frontier x (mem_extChartAt_source x) hb)
  rw [hT] at hU hD hb hJd hgi hα hQU hFc heqC hQs hFs hx0 ⊢
  obtain ⟨-, heq⟩ := forcing_eq hO hU hD hJd hgi hα hQU hFc heqC
  have hTr : RelOpen (O ∩ range J) := ⟨O, hO, rfl⟩
  have ofR : ∀ {f : E (m + 1) → ℝ}, ContDiffOn ℝ ∞ f (O ∩ range J) →
      ContDiffOn ℝ ∞ (fun y => (f y : ℂ)) (O ∩ range J) := fun hf =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hcco := contDiffOn_cco hJd hgi hα
  set α : Fin (m + 1) → E (m + 1) → ℂ := fun i y => A ((extChartAt J x).symm y) (frame x y i)
    with hαDef
  set Q : E (m + 1) → ℂ := fun y => q ((extChartAt J x).symm y) with hQDef
  set Fc : E (m + 1) → ℂ := fun y => F ((extChartAt J x).symm y) with hFcDef
  have hf : ContDiffOn ℝ ∞ (fun y => (Jd y : ℂ) * Fc y) (O ∩ range J) := (ofR hJd).mul hFs
  have hβ : ∀ j, ContDiffOn ℝ ∞ (bco Jd gi α j) (O ∩ range J) := fun j => by
    unfold bco
    refine (hcco j).add ((ofR hJd).mul (ContDiffOn.sum fun k _ => ?_))
    exact (ofR (hgi j k)).mul (contDiffOn_const.mul (hα k))
  have hc : ContDiffOn ℝ ∞ (c0 Jd gi α Q) (O ∩ range J) := by
    unfold c0
    refine (ContDiffOn.sum fun j _ => contDiffOn_dpart hTr (hcco j) j).sub
      ((ofR hJd).mul ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_).add hQs))
    exact (ofR (hgi i j)).mul ((hα i).mul (hα j))
  obtain ⟨r, hr, hrO, wl, hwl, hUw⟩ := core_smooth hO hU hD hb
    (a := fun y => Jd y • Matrix.transpose (gi y))
    (fun a b => by
      simpa [Matrix.smul_apply, Matrix.transpose_apply] using hJd.mul (hgi b a))
    (fun y hy => by
      have hy' : y ∈ (extChartAt J x).target := hT ▸ hy
      exact ((coeff_posDef g x hy').inv.transpose).smul
        (Real.sqrt_pos.2 (coeff_det_pos g x hy')))
    hf hβ hc (fun φ hφ hc hs => by
      have e1 := heq φ hφ hc hs
      simp only [forcing_expand] at e1
      rw [← e1]
      congr 1)
    hx0
  have hdd := fun k => deriv_ae_eq hD hrO hwl hUw k
  refine ⟨r, hr, wl, fun y hy => ⟨hrO hy.1, hy.2⟩, hwl, hUw, hdd, fun hxB => ?_⟩
  have hBr : RelOpen (ball (extChartAt J x x) r ∩ range J) := ⟨_, isOpen_ball, rfl⟩
  exact face_zero hO hU hD hb hr hrO hwl.continuousOn
    (fun i => (contDiffOn_dpart hBr hwl i).continuousOn) hUw hdd (hxb hxB)

end Chart

end LocalCalderon.G7
