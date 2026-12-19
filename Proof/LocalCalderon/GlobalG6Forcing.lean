module

public import Proof.LocalCalderon.GlobalG6CoreC
public import Proof.LocalCalderon.TransportMult
public import Proof.LocalCalderon.WeakGreenData
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts

/-! **G6, forcing.** A chart-type weak equation with a first-order magnetic part and a
zeroth-order potential is rewritten, after one weak integration by parts, as a divergence-form
equation `-∂ᵢ(aᵢⱼ ∂ⱼ u) = G` with a locally `L²` forcing `G`, the input of the core. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G6
open Set MeasureTheory Filter TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

local notation "J" => 𝓡∂ n

/-- Coefficient of the first-order term `cⱼ U ∂ⱼφ`. -/
def cco (Jd : E n → ℝ) (gi : E n → Matrix (Fin n) (Fin n) ℝ) (α : Fin n → E n → ℂ) (j : Fin n)
    (y : E n) : ℂ :=
  (Jd y : ℂ) * ∑ i, (gi y i j : ℂ) * (Complex.I * α i y)

/-- The zeroth-order part. -/
def zco (Jd : E n → ℝ) (gi : E n → Matrix (Fin n) (Fin n) ℝ) (α : Fin n → E n → ℂ)
    (Q U : E n → ℂ) (D : Fin n → E n → ℂ) (y : E n) : ℂ :=
  (Jd y : ℂ) * (∑ i, ∑ j, (gi y i j : ℂ) * (-(Complex.I * α j y * D i y) + α i y * α j y * U y) +
    Q y * U y)

/-- The forcing of the divergence-form equation. -/
def forcing (Jd : E n → ℝ) (gi : E n → Matrix (Fin n) (Fin n) ℝ) (α : Fin n → E n → ℂ)
    (Q Fc U : E n → ℂ) (D : Fin n → E n → ℂ) (y : E n) : ℂ :=
  (Jd y : ℂ) * Fc y - zco Jd gi α Q U D y +
    ∑ j, (cco Jd gi α j y * D j y + dpart j (cco Jd gi α j) y * U y)

theorem expand_pointwise (Jd : ℝ) (gi : Matrix (Fin n) (Fin n) ℝ) (α D dφ : Fin n → ℂ)
    (U Q φ : ℂ) :
    (Jd : ℂ) * (∑ i, ∑ j, (gi i j : ℂ) * (D i + Complex.I * α i * U) *
      (dφ j - Complex.I * α j * φ) + Q * U * φ) =
    ∑ i, ∑ j, ((Jd * gi j i : ℝ) : ℂ) * (dφ i * D j) +
      ∑ j, dφ j * (((Jd : ℂ) * ∑ i, (gi i j : ℂ) * (Complex.I * α i)) * U) +
      (Jd : ℂ) * (∑ i, ∑ j, (gi i j : ℂ) * (-(Complex.I * α j * D i) + α i * α j * U) +
        Q * U) * φ := by
  have key : ∀ i j, (Jd : ℂ) * ((gi i j : ℂ) * (D i + Complex.I * α i * U) *
      (dφ j - Complex.I * α j * φ)) =
      (Jd : ℂ) * (gi i j : ℂ) * (dφ j * D i) +
      dφ j * ((Jd : ℂ) * ((gi i j : ℂ) * (Complex.I * α i)) * U) +
      (Jd : ℂ) * ((gi i j : ℂ) * (-(Complex.I * α j * D i) + α i * α j * U)) * φ := by
    intro i j
    linear_combination (-((Jd : ℂ) * (gi i j : ℂ) * α i * U * α j * φ)) * Complex.I_sq
  have h1 : (Jd : ℂ) * (∑ i, ∑ j, (gi i j : ℂ) * (D i + Complex.I * α i * U) *
      (dφ j - Complex.I * α j * φ) + Q * U * φ) =
      ∑ i, ∑ j, (Jd : ℂ) * (gi i j : ℂ) * (dφ j * D i) +
      ∑ i, ∑ j, dφ j * ((Jd : ℂ) * ((gi i j : ℂ) * (Complex.I * α i)) * U) +
      (∑ i, ∑ j, (Jd : ℂ) * ((gi i j : ℂ) * (-(Complex.I * α j * D i) + α i * α j * U)) * φ +
        (Jd : ℂ) * (Q * U) * φ) := by
    rw [mul_add, Finset.mul_sum]
    simp_rw [Finset.mul_sum, key, Finset.sum_add_distrib]
    ring
  have h2 : ∑ i, ∑ j, ((Jd * gi j i : ℝ) : ℂ) * (dφ i * D j) =
      ∑ i, ∑ j, (Jd : ℂ) * (gi i j : ℂ) * (dφ j * D i) := by
    rw [Finset.sum_comm]
    push_cast
    rfl
  have h3 : ∑ j, dφ j * (((Jd : ℂ) * ∑ i, (gi i j : ℂ) * (Complex.I * α i)) * U) =
      ∑ i, ∑ j, dφ j * ((Jd : ℂ) * ((gi i j : ℂ) * (Complex.I * α i)) * U) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  have h4 : (Jd : ℂ) * (∑ i, ∑ j, (gi i j : ℂ) * (-(Complex.I * α j * D i) + α i * α j * U) +
        Q * U) * φ =
      ∑ i, ∑ j, (Jd : ℂ) * ((gi i j : ℂ) * (-(Complex.I * α j * D i) + α i * α j * U)) * φ +
        (Jd : ℂ) * (Q * U) * φ := by
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [h1, h2, h3, h4]

theorem contDiffOn_cco {T : Set (E n)} {Jd : E n → ℝ} {gi : E n → Matrix (Fin n) (Fin n) ℝ}
    {α : Fin n → E n → ℂ} (hJd : ContDiffOn ℝ ∞ Jd T)
    (hgi : ∀ i j, ContDiffOn ℝ ∞ (fun y => gi y i j) T) (hα : ∀ i, ContDiffOn ℝ ∞ (α i) T)
    (j : Fin n) : ContDiffOn ℝ ∞ (cco Jd gi α j) T := by
  unfold cco
  refine (Complex.ofRealCLM.contDiff.comp_contDiffOn hJd).mul (ContDiffOn.sum fun i _ => ?_)
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hgi i j)).mul
    (contDiffOn_const.mul (hα i))

theorem localL2_zco {T : Set (E n)} {Jd : E n → ℝ} {gi : E n → Matrix (Fin n) (Fin n) ℝ}
    {α : Fin n → E n → ℂ} {Q U : E n → ℂ} {D : Fin n → E n → ℂ} (hJd : ContinuousOn Jd T)
    (hgi : ∀ i j, ContinuousOn (fun y => gi y i j) T) (hα : ∀ i, ContinuousOn (α i) T)
    (hU : LocalL2 T U) (hD : ∀ i, LocalL2 T (D i)) (hQU : LocalL2 T (fun y => Q y * U y)) :
    LocalL2 T (zco Jd gi α Q U D) := by
  have hg : ∀ i j, ContinuousOn (fun y => (gi y i j : ℂ)) T := fun i j =>
    Complex.continuous_ofReal.comp_continuousOn (hgi i j)
  have h1 : ∀ i j, LocalL2 T (fun y => (gi y i j : ℂ) *
      (-(Complex.I * α j y * D i y) + α i y * α j y * U y)) := by
    intro i j
    refine LocalL2.congr ((LocalL2.smul_continuousOn
      (c := fun y => -((gi y i j : ℂ) * Complex.I * α j y))
      (((hg i j).mul continuousOn_const).mul (hα j)).neg (hD i)).add
      (LocalL2.smul_continuousOn (c := fun y => (gi y i j : ℂ) * α i y * α j y)
        (((hg i j).mul (hα i)).mul (hα j)) hU)) fun y _ => ?_
    simp only [smul_eq_mul]; ring
  have h2 := (LocalL2.sum Finset.univ fun i _ => LocalL2.sum Finset.univ fun j _ => h1 i j).add hQU
  refine LocalL2.congr (LocalL2.smul_continuousOn (c := fun y => (Jd y : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn hJd) h2) fun y _ => ?_
  simp only [smul_eq_mul, zco]

/-- **Forcing.** The chart-type equation in divergence form with a locally `L²` forcing. -/
theorem forcing_eq {O : Set (E n)} (hO : IsOpen O) {U : E n → ℂ} {D : Fin n → E n → ℂ}
    (hU : LocalL2 (O ∩ range J) U) (hD : ∀ i, WeakPartial (O ∩ range J) i U (D i))
    {Jd : E n → ℝ} {gi : E n → Matrix (Fin n) (Fin n) ℝ} {α : Fin n → E n → ℂ} {Q Fc : E n → ℂ}
    (hJd : ContDiffOn ℝ ∞ Jd (O ∩ range J))
    (hgi : ∀ i j, ContDiffOn ℝ ∞ (fun y => gi y i j) (O ∩ range J))
    (hα : ∀ i, ContDiffOn ℝ ∞ (α i) (O ∩ range J))
    (hQU : LocalL2 (O ∩ range J) (fun y => Q y * U y)) (hFc : LocalL2 (O ∩ range J) Fc)
    (heqC : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O ∩ range J →
      (∀ y ∈ tsupport φ, 0 < y 0) →
      ∫ y in O ∩ range J, (Jd y : ℂ) * (∑ i, ∑ j, (gi y i j : ℂ) *
        (D i y + Complex.I * α i y * U y) * (fderiv ℝ φ y (axis j) - Complex.I * α j y * φ y) +
          Q y * U y * φ y) =
      ∫ y in O ∩ range J, (Jd y : ℂ) * (Fc y * φ y)) :
    LocalL2 (O ∩ range J) (forcing Jd gi α Q Fc U D) ∧
    ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O ∩ {y | 0 < y 0} →
      ∫ y, ∑ i, ∑ j, ((Jd y * gi y j i : ℝ) : ℂ) * ((fderiv ℝ φ y (axis i) : ℝ) * D j y) =
        ∫ y, forcing Jd gi α Q Fc U D y * (φ y : ℂ) := by
  set T := O ∩ range J with hTdef
  have hT : RelOpen T := ⟨O, hO, rfl⟩
  have hc := contDiffOn_cco hJd hgi hα
  have hW : ∀ j, WeakPartial T j (fun y => cco Jd gi α j y * U y)
      (fun y => cco Jd gi α j y * D j y + dpart j (cco Jd gi α j) y * U y) := fun j =>
    weakPartial_mul hT (hc j) hU (hD j)
  have hJdc : ContinuousOn (fun y => (Jd y : ℂ)) T :=
    Complex.continuous_ofReal.comp_continuousOn hJd.continuousOn
  have hZ : LocalL2 T (zco Jd gi α Q U D) :=
    localL2_zco hJd.continuousOn (fun i j => (hgi i j).continuousOn) (fun i => (hα i).continuousOn)
      hU (fun i => (hD i).1) hQU
  have hJF : LocalL2 T (fun y => (Jd y : ℂ) * Fc y) :=
    LocalL2.congr (LocalL2.smul_continuousOn hJdc hFc) fun y _ => smul_eq_mul _ _
  refine ⟨(hJF.sub hZ).add (LocalL2.sum Finset.univ fun j _ => (hW j).1), ?_⟩
  intro φ hφ hcφ hsφ
  have hsT : tsupport φ ⊆ T := fun y hy => ⟨(hsφ hy).1, mem_range_iff.2 (le_of_lt (hsφ hy).2)⟩
  have hsI : tsupport φ ⊆ ((⟨interior T, isOpen_interior⟩ : Opens (E n)) : Set (E n)) := by
    show tsupport φ ⊆ interior T
    rw [hTdef, interior_inter_range hO]; exact hsφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  set φc : E n → ℂ := fun y => (φ y : ℂ) with hφcdef
  have hφc : ContDiff ℝ ∞ φc := Complex.ofRealCLM.contDiff.comp hφ
  have hcc : HasCompactSupport φc := hcφ.comp_left Complex.ofReal_zero
  have hsc : tsupport φc ⊆ tsupport φ := tsupport_comp_subset Complex.ofReal_zero φ
  have hdφ : ∀ y v, fderiv ℝ φc y v = (fderiv ℝ φ y v : ℂ) := by
    intro y v
    have := ((Complex.ofRealCLM.hasFDerivAt).comp y
      ((hφ.differentiable (by simp)) y).hasFDerivAt).fderiv
    rw [show φc = Complex.ofRealCLM ∘ φ from rfl, this]; rfl
  have e0 := heqC φc hφc hcc (hsc.trans hsT) (fun y hy => (hsφ (hsc hy)).2)
  set main : E n → ℂ := fun y =>
    ∑ i, ∑ j, ((Jd y * gi y j i : ℝ) : ℂ) * ((fderiv ℝ φ y (axis i) : ℝ) * D j y) with hmain
  set S : Fin n → E n → ℂ := fun j y => fderiv ℝ φ y (axis j) • (cco Jd gi α j y * U y) with hS
  set W : Fin n → E n → ℂ := fun j y =>
    cco Jd gi α j y * D j y + dpart j (cco Jd gi α j) y * U y with hWdef
  have hpt : ∀ y, (Jd y : ℂ) * (∑ i, ∑ j, (gi y i j : ℂ) *
      (D i y + Complex.I * α i y * U y) * (fderiv ℝ φc y (axis j) - Complex.I * α j y * φc y) +
        Q y * U y * φc y) = main y + ∑ j, S j y + zco Jd gi α Q U D y * φc y := by
    intro y
    simp only [hdφ]
    rw [expand_pointwise]
    simp only [hmain, hS, cco, zco, Complex.real_smul]
  have hzero : ∀ y, y ∉ tsupport φ → φ y = 0 ∧ fderiv ℝ φ y = 0 := fun y hy =>
    ⟨image_eq_zero_of_notMem_tsupport hy, fderiv_of_notMem_tsupport ℝ hy⟩
  have e1 : ∫ y, (main y + ∑ j, S j y + zco Jd gi α Q U D y * φc y) =
      ∫ y, (Jd y : ℂ) * (Fc y * φc y) := by
    have a1 : ∫ y in T, (main y + ∑ j, S j y + zco Jd gi α Q U D y * φc y) =
        ∫ y, (main y + ∑ j, S j y + zco Jd gi α Q U D y * φc y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        have h := hzero y fun h' => hy (hsT h')
        simp [hmain, hS, φc, h.1, h.2]
    have a2 : ∫ y in T, (Jd y : ℂ) * (Fc y * φc y) = ∫ y, (Jd y : ℂ) * (Fc y * φc y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        have h := hzero y fun h' => hy (hsT h')
        simp [φc, h.1]
    rw [← a1, ← a2, ← e0]
    exact integral_congr_ae (Eventually.of_forall fun y => (hpt y).symm)
  have hKc : IsCompact (tsupport φ) := hcφ.isCompact
  have hcont : ∀ i j, ContinuousOn (fun y => ((Jd y * gi y j i : ℝ) : ℂ) *
      (fderiv ℝ φ y (axis i) : ℂ)) T := fun i j =>
    (Complex.continuous_ofReal.comp_continuousOn
      (hJd.continuousOn.mul (hgi j i).continuousOn)).mul
      (Complex.continuous_ofReal.comp
        (ZeroExtData.continuous_fderiv_apply hφ (axis i))).continuousOn
  have hImain : Integrable main := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    refine integrable_of_memLp_compact hKc ?_ ?_
    · have := LocalL2.smul_continuousOn (hcont i j) (hD j).1 _ hsT hKc
      convert this using 2 with y
      rw [smul_eq_mul, mul_assoc]
    · intro y hy
      simp [(hzero y hy).2]
  have hIS : ∀ j, Integrable (S j) := fun j =>
    (hW j).2.integrable_fderiv_smul hφ1 hcφ hsI
  have hIW : ∀ j, Integrable (fun y => φ y • W j y) := fun j =>
    (hW j).2.integrable_smul hφ.continuous hcφ hsI
  have hIZ : Integrable (fun y => zco Jd gi α Q U D y * φc y) := by
    refine integrable_of_memLp_compact hKc ?_ ?_
    · have := LocalL2.smul_continuousOn (c := φc) hφc.continuous.continuousOn hZ _ hsT hKc
      convert this using 2 with y
      rw [smul_eq_mul, mul_comm]
    · intro y hy
      simp [φc, (hzero y hy).1]
  have hIF : Integrable (fun y => (Jd y : ℂ) * (Fc y * φc y)) := by
    refine integrable_of_memLp_compact hKc ?_ ?_
    · have := LocalL2.smul_continuousOn (c := φc) hφc.continuous.continuousOn hJF _ hsT hKc
      convert this using 2 with y
      rw [smul_eq_mul]; ring
    · intro y hy
      simp [φc, (hzero y hy).1]
  have hibp : ∀ j, ∫ y, S j y = -∫ y, φ y • W j y := fun j =>
    (hW j).2.integral_fderiv_smul_eq_neg_integral_smul hφ1 hcφ hsI
  have hISs : Integrable (fun y => ∑ j, S j y) := integrable_finsetSum _ fun j _ => hIS j
  have hIMS : Integrable (fun y => main y + ∑ j, S j y) := hImain.add hISs
  rw [integral_add (f := fun y => main y + ∑ j, S j y) hIMS hIZ,
    integral_add (f := main) (g := fun y => ∑ j, S j y) hImain hISs,
    integral_finsetSum _ fun j _ => hIS j] at e1
  simp only [hibp] at e1
  have hfp : ∀ y, forcing Jd gi α Q Fc U D y * (φ y : ℂ) =
      (Jd y : ℂ) * (Fc y * φc y) - zco Jd gi α Q U D y * φc y + ∑ j, φ y • W j y := by
    intro y
    simp only [forcing, hWdef, φc, Complex.real_smul]
    rw [add_mul, sub_mul, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have hIWs : Integrable (fun y => ∑ j, φ y • W j y) := integrable_finsetSum _ fun j _ => hIW j
  have hIFZ : Integrable (fun y => (Jd y : ℂ) * (Fc y * φc y) - zco Jd gi α Q U D y * φc y) :=
    hIF.sub hIZ
  rw [integral_congr_ae (Eventually.of_forall hfp),
    integral_add (f := fun y => (Jd y : ℂ) * (Fc y * φc y) - zco Jd gi α Q U D y * φc y)
      (g := fun y => ∑ j, φ y • W j y) hIFZ hIWs,
    integral_sub (f := fun y => (Jd y : ℂ) * (Fc y * φc y))
      (g := fun y => zco Jd gi α Q U D y * φc y) hIF hIZ,
    integral_finsetSum _ fun j _ => hIW j]
  rw [← e1]
  simp only [Finset.sum_neg_distrib]
  ring

end LocalCalderon.G6
