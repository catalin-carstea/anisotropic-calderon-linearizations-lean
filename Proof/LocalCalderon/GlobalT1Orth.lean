module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.SmoothDensity
public import Proof.LocalCalderon.H10Assembly
public import Proof.LocalCalderon.DirichletFredholm
public import Proof.LocalCalderon.Divergence
import Mathlib

/-! # T2 `harmonic_orth`: harmonic tests are orthogonal to `H¹₀`

For a harmonic test `v` and `H1Zero` data `(w, Dw)`, the pairing `∫ dPair g Dw v` vanishes.
Route: the functional `a ↦ ∫ Epw 0 0 (a, jet v)` on the jet space `H` vanishes on the jets of
smooth zero-trace functions (they split into real and imaginary parts, each a smooth real
function vanishing on `∂M`, and `v` is orthogonal to those); by `H_ext` it vanishes on `H`,
and `H` contains the jet of `(w, Dw)` by `exists_mem_H_of_density` and `smoothDensity`. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.T1
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
open LocalCalderon

section Aux

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

theorem mfderiv_ofReal {f : M → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (w : TangentSpace J x) :
    (show ℂ from mfderiv J 𝓘(ℝ, ℂ) (fun y => ((f y : ℝ) : ℂ)) x w) =
      (((show ℝ from mfderiv J 𝓘(ℝ, ℝ) f x w) : ℝ) : ℂ) := by
  have := ContinuousLinearMap.mvfderiv_comp_apply Complex.ofRealCLM
    (hf.mdifferentiableAt (by norm_num) (x := x)) w
  exact this

theorem sum_eq_inner (g : Metric (m + 1) M) (x : M) (f h : M → ℝ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (gram g x)⁻¹ i j *
        (show ℝ from mfderiv J 𝓘(ℝ, ℝ) f x (basisAt x i)) *
        (show ℝ from mfderiv J 𝓘(ℝ, ℝ) h x (basisAt x j))) =
      g.inner x (grad g f x) (grad g h x) := by
  rw [inner_grad_left]
  unfold grad
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [map_smul]
  erw [smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_right_comm _ _ _

theorem cast_sum {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ) (a b : Fin k → ℝ) :
    (∑ i : Fin k, ∑ j : Fin k, ((G i j : ℝ) : ℂ) * ((a i : ℝ) : ℂ) * ((b j : ℝ) : ℂ)) =
      ((∑ i : Fin k, ∑ j : Fin k, G i j * a i * b j : ℝ) : ℂ) := by
  push_cast
  rfl

variable (𝒜 : FinAtlas (m + 1) M) (g : Metric (m + 1) M)

theorem epw_zero_jet (u v : M → ℂ) (Du Dv : Form (m + 1) M) (x : M) :
    𝒜.Epw g (0 : Form (m + 1) M) (0 : M → ℂ) x (𝒜.jet u Du x) (𝒜.jet v Dv x) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((gram g x)⁻¹ i j : ℝ) : ℂ) *
        Du x (basisAt x i) * Dv x (basisAt x j) := by
  rw [𝒜.contraction_sel g x (Du x) (Dv x)]
  simp [FinAtlas.Epw, FinAtlas.Ac, FinAtlas.jet]

end Aux

section Main

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

local notation "J" => 𝓡∂ (m + 1)

theorem harmonic_orth_aux {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {v : M → ℝ} (hvs : ContMDiff J 𝓘(ℝ, ℝ) ∞ v)
    (hvh : ∀ v' : M → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ v' → EqOn v' 0 ((J).boundary M) →
      ∫ x, g.inner x (grad g v x) (grad g v' x) ∂μ = 0)
    {w : M → ℂ} {Dw : Form (m + 1) M} (hw : H1Zero w Dw) :
    ∫ x, dPair g Dw v x ∂μ = 0 := by
  haveI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := M)
  have hA : SmoothForm (0 : Form (m + 1) M) := fun p i => by
    show ContDiffOn ℝ ∞ (fun _ => (0 : ℂ)) _
    exact contDiffOn_const
  have hq : MemLp (0 : M → ℂ) ⊤ μ := MemLp.zero
  obtain ⟨Λ, hc⟩ := 𝒜.exists_coeffs g hA hq
  obtain ⟨a, haH, hae⟩ := 𝒜.exists_mem_H_of_density hμ (fun x i j => (hc.hΛ x i j).1)
    (SmoothDens.smoothDensity g hμ) hw
  set vc : M → ℂ := fun x => ((v x : ℝ) : ℂ) with hvcdef
  have hvc : ContMDiff J 𝓘(ℝ, ℂ) ∞ vc := Complex.ofRealCLM.contDiff.contMDiff.comp hvs
  set z := (𝒜.memLp_jet (μ := μ) hvc).toLp _ with hz
  have hzae : (z : M → Jet (m + 1)) =ᵐ[μ] 𝒜.jet vc (dform vc) :=
    MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) hvc)
  let ℓ : 𝒜.H μ →L[ℂ] ℂ := ((hc.Bt).flip z).comp (𝒜.H μ).subtypeL
  have hℓ : ∀ b : 𝒜.H μ, ℓ b =
      ∫ x, 𝒜.Epw g (0 : Form (m + 1) M) (0 : M → ℂ) x
        ((b : Lp (Jet (m + 1)) 2 μ) x) (z x) ∂μ := fun b => rfl
  have hdv : ∀ x (j : Fin (m + 1)), dform vc x (basisAt x j) =
      (((show ℝ from mfderiv J 𝓘(ℝ, ℝ) v x (basisAt x j)) : ℝ) : ℂ) := fun x j =>
    mfderiv_ofReal hvs x _
  -- real-valued test functions
  have hreal : ∀ ψr : M → ℝ, ∀ (h1 : ContMDiff J 𝓘(ℝ, ℝ) ∞ ψr) (h2 : EqOn ψr 0 ((J).boundary M)),
      ℓ ⟨𝒜.ι μ ⟨fun x => ((ψr x : ℝ) : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp h1,
        fun x hx => by simp [h2 hx]⟩,
        𝒜.ι_mem_H μ _⟩ = 0 := by
    intro ψr h1 h2
    have hψc : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun x => ((ψr x : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.contMDiff.comp h1
    rw [hℓ]
    have hpt : ∀ᵐ x ∂μ, 𝒜.Epw g (0 : Form (m + 1) M) (0 : M → ℂ) x
        ((𝒜.ι μ ⟨fun x => ((ψr x : ℝ) : ℂ), hψc, fun x hx => by simp [h2 hx]⟩ :
          Lp (Jet (m + 1)) 2 μ) x) (z x) =
        ((g.inner x (grad g v x) (grad g ψr x) : ℝ) : ℂ) := by
      filter_upwards [𝒜.coeFn_ι μ ⟨fun x => ((ψr x : ℝ) : ℂ), hψc, fun x hx => by simp [h2 hx]⟩,
        hzae] with x hx1 hx2
      show 𝒜.Epw g (0 : Form (m + 1) M) (0 : M → ℂ) x
        ((𝒜.ι μ ⟨fun x => ((ψr x : ℝ) : ℂ), hψc, fun x hx => by simp [h2 hx]⟩ :
          Lp (Jet (m + 1)) 2 μ) x) (z x) = _
      rw [hx1, hx2, epw_zero_jet 𝒜 g]
      have e1 : ∀ i, dform (fun y => ((ψr y : ℝ) : ℂ)) x (basisAt x i) =
          (((show ℝ from mfderiv J 𝓘(ℝ, ℝ) ψr x (basisAt x i)) : ℝ) : ℂ) := fun i =>
        mfderiv_ofReal h1 x _
      simp only [e1, hdv]
      rw [g.symm x (grad g v x) (grad g ψr x), ← sum_eq_inner g x ψr v]
      exact cast_sum (gram g x)⁻¹ (fun i => (show ℝ from mfderiv J 𝓘(ℝ, ℝ) ψr x (basisAt x i)))
        (fun j => (show ℝ from mfderiv J 𝓘(ℝ, ℝ) v x (basisAt x j)))
    rw [integral_congr_ae hpt, integral_complex_ofReal, hvh ψr h1 h2]
    simp
  -- all smooth zero-trace functions
  have hall : ∀ φ : testSub m M, ℓ ⟨𝒜.ι μ φ, 𝒜.ι_mem_H μ φ⟩ = 0 := by
    intro φ
    obtain ⟨φf, hφs, hφb⟩ := φ
    have hre : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun x => (φf x).re) :=
      Complex.reCLM.contDiff.contMDiff.comp hφs
    have him : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun x => (φf x).im) :=
      Complex.imCLM.contDiff.contMDiff.comp hφs
    have hre0 : EqOn (fun x => (φf x).re) 0 ((J).boundary M) := fun x hx => by
      simp [hφb hx]
    have him0 : EqOn (fun x => (φf x).im) 0 ((J).boundary M) := fun x hx => by
      simp [hφb hx]
    have hsplit : (⟨φf, hφs, hφb⟩ : testSub m M) =
        ⟨fun x => (((φf x).re : ℝ) : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hre,
          fun x hx => by simp [hre0 hx]⟩ +
        Complex.I • (⟨fun x => (((φf x).im : ℝ) : ℂ),
          Complex.ofRealCLM.contDiff.contMDiff.comp him, fun x hx => by simp [him0 hx]⟩ :
          testSub m M) := by
      apply Subtype.ext
      funext x
      simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm]
      exact (Complex.re_add_im (φf x)).symm
    have hmem : (⟨𝒜.ι μ ⟨φf, hφs, hφb⟩, 𝒜.ι_mem_H μ _⟩ : 𝒜.H μ) =
        ⟨𝒜.ι μ ⟨fun x => (((φf x).re : ℝ) : ℂ),
          Complex.ofRealCLM.contDiff.contMDiff.comp hre, fun x hx => by simp [hre0 hx]⟩,
          𝒜.ι_mem_H μ _⟩ +
        Complex.I • (⟨𝒜.ι μ ⟨fun x => (((φf x).im : ℝ) : ℂ),
          Complex.ofRealCLM.contDiff.contMDiff.comp him, fun x hx => by simp [him0 hx]⟩,
          𝒜.ι_mem_H μ _⟩ : 𝒜.H μ) := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul]
      rw [← map_smul, ← map_add, ← hsplit]
    rw [hmem, map_add, map_smul, hreal _ hre hre0, hreal _ him him0]
    simp
  have hℓ0 : ℓ = 0 := by
    have := FinAtlas.H_ext 𝒜 μ (f := fun b => ℓ b) (g := fun _ => (0 : ℂ)) ℓ.continuous
      continuous_const (fun φ => hall φ)
    ext b
    exact congrFun this b
  have h0 := hℓ ⟨a, haH⟩
  rw [hℓ0] at h0
  change (0 : ℂ) = _ at h0
  have hpt : ∀ᵐ x ∂μ, 𝒜.Epw g (0 : Form (m + 1) M) (0 : M → ℂ) x ((a : M → Jet (m + 1)) x) (z x) =
      dPair g Dw v x := by
    filter_upwards [hae, hzae] with x hx1 hx2
    rw [hx1, hx2, epw_zero_jet 𝒜 g]
    unfold dPair
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hdv x j]
  rw [← integral_congr_ae hpt]
  exact h0.symm

end Main

end LocalCalderon.Global.T1

namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

section Stmt

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- T2. Harmonic tests are orthogonal to `H¹₀`. -/
theorem harmonic_orth : harmonic_orthStmt n M := by
  intro _ _ _ _ _ _ g μ hμ Γ v hv w Dw hw
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact T1.harmonic_orth_aux hμ hv.1 (fun v' h1 h2 => hv.2.2 v' h1 h2) hw

end Stmt

end LocalCalderon.Global
