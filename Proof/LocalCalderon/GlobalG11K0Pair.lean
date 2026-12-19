module

public import Proof.LocalCalderon.GlobalG11K0Rows
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalG11Inverse
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal ContDiff Manifold
set_option linter.style.haveILetI false

theorem memLp_tensor_two {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {a : X → ℂ} {b : Y → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 ν) :
    MemLp (fun z : X × Y => a z.1 * b z.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm (ha.aestronglyMeasurable.comp_fst.mul
    hb.aestronglyMeasurable.comp_snd)).2
  change Integrable (fun z : X × Y => ‖a z.1 * b z.2‖ ^ 2) _
  simpa only [norm_mul, mul_pow] using
    ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).1 ha).mul_prod
      ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb)

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem k0_pairing {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A₁ A₂ : Form n M} {q₁ q₂ : M → ℂ} (h₂ : SmoothForm A₂) (hq₂ : MemLp q₂ ⊤ μ)
    (hi₂ : DirichletInjective g μ A₂ q₂)
    {G : M × M → ℂ} (hG : IsGreen g μ A₁ q₁ G)
    {f : M → ℂ} {K : Set M} (hK : IsCompact K)
    (hsrc : MemLp (fun z => f z.2 * G z) 2 ((μ.restrict K).prod μ))
    {R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hR : ∀ F (hF : MemLp F 2 μ) u Du, WeakDirichlet g μ (-A₂) q₂ u Du F →
      (R (hF.toLp F) : M → ℂ) =ᵐ[μ] u)
    {K₀ : M × M → ℂ} (hK₀ : MemLp K₀ 2 ((μ.restrict K).prod μ))
    (hrow : ∀ᵐ x ∂μ.restrict K, (fun y => K₀ (x, y)) =ᵐ[μ]
      R (inhomCurryLp 2 μ (fun z => f z.2 * G z) x))
    {α ζ u v : M → ℂ} {Du Dv : Form n M}
    (hα : MemLp α 2 μ) (hαK : ∀ x ∉ K, α x = 0) (hζ : MemLp ζ 2 μ)
    (hu : WeakDirichlet g μ (-A₁) q₁ u Du α) (hv : WeakDirichlet g μ A₂ q₂ v Dv ζ) :
    ∫ z, K₀ z * (α z.1 * ζ z.2) ∂(μ.prod μ) = ∫ y, f y * u y * v y ∂μ := by
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let I : M × M → ℂ := fun z => K₀ z * (α z.1 * ζ z.2)
  let J : M × M → ℂ := fun z => ((f z.2 * G z) * v z.2) * α z.1
  have hV := h1Zero_memLp hμ hv.1
  have hαK' := hα.mono_measure (show μ.restrict K ≤ μ from Measure.restrict_le_self)
  have hI : Integrable I ((μ.restrict K).prod μ) :=
    hK₀.integrable_mul (memLp_tensor_two hαK' hζ)
  have hJ : Integrable J ((μ.restrict K).prod μ) := by
    refine (hsrc.integrable_mul (memLp_tensor_two hαK' hV)).congr ?_
    exact Eventually.of_forall fun z => by dsimp [J]; ring
  obtain ⟨_, _, hsolT⟩ := dirichlet_solvable (n := n) (M := M) hμ h₂ hq₂ hi₂
  have hpoint : ∀ᵐ x ∂μ.restrict K, ∫ y, K₀ (x, y) * ζ y ∂μ =
      ∫ y, (f y * G (x, y)) * v y ∂μ := by
    filter_upwards [hrow, hsrc.ae_memLp_prod_right] with x hr hx
    let H : M → ℂ := fun y => f y * G (x, y)
    obtain ⟨w, Dw, hw⟩ := hsolT H hx
    have hwR := hR H hx w Dw hw
    have hkw : (fun y => K₀ (x, y)) =ᵐ[μ] w := by
      rw [inhomCurryLp_of_memLp (f := fun z : M × M => f z.2 * G z) (x := x) hx] at hr
      exact hr.trans hwR
    calc
      _ = ∫ y, ζ y * w y ∂μ := integral_congr_ae (hkw.mono fun y hy => by simpa only [Function.comp_apply, mul_comm] using congrArg (· * ζ y) hy)
      _ = ∫ y, H y * v y ∂μ := dirichlet_pair hμ h₂ hq₂ hζ hx hv hw
      _ = _ := rfl
  calc
    _ = ∫ z, I z ∂((μ.restrict K).prod μ) := by
      have he : (μ.restrict K).prod μ = (μ.prod μ).restrict (K ×ˢ univ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [he]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        have hn : z.1 ∉ K := fun hp => hz ⟨hp, mem_univ _⟩
        simp [hαK z.1 hn])).symm
    _ = ∫ z, J z ∂((μ.restrict K).prod μ) := by
      rw [integral_prod _ hI, integral_prod _ hJ]
      apply integral_congr_ae
      filter_upwards [hpoint] with x hx
      have eI : ∫ y, I (x, y) ∂μ = (∫ y, K₀ (x, y) * ζ y ∂μ) * α x := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by dsimp [I]; ring
      have eJ : ∫ y, J (x, y) ∂μ = (∫ y, (f y * G (x, y)) * v y ∂μ) * α x :=
        integral_mul_const (α x) (fun y => (f y * G (x, y)) * v y)
      rw [eI, eJ, hx]
    _ = ∫ y, f y * u y * v y ∂μ := by
      rw [integral_prod_symm _ hJ]
      apply integral_congr_ae
      filter_upwards [hG.transpose α hα u Du hu] with y hy
      have e : ∫ x in K, G (x, y) * α x ∂μ = u y := by
        rw [hy]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hαK x hx]
      change (∫ x in K, J (x, y) ∂μ) = _
      rw [← e, ← integral_const_mul, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun x => by dsimp [J]; ring)

end LocalCalderon.Global.G11
