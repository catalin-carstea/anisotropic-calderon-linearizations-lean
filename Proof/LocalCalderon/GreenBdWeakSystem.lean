module

public import Proof.LocalCalderon.GreenBdRealDivergence
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Set Filter TauCeti TauCeti.PDE
open LocalCalderon.Thm21.GK0
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

def component (b : Bool) : ℂ →L[ℝ] ℝ := if b then Complex.imCLM else Complex.reCLM

def componentBasis (b : Bool) : ℂ := if b then Complex.I else 1

def systemDrift (L : Op n) (m : E n → Matrix (Fin n) (Fin n) ℝ) (a b : Bool) (x : E n) : E n :=
  ∑ j, (-component b (L.b x j * componentBasis a) -
    if a = b then ∑ i, d1 (fun y => m y i j) i x else 0) • axis j

def systemMass (L : Op n) (a b : Bool) (x : E n) : ℝ :=
  -component b (L.c x * componentBasis a)

theorem systemDrift_smooth {L : Op n} {Ω : Opens (E n)}
    {m : E n → Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ j, ContDiffOn ℝ ∞ (fun x => L.b x j) Ω)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) Ω) (a b : Bool) :
    ContDiffOn ℝ ∞ (systemDrift L m a b) Ω := by
  apply ContDiffOn.sum
  intro j _
  have hdiv : ContDiffOn ℝ ∞ (fun x => if a = b then ∑ i, d1 (fun y => m y i j) i x else 0) Ω := by
    split
    · apply ContDiffOn.sum
      intro i _
      exact ((hm i j).fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const
    · exact contDiffOn_const
  exact (((component b).contDiff.comp_contDiffOn ((hb j).mul contDiffOn_const)).neg.sub hdiv).smul
    (contDiffOn_const (c := axis j))

theorem systemMass_smooth {L : Op n} {Ω : Opens (E n)}
    (hc : ContDiffOn ℝ ∞ L.c Ω) (a b : Bool) :
    ContDiffOn ℝ ∞ (systemMass L a b) Ω :=
  ((component b).contDiff.comp_contDiffOn (hc.mul contDiffOn_const)).neg

private theorem component_decompose (z : ℂ) :
    (∑ a : Bool, (component a z : ℂ) * componentBasis a) = z := by
  rw [Fintype.sum_bool]
  simpa only [component, componentBasis, Bool.false_eq_true, ite_false, ite_true, Complex.reCLM_apply,
    Complex.imCLM_apply, mul_one, add_comm] using Complex.re_add_im z

/-- The two components share the same principal energy form. The drift
and potential encode exactly the lower-order terms of the complex equation. -/
theorem normalized_weak_system {L : Op n} {Ω : Opens (E n)}
    {m : E n → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Ω : Set (E n)) m lam Lam)
    (hm : ∀ x ∈ Ω, L.a x = cplx (m x))
    (hc : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) Ω)
    (hm₀ : ∀ i j, MemLp (fun x => m x i j) ⊤ (volume.restrict (Ω : Set (E n))))
    (hm₁ : ∀ i j, MemLp (d1 (fun x => m x i j) i) ⊤ (volume.restrict (Ω : Set (E n))))
    {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hu : HasWeakFDerivOn volume Ω u Du) (hDu : HasWeakFDerivOn volume Ω Du D2u)
    (hEq : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), L.jet u Du D2u x = 0)
    (hg : MemLp Du 2 (volume.restrict (Ω : Set (E n))))
    (w : Bool → Wkp (volume : Measure (E n)) Ω 2 2)
    (hw : ∀ b, (Wkp.value 2 (w b) : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))]
      fun x => component b (u x))
    (b : Bool) (v : W1p0 (volume : Measure (E n)) Ω 2) :
    let U := fun a => Wkp.lowerOrder 1 (w a)
    energyFormH1 m 0 0 (U b) (v : W1p volume Ω 2) =
      ∫ x in Ω, (∑ a, (⟪systemDrift L m a b x, W1p.gradient (U a) x⟫_ℝ +
          systemMass L a b x * W1p.value (U a) x)) * W1p.value (v : W1p volume Ω 2) x := by
  intro U
  rw [normalized_component_energy hell hm hc hm₀ hm₁ hu hDu hEq hg (component b) (w b) (hw b) v]
  apply integral_congr_ae
  have hv (a : Bool) : (W1p.value (U a) : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))]
      fun x => component a (u x) := by
    change (W1p.value (Wkp.lowerOrder 1 (w a)) : E n → ℝ) =ᵐ[_] _
    rw [← Wkp.value_one, ← Wkp.value_succ]
    exact hw a
  have hgr (a : Bool) := (wkp_derivs_of_value (component a) hu hDu (w a) (hw a)).1
  simp only [Wkp.iteratedGradient_zero] at hgr
  filter_upwards [Filter.eventually_all.2 hv, Filter.eventually_all.2 hgr] with x hx hgx
  congr 1
  have hbLine (a : Bool) (j : Fin n) :
      ⟪axis j, W1p.gradient (U a) x⟫_ℝ = component a (Du x (axis j)) := by
    rw [real_inner_comm]
    change ⟪W1p.gradient (Wkp.lowerOrder 1 (w a)) x, axis j⟫_ℝ = _
    rw [hgx a, gradCLM_apply]
  have hsplit (z q : ℂ) : (∑ a : Bool, component b (q * componentBasis a) * component a z) =
      component b (q * z) := by
    conv_rhs => rw [← component_decompose z, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [show q * ((component a z : ℂ) * componentBasis a) =
      component a z • (q * componentBasis a) by rw [Complex.real_smul]; ring, map_smul, smul_eq_mul]
    ring
  simp only [systemDrift, systemMass, sum_inner, real_inner_smul_left, hbLine, hx]
  simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a j =>
    component b (L.b x j * componentBasis a) * component a (Du x (axis j)))]
  simp_rw [hsplit]
  have hdiag : (∑ a : Bool, ∑ j, (if a = b then ∑ i, d1 (fun y => m y i j) i x else 0) *
      component a (Du x (axis j))) =
      ∑ j, (∑ i, d1 (fun y => m y i j) i x) * component b (Du x (axis j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hdiag, Finset.sum_comm]
  simp only [Finset.sum_mul, map_add, map_sum]
  ring

end LocalCalderon.Thm21.GB
