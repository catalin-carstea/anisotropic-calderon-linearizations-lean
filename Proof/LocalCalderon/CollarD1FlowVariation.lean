module

public import Proof.LocalCalderon.CollarD1FlowConormal
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set
open LocalCalderon.Thm21
open scoped ContDiff NNReal

/-- Initial-point variations of a smooth flow satisfy its linearized ODE. -/
theorem collar_flow_variation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (W : X → X) {K : ℝ≥0} (hK : LipschitzWith K W)
    (hW : ContDiff ℝ ∞ W) (x u : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ
      (fun q : X × ℝ => ODE.globalSolution W hK q.1 q.2) (x, s) (u, 0))
      (fderiv ℝ W (ODE.globalSolution W hK x t)
        (fderiv ℝ (fun q : X × ℝ => ODE.globalSolution W hK q.1 q.2) (x, t) (u, 0))) t := by
  let F : X × ℝ → X := fun q => ODE.globalSolution W hK q.1 q.2
  have hF : ContDiff ℝ ∞ F := (collar_cutoff_flow W hK hW).1
  have hDF : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hs (q : X × ℝ) : fderiv ℝ F q (0, 1) = W (F q) := by
    have hq := (hF.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    change HasDerivAt (fun t : ℝ => F (q.1, t)) _ q.2 at hq
    have ho := ODE.hasDerivAt_globalSolution W hK q.1 q.2
    exact hq.unique ho
  have hL := ((hDF (x, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).clm_apply
      (hasDerivAt_const t ((u, 0) : X × ℝ))
  have hB := ((hDF (x, t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)).clm_apply
    (hasFDerivAt_const ((0, 1) : X × ℝ) x)
  have hR := ((hW.differentiable (by simp) (F (x, t))).hasFDerivAt.comp x
    ((hF.differentiable (by simp) (x, t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)))
  have heq : (fun z : X => fderiv ℝ F (z, t) (0, 1)) = fun z => W (F (z, t)) := by
    funext z; exact hs (z, t)
  change HasFDerivAt (fun z : X => fderiv ℝ F (z, t) (0, 1)) _ x at hB
  rw [heq] at hB
  change HasFDerivAt (fun z : X => W (F (z, t))) _ x at hR
  have hm := congrArg (fun L : X →L[ℝ] X => L u) (hB.unique hR)
  have hFAt : ContDiffAt ℝ ∞ F (x, t) := hF.contDiffAt
  have hsym := hFAt.isSymmSndFDerivAt (by simp) (0, 1) (u, 0)
  have hm' : fderiv ℝ (fderiv ℝ F) (x, t) (u, 0) (0, 1) =
      fderiv ℝ W (F (x, t)) (fderiv ℝ F (x, t) (u, 0)) := by
    simpa using hm
  change HasDerivAt (fun s : ℝ => fderiv ℝ F (x, s) (u, 0)) _ t at hL
  simp only [map_zero, add_zero] at hL
  rw [hsym, hm'] at hL
  exact hL

/-- Variational form of the Poincaré-Cartan calculation. If the varied Hamiltonian energy
is constant and the differentiated quadratic Euler identity holds, the momentum pairing
with the spatial variation is constant in time. -/
theorem collar_characteristic_pairing {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (p a b hx hp hpa : ℝ → X) (S : Set ℝ)
    (hS : IsOpen S) (hSc : IsPreconnected S)
    (hpder : ∀ t ∈ S, HasDerivAt p (-hx t) t)
    (hader : ∀ t ∈ S, HasDerivAt a (hpa t) t)
    (henergy : ∀ t ∈ S, inner ℝ (hx t) (a t) + inner ℝ (hp t) (b t) = 0)
    (heuler : ∀ t ∈ S, inner ℝ (b t) (hp t) + inner ℝ (p t) (hpa t) =
      2 * (inner ℝ (hx t) (a t) + inner ℝ (hp t) (b t)))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    inner ℝ (p t₁) (a t₁) = inner ℝ (p t₂) (a t₂) := by
  have h (t : ℝ) (ht : t ∈ S) : HasDerivAt (fun s => inner ℝ (p s) (a s)) 0 t := by
    have hd := (hpder t ht).inner ℝ (hader t ht)
    have hz : inner ℝ (p t) (hpa t) + inner ℝ (-hx t) (a t) = 0 := by
      have h1 := henergy t ht
      have h2 := heuler t ht
      have hc : inner ℝ (b t) (hp t) = inner ℝ (hp t) (b t) := real_inner_comm _ _
      simp only [inner_neg_left] at *
      linarith [hc]
    rw [hz] at hd
    exact hd
  exact hS.is_const_of_deriv_eq_zero hSc (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (h t ht).deriv) ht₁ ht₂

/-- The position component of the Poisson tensor is the momentum derivative. -/
theorem collarPhaseJ_position_pairing {n : ℕ} (a : CollarPhase n →L[ℝ] ℝ) (p : E n) :
    inner ℝ p (collarPhaseJ n a).1 = a (collarPhaseP n p) := by
  rw [real_inner_comm]
  change inner ℝ ((InnerProductSpace.toDual ℝ (E n)).symm (a.comp (collarPhaseP n))) p = _
  exact InnerProductSpace.toDual_symm_apply

/-- Euler's identity for the quadratic metric Hamiltonian. -/
theorem collarMetricHamiltonian_euler {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (vert : Fin n) (x p : E n) (lam : ℝ)
    (hH : DifferentiableAt ℝ (collarMetricHamiltonian g ε vert) (x, p, lam)) :
    fderiv ℝ (collarMetricHamiltonian g ε vert) (x, p, lam) (collarPhaseP n p) =
      2 * collarMetricHamiltonian g ε vert (x, p, lam) := by
  let H := collarMetricHamiltonian g ε vert
  have hf : HasFDerivAt H (fderiv ℝ H (x, p, lam)) (x, (1 : ℝ) • p, lam) := by
    simpa using hH.hasFDerivAt
  have hcurve : HasDerivAt (fun c : ℝ => (x, c • p, lam)) (collarPhaseP n p) 1 := by
    have h := (hasDerivAt_const (1 : ℝ) x).prodMk
      (((hasDerivAt_id (1 : ℝ)).smul_const p).prodMk (hasDerivAt_const (1 : ℝ) lam))
    simpa [collarPhaseP] using h
  have h1 := hf.comp_hasDerivAt 1 hcurve
  have h2 : HasDerivAt (fun c : ℝ => c ^ 2 * H (x, p, lam)) (2 * H (x, p, lam)) 1 := by
    convert ((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (H (x, p, lam)) using 1 <;> norm_num
  have heq : (fun c : ℝ => H (x, c • p, lam)) = fun c => c ^ 2 * H (x, p, lam) := by
    funext c; exact collarMetricHamiltonian_smul g ε vert x p lam c
  change HasDerivAt (fun c : ℝ => H (x, c • p, lam)) _ 1 at h1
  rw [heq] at h1
  exact h1.unique h2

/-- Differentiating conservation of energy gives conservation of its first variation. -/
theorem collarHamiltonianFlow_energy_variation {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    (J : (X →L[ℝ] ℝ) →L[ℝ] X) (hJ : ∀ a : X →L[ℝ] ℝ, a (J a) = 0)
    (H : X → ℝ) (hH : ContDiff ℝ ∞ H) (φ : X → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ)
    {K : ℝ≥0} (hK : LipschitzWith K (collarHamiltonianField J H φ)) (x u : X) (t : ℝ) :
    fderiv ℝ H (ODE.globalSolution (collarHamiltonianField J H φ) hK x t)
      (fderiv ℝ (fun q : X × ℝ => ODE.globalSolution (collarHamiltonianField J H φ) hK q.1 q.2)
        (x, t) (u, 0)) = fderiv ℝ H x u := by
  let W := collarHamiltonianField J H φ
  let F : X × ℝ → X := fun q => ODE.globalSolution W hK q.1 q.2
  have hW : ContDiff ℝ ∞ W := (collarHamiltonianField_properties J hJ H hH φ hφ hcompact).1
  have hF : Differentiable ℝ F := (collar_cutoff_flow W hK hW).1.differentiable (by simp)
  have hchain := (hH.differentiable (by simp) (F (x, t))).hasFDerivAt.comp x
    ((hF (x, t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t))
  have heq : (fun z : X => H (F (z, t))) = H := by
    funext z
    exact collarHamiltonianFlow_energy J hJ H hH φ hφ hcompact hK z t
  change HasFDerivAt (fun z : X => H (F (z, t))) _ x at hchain
  rw [heq] at hchain
  have hu := congrArg (fun L : X →L[ℝ] ℝ => L u)
    (hchain.unique (hH.differentiable (by simp) x).hasFDerivAt)
  exact hu

/-- The momentum component of the Poisson tensor is minus the position derivative. -/
theorem collarPhaseJ_momentum_pairing {n : ℕ} (a : CollarPhase n →L[ℝ] ℝ) (v : E n) :
    inner ℝ (collarPhaseJ n a).2.1 v = -a (collarPhaseX n v) := by
  change inner ℝ (-((InnerProductSpace.toDual ℝ (E n)).symm (a.comp (collarPhaseX n)))) v = _
  rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
  rfl

/-- Hamilton's equations, paired with a variation in which the parameter is frozen. -/
theorem collarPhaseJ_pairing {n : ℕ} (a : CollarPhase n →L[ℝ] ℝ) (v : CollarPhase n)
    (hv : v.2.2 = 0) :
    a v = inner ℝ (collarPhaseJ n a).1 v.2.1 -
      inner ℝ (collarPhaseJ n a).2.1 v.1 := by
  have hv' : v = collarPhaseX n v.1 + collarPhaseP n v.2.1 := by
    rcases v with ⟨x, p, l⟩
    simp only at hv
    subst l
    simp [collarPhaseX, collarPhaseP]
  rw [hv', map_add, collarPhaseJ_momentum_pairing]
  rw [real_inner_comm, collarPhaseJ_position_pairing]
  simp [collarPhaseX, collarPhaseP]
  ring

end LocalCalderon.Thm21.Geom.Construct
