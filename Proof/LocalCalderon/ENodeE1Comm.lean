module
public import Proof.LocalCalderon.ProductUCPEquiv
public import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

/-! # E1 support: the commutator of a second-order operator with a cutoff

`e12J A b σ` is the principal and first-order part of an operator on the product acting along the
coordinate directions `σ` (the `x`-directions `Sum.inl` or the `y`-directions `Sum.inr`).  Its
commutator with multiplication by `Θ` is `-∑ₖ Wₖ ∂ₖ + V` (`e12_J_comm`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.PU
open scoped ContDiff Topology

variable {n : ℕ}

/-- Principal and first-order part of an operator acting along the directions `σ`. -/
def e12J (A : P n → Matrix (Fin n) (Fin n) ℂ) (b : P n → Fin n → ℂ) (σ : Fin n → Fin n ⊕ Fin n)
    (φ : P n → ℂ) (p : P n) : ℂ :=
  -(∑ i, ∑ k, A p i k * pd (pd φ (σ k)) (σ i) p) + ∑ i, b p i * pd φ (σ i) p

/-- First-order commutator coefficients `Wₖ = ∑ᵢ (Aᵢₖ + Aₖᵢ) ∂ᵢΘ`. -/
def e12W (A : P n → Matrix (Fin n) (Fin n) ℂ) (Θ : P n → ℂ) (σ : Fin n → Fin n ⊕ Fin n)
    (k : Fin n) (p : P n) : ℂ :=
  ∑ i, (A p i k + A p k i) * pd Θ (σ i) p

/-- Zeroth-order commutator coefficient `V = -∑ Aᵢₖ ∂ᵢ∂ₖΘ + ∑ bᵢ ∂ᵢΘ`. -/
def e12V (A : P n → Matrix (Fin n) (Fin n) ℂ) (b : P n → Fin n → ℂ) (Θ : P n → ℂ)
    (σ : Fin n → Fin n ⊕ Fin n) (p : P n) : ℂ :=
  -(∑ i, ∑ k, A p i k * pd (pd Θ (σ k)) (σ i) p) + ∑ i, b p i * pd Θ (σ i) p

theorem e12_pd_add {f g : P n → ℂ} {p : P n} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (s : Fin n ⊕ Fin n) :
    pd (fun q => f q + g q) s p = pd f s p + pd g s p := by
  have h := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  unfold pd; rw [show (fun q => f q + g q) = f + g from rfl, h]; rfl

theorem e12_pd_mul {f g : P n → ℂ} {p : P n} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (s : Fin n ⊕ Fin n) :
    pd (fun q => f q * g q) s p = pd f s p * g p + f p * pd g s p := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  unfold pd; rw [show (fun q => f q * g q) = f * g from rfl, h]
  simp only [    show ∀ (a b : ℂ) (L M : P n →L[ℝ] ℂ) (v : P n), (a • L + b • M) v = a * L v + b * M v from
      fun a b L M v => rfl]
  ring

theorem e12_pd_congr {f g : P n → ℂ} {p : P n} (h : f =ᶠ[𝓝 p] g) (s : Fin n ⊕ Fin n) :
    pd f s p = pd g s p := by
  unfold pd; rw [h.fderiv_eq]

theorem e12_pd_eq_zero_of_eventually {f : P n → ℂ} {p : P n} {c : ℂ}
    (h : f =ᶠ[𝓝 p] fun _ => c) (s : Fin n ⊕ Fin n) : pd f s p = 0 := by
  rw [e12_pd_congr h]; unfold pd; simp

theorem e12_pd_eventually_zero {f : P n → ℂ} {p : P n} {c : ℂ}
    (h : f =ᶠ[𝓝 p] fun _ => c) (s : Fin n ⊕ Fin n) : pd f s =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [h.eventuallyEq_nhds] with q hq
  exact e12_pd_eq_zero_of_eventually hq s

theorem e12_pd2_mul {f g : P n → ℂ} {p : P n} (hf : ContDiffAt ℝ 2 f p)
    (hg : ContDiffAt ℝ 2 g p) (s t : Fin n ⊕ Fin n) :
    pd (pd (fun q => f q * g q) t) s p =
      pd (pd f t) s p * g p + pd f t p * pd g s p + pd f s p * pd g t p +
        f p * pd (pd g t) s p := by
  have hev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 f q ∧ ContDiffAt ℝ 2 g q :=
    (hf.eventually (by simp)).and (hg.eventually (by simp))
  have h1 : pd (fun q => f q * g q) t =ᶠ[𝓝 p] fun q => pd f t q * g q + f q * pd g t q := by
    filter_upwards [hev] with q hq
    exact e12_pd_mul (hq.1.differentiableAt (by norm_num)) (hq.2.differentiableAt (by norm_num)) t
  have hf1 := hf.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hg1 := hg.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hft := differentiableAt_pd hf t
  have hgt := differentiableAt_pd hg t
  rw [e12_pd_congr h1, e12_pd_add (f := fun q => pd f t q * g q) (g := fun q => f q * pd g t q)
    (hft.mul hg1) (hf1.mul hgt), e12_pd_mul hft hg1,
    e12_pd_mul hf1 hgt]
  ring

/-- **Commutator formula.** -/
theorem e12_J_comm (A : P n → Matrix (Fin n) (Fin n) ℂ) (b : P n → Fin n → ℂ)
    (σ : Fin n → Fin n ⊕ Fin n) {Θ φ : P n → ℂ} {p : P n} (hΘ : ContDiffAt ℝ 2 Θ p)
    (hφ : ContDiffAt ℝ 2 φ p) :
    e12J A b σ (fun q => Θ q * φ q) p - Θ p * e12J A b σ φ p =
      -(∑ k, e12W A Θ σ k p * pd φ (σ k) p) + e12V A b Θ σ p * φ p := by
  have hΘ1 := hΘ.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hφ1 := hφ.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  simp only [e12J, e12W, e12V, e12_pd2_mul hΘ hφ, e12_pd_mul hΘ1 hφ1]
  have e1 : ∑ i, ∑ k, A p i k * (pd Θ (σ k) p * pd φ (σ i) p) =
      ∑ k, ∑ i, A p k i * pd Θ (σ i) p * pd φ (σ k) p := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ i, ∑ k, A p i k * (pd Θ (σ i) p * pd φ (σ k) p) =
      ∑ k, ∑ i, A p i k * pd Θ (σ i) p * pd φ (σ k) p := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have e3 : ∑ k, (∑ i, (A p i k + A p k i) * pd Θ (σ i) p) * pd φ (σ k) p =
      ∑ k, ∑ i, A p i k * pd Θ (σ i) p * pd φ (σ k) p +
        ∑ k, ∑ i, A p k i * pd Θ (σ i) p * pd φ (σ k) p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsplit : ∀ i k, A p i k * (pd (pd Θ (σ k)) (σ i) p * φ p + pd Θ (σ k) p * pd φ (σ i) p +
      pd Θ (σ i) p * pd φ (σ k) p + Θ p * pd (pd φ (σ k)) (σ i) p) =
      A p i k * pd (pd Θ (σ k)) (σ i) p * φ p + A p i k * (pd Θ (σ k) p * pd φ (σ i) p) +
      A p i k * (pd Θ (σ i) p * pd φ (σ k) p) + Θ p * (A p i k * pd (pd φ (σ k)) (σ i) p) :=
    fun i k => by ring
  have e4 : Θ p * ∑ i, b p i * pd φ (σ i) p = ∑ i, Θ p * b p i * pd φ (σ i) p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e5 : ∑ i, b p i * (pd Θ (σ i) p * φ p) = (∑ i, b p i * pd Θ (σ i) p) * φ p := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have e6 : ∑ i, b p i * (Θ p * pd φ (σ i) p) = ∑ i, Θ p * b p i * pd φ (σ i) p :=
    Finset.sum_congr rfl fun i _ => by ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2, e3, mul_add,
    ← Finset.sum_mul]
  rw [e4, e5, e6]
  ring

/-- The `y`-action of an operator, in product coordinates. -/
theorem e12_inY_app (L : Op n) {φ : P n → ℂ} (hφ : ContDiff ℝ ∞ φ) (p : P n) :
    inY L.app φ p = e12J (fun q => L.a q.2) (fun q => L.b q.2) Sum.inr φ p + L.c p.2 * φ p := by
  rcases p with ⟨x, y⟩
  have hφp : ContDiffAt ℝ 2 φ (x, y) := hφ.contDiffAt.of_le (by simp)
  have hsl : ContDiffAt ℝ 2 (fun y' => φ (x, y')) y :=
    hφp.comp y (contDiffAt_const.prodMk contDiffAt_id)
  show L.app (fun y' => φ (x, y')) y = _
  rw [Op.app_eq_d L hsl]
  simp only [e12J, d2_slice_snd hφp, d1_slice_snd (hφp.differentiableAt (by norm_num))]

/-- The `x`-action of the formal transpose, in product coordinates. -/
theorem e12_inX_appT (L : Op n) {U : Set (E n)} (hU : IsOpen U)
    (ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => L.a x i k) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => L.b x i) U) {φ : P n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {p : P n} (hp : p.1 ∈ U) :
    inX L.appT φ p =
      e12J (fun q => (Lt L).a q.1) (fun q => (Lt L).b q.1) Sum.inl φ p + (Lt L).c p.1 * φ p := by
  rcases p with ⟨x, y⟩
  have hφp : ContDiffAt ℝ 2 φ (x, y) := hφ.contDiffAt.of_le (by simp)
  have hsl : ContDiffAt ℝ 2 (fun x' => φ (x', y)) x :=
    hφp.comp x (contDiffAt_id.prodMk contDiffAt_const)
  show L.appT (fun x' => φ (x', y)) x = _
  rw [Op.appT_eq L hU ha hb hsl hp, Op.app_eq_d _ hsl]
  simp only [e12J, d2_slice_fst hφp, d1_slice_fst (hφp.differentiableAt (by norm_num))]

end LocalCalderon.Thm21.E12
