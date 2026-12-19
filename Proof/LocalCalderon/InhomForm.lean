module

public import Proof.LocalCalderon.InhomJets
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.L2Space
import Proof.LocalCalderon.DirichletAbstract
import TauCeti.MeasureTheory.Function.Lp.Holder
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace ENNReal ComplexConjugate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def boundedMultiplier {b : X → ℂ} (hb : MemLp b ⊤ μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (hb.toLp b)

theorem ae_boundedMultiplier {b : X → ℂ} (hb : MemLp b ⊤ μ) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, boundedMultiplier hb f x = b x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hb.toLp b) f,
    hb.coeFn_toLp] with x hx hb'
  simpa [boundedMultiplier, hb'] using hx

variable {n : ℕ} {B : Set (E n)} (hB : volume B ≠ ⊤)

def formOperator (a : E n → Matrix (Fin n) (Fin n) ℝ) (b : E n → Fin n → ℂ)
    (c : E n → ℂ)
    (ha : ∀ i k, MemLp (fun x => (a x i k : ℂ)) ⊤ (volume.restrict B))
    (hb : ∀ i, MemLp (fun x => b x i) ⊤ (volume.restrict B))
    (hc : MemLp c ⊤ (volume.restrict B)) : euclidH10 B hB →L[ℂ] euclidH10 B hB :=
  (∑ i, ∑ k, (euclidCoord hB (some i)).adjoint ∘L boundedMultiplier (ha i k) ∘L
    euclidCoord hB (some k)) +
  (∑ i, (euclidCoord hB (some i)).adjoint ∘L boundedMultiplier (hb i) ∘L euclidCoord hB none) +
  (euclidCoord hB none).adjoint ∘L boundedMultiplier hc ∘L euclidCoord hB none

theorem ae_euclidCoord (i : Option (Fin n)) (z : euclidH10 B hB) :
    ⇑(euclidCoord hB i z) =ᵐ[volume.restrict B] fun x => (z.val x) i :=
  (EuclideanSpace.proj i : Jet n →L[ℂ] ℂ).coeFn_compLpL z.val

theorem integrable_formTerm (i j : Option (Fin n)) {c : E n → ℂ}
    (hc : MemLp c ⊤ (volume.restrict B)) (u v : euclidH10 B hB) :
    Integrable (fun x => conj (v.val x i) * (c x * u.val x j)) (volume.restrict B) := by
  let f := euclidCoord hB i v
  let g := boundedMultiplier hc (euclidCoord hB j u)
  refine (L2.integrable_inner (𝕜 := ℂ) f g).congr ?_
  filter_upwards [ae_euclidCoord hB i v, ae_euclidCoord hB j u,
    ae_boundedMultiplier hc (euclidCoord hB j u)] with x hv hu hx
  rw [RCLike.inner_apply, mul_comm]
  change conj (f x) * g x = _
  rw [show f x = v.val x i from hv, show g x = c x * euclidCoord hB j u x from hx, hu]

theorem inner_formTerm (i j : Option (Fin n)) {c : E n → ℂ}
    (hc : MemLp c ⊤ (volume.restrict B)) (u v : euclidH10 B hB) :
    ⟪v, ((euclidCoord hB i).adjoint ∘L boundedMultiplier hc ∘L euclidCoord hB j) u⟫_ℂ =
      ∫ x in B, conj (v.val x i) * (c x * u.val x j) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_euclidCoord hB i v, ae_euclidCoord hB j u,
    ae_boundedMultiplier hc (euclidCoord hB j u)] with x hv hu hx
  rw [RCLike.inner_apply, mul_comm]
  change conj (euclidCoord hB i v x) * (boundedMultiplier hc (euclidCoord hB j u)) x = _
  rw [hv, hx, hu]

theorem inner_formOperator (a : E n → Matrix (Fin n) (Fin n) ℝ) (b : E n → Fin n → ℂ)
    (c : E n → ℂ)
    (ha : ∀ i k, MemLp (fun x => (a x i k : ℂ)) ⊤ (volume.restrict B))
    (hb : ∀ i, MemLp (fun x => b x i) ⊤ (volume.restrict B))
    (hc : MemLp c ⊤ (volume.restrict B)) (u v : euclidH10 B hB) :
    ⟪v, formOperator hB a b c ha hb hc u⟫_ℂ =
      ∫ x in B, (∑ i, ∑ k, conj (v.val x (some i)) * ((a x i k : ℂ) * u.val x (some k))) +
        (∑ i, conj (v.val x (some i)) * (b x i * u.val x none)) +
        conj (v.val x none) * (c x * u.val x none) := by
  have h1 := fun i k => integrable_formTerm hB (some i) (some k) (ha i k) u v
  have h2 := fun i => integrable_formTerm hB (some i) none (hb i) u v
  have h3 := integrable_formTerm hB none none hc u v
  have h12 := integral_add
    (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun k _ => h1 i k)
    (integrable_finsetSum Finset.univ fun i _ => h2 i)
  have h123 := integral_add
    ((integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun k _ => h1 i k).add
      (integrable_finsetSum Finset.univ fun i _ => h2 i)) h3
  simp only [Pi.add_apply] at h123
  rw [h123, h12,
    integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun k _ => h1 i k),
    integral_finsetSum Finset.univ (fun i _ => h2 i)]
  simp only [formOperator, FunLike.coe_add, Pi.add_apply, inner_add_right, FunLike.coe_sum, Finset.sum_apply, inner_sum, inner_formTerm]
  congr 2
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum Finset.univ (fun k _ => h1 i k)).symm

end LocalCalderon.Thm21.Inhom
