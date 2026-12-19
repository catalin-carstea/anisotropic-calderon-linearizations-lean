module
public import Proof.LocalCalderon.ENodeE5RemTest
public import Proof.LocalCalderon.ENodeE5PairData
import Proof.LocalCalderon.ENodeE3MassE
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

def tailTest (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) {q : ℕ}
    (g F : E n → ℂ) (Uf : Fin q → E n → ℂ) (c : E n → Fin q → ℂ) (p : P n) : ℂ :=
  g p.1 * e3β S θ₀ m s (fun y => (S.C.χ y : ℂ) * F y) p -
    ∑ k, (g p.1 * c p.1 k) * e3β S θ₀ m s (fun y => (S.C.χ y : ℂ) * Uf k y) p

private theorem integral_mul_sub_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℕ} (a f : α → ℂ) (g : Fin q → α → ℂ)
    (hf : Integrable (fun p => a p * f p) μ)
    (hg : ∀ k, Integrable (fun p => a p * g k p) μ) :
    (∫ p, a p * (f p - ∑ k, g k p) ∂μ) =
      (∫ p, a p * f p ∂μ) - ∑ k, ∫ p, a p * g k p ∂μ := by
  simp_rw [mul_sub, Finset.mul_sum]
  rw [integral_sub hf (integrable_finsetSum _ fun k _ => hg k),
    integral_finsetSum _ (fun k _ => hg k)]

theorem r2_identity (hn : 2 ≤ n) (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0)
    {F : E n → ℂ} (hF : ContDiff ℝ ∞ F) {q : ℕ} {Uf : Fin q → E n → ℂ}
    {l : ℕ} (hl : l ≤ 1) {Cf : ℝ} (hU : S.C.JetFamily l Cf Uf)
    (hbr : (∀ k, ContDiffOn ℝ ∞ (Uf k) S.C.Ω) ∨ ∃ b0 : E n → ℂ, ∀ f y, S.B f y = b0 y * f y)
    (D : Set (E n)) (hDm : MeasurableSet D) (hDY : D ⊆ S.C.Y₀)
    (g : E n → ℂ) (hg0 : ∀ x ∉ D, g x = 0) (hg : MemLp g 2 volume)
    (c : E n → Fin q → ℂ) (hc : ∀ k, MemLp (fun x => g x * c x k) 2 volume)
    (hv : ∀ x ∈ D, ∑ k, c x k * Uf k x = F x)
    (hd : ∀ x ∈ D, l = 1 → fderiv ℝ (fun z => ∑ k, c x k * Uf k z) x = fderiv ℝ F x)
    (T : (E n → ℂ) → E n → ℂ) (hT : LocOp l T)
    (hm : ∀ k, (fun x => S.mom2 θ₀ m s R₂ (Uf k) x - T (Uf k) x) =ᵐ[volume.restrict S.C.Y₀] 0) :
    (Integrable fun x => g x * T F x) ∧
    (∫ x, g x * (S.mom2 θ₀ m s R₂ F x - T F x)) =
      (∫ p, R₂ p * remTest S.C g F Uf c p) - ∫ p, S.G p * tailTest S θ₀ m s g F Uf c p := by
  let β := fun (u : E n → ℂ) => e3β S θ₀ m s (fun y => (S.C.χ y : ℂ) * u y)
  let a := fun k x => g x * c x k
  obtain ⟨hRF, hGF, hIF, hEF⟩ :=
    integrable_mom2_pair hn S θ₀ m s Cc H R₁ R₂ h hsmall hcut hB F
      hF.continuous.continuousOn (.inl hF.contDiffOn) D hDY g hg.aestronglyMeasurable hg0 hg
  have hUdata (k : Fin q) :=
    integrable_mom2_pair hn S θ₀ m s Cc H R₁ R₂ h hsmall hcut hB (Uf k)
      (hU.1 k).1.continuousOn (hbr.imp (fun H => H k) id) D hDY (a k)
      (hc k).aestronglyMeasurable (fun x hx => by simp [a, hg0 x hx]) (hc k)
  have hloc (x : E n) : g x * T F x = ∑ k, a k x * T (Uf k) x := by
    by_cases hx : x ∈ D
    · have hxΩ := S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int (hDY hx)))
      have hdiff (k : Fin q) : DifferentiableAt ℝ (Uf k) x := by
        refine ((hU.1 k).1.contDiffAt (S.C.Ω.isOpen.mem_nhds hxΩ)).differentiableAt ?_
        norm_cast
      rw [← locop_jet hl hT hdiff (hv x hx) (hd x hx), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp [a, mul_assoc]
    · simp [a, hg0 x hx]
  have hmD : ∀ᵐ x ∂volume, x ∈ D →
      ∀ k, S.mom2 θ₀ m s R₂ (Uf k) x - T (Uf k) x = 0 :=
    (ae_restrict_iff' hDm).1 (ae_all_iff.2 (fun k => ae_restrict_of_ae_restrict_of_subset hDY (hm k)))
  have hIeq : (fun x => g x * T F x) =ᵐ[volume]
      fun x => ∑ k, a k x * S.mom2 θ₀ m s R₂ (Uf k) x := by
    filter_upwards [hmD] with x hh
    rw [hloc]
    by_cases hx : x ∈ D
    · exact Finset.sum_congr rfl fun k _ => by rw [sub_eq_zero.mp (hh hx k)]
    · simp [a, hg0 x hx]
  have hTS : Integrable (fun x => ∑ k, a k x * S.mom2 θ₀ m s R₂ (Uf k) x) :=
    integrable_finsetSum _ fun k _ => (hUdata k).2.2.1
  refine ⟨hTS.congr hIeq.symm, ?_⟩
  simp_rw [mul_sub]
  rw [integral_sub hIF (hTS.congr hIeq.symm), integral_congr_ae hIeq,
    integral_finsetSum _ (fun k _ => (hUdata k).2.2.1)]
  have hR (k : Fin q) : Integrable (fun p : P n => R₂ p *
      (a k p.1 * ((S.C.χ p.2 : ℂ) * Uf k p.2))) := (hUdata k).1
  have hG (k : Fin q) : Integrable (fun p : P n => S.G p * (a k p.1 * β (Uf k) p)) :=
    (hUdata k).2.1
  have hER (k : Fin q) : (∫ x, a k x * S.mom2 θ₀ m s R₂ (Uf k) x) =
      (∫ p, R₂ p * (a k p.1 * ((S.C.χ p.2 : ℂ) * Uf k p.2))) -
      ∫ p, S.G p * (a k p.1 * β (Uf k) p) := (hUdata k).2.2.2
  simp_rw [hER, Finset.sum_sub_distrib]
  rw [hEF]
  simp_rw [remTest_expand, tailTest]
  rw [integral_mul_sub_sum _ _ _ hRF hR, integral_mul_sub_sum _ _ _ hGF hG]
  ring

end LocalCalderon.Thm21.Geom.E5
