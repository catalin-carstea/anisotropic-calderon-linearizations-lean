module

public import Proof.LocalCalderon.ENodeC8MTCalc
import Mathlib

/-! # C8 levels `c > 0`: swapping the factors

`mixedTest_swap`: `MixedTest g₁ g₂ ρ p → MixedTest g₂ g₁ (ρ ∘ Prod.swap) p.swap` for smooth `ρ`,
and `mixedTest_level_x`, the version of `mixedTest_level` with the lower point `x` and level
function `c ‖x - y‖_{g₁(0)} - ρ_I(x)`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8.MT
open Matrix Filter Topology
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21

variable {n : ℕ}

/-- The coordinate swap as a continuous linear equivalence. -/
def swapL (n : ℕ) : P n ≃L[ℝ] P n := ContinuousLinearEquiv.prodComm ℝ (E n) (E n)

theorem swapL_apply (q : P n) : swapL n q = q.swap := rfl

theorem fderiv_swap (ρ : P n → ℝ) (q w : P n) :
    fderiv ℝ (ρ ∘ Prod.swap) q w = fderiv ℝ ρ q.swap w.swap := by
  have h := (swapL n).comp_right_fderiv (f := ρ) (x := q)
  have e : (ρ ∘ (swapL n : P n → P n)) = ρ ∘ Prod.swap := rfl
  rw [e] at h
  rw [h]; rfl

theorem fderiv_slot_swap (ρ : P n → ℝ) (q v w : P n) :
    fderiv ℝ (fun q => fderiv ℝ (ρ ∘ Prod.swap) q w) q v =
      fderiv ℝ (fun q => fderiv ℝ ρ q w.swap) q.swap v.swap := by
  have e : (fun q => fderiv ℝ (ρ ∘ Prod.swap) q w) =
      (fun q => fderiv ℝ ρ q w.swap) ∘ (swapL n : P n → P n) := by
    funext q; simp only [Function.comp, fderiv_swap, swapL_apply]
  rw [e, (swapL n).comp_right_fderiv]; rfl

theorem rx_swap (ρ : P n → ℝ) (p : P n) : PG.rx (ρ ∘ Prod.swap) p.swap = PG.ry ρ p := by
  funext k; unfold PG.rx PG.ry; rw [fderiv_swap]; rfl

theorem ry_swap (ρ : P n → ℝ) (p : P n) : PG.ry (ρ ∘ Prod.swap) p.swap = PG.rx ρ p := by
  funext k; unfold PG.rx PG.ry; rw [fderiv_swap]; rfl

theorem QF_swap {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ)
    (p : P n) (u v : Fin n → ℝ) :
    PG.QF g₂ g₁ (ρ ∘ Prod.swap) p.swap u v = PG.QF g₁ g₂ ρ p v u := by
  unfold PG.QF PG.hxx PG.hyy PG.hxy
  simp only [fderiv_slot_swap, rx_swap, ry_swap, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap]
  have ex_s : ∀ i, (ex i : P n).swap = ey i := fun i => rfl
  have ey_s : ∀ i, (ey i : P n).swap = ex i := fun i => rfl
  simp only [ex_s, ey_s]
  have hm : ∀ i j, fderiv ℝ (fun q => fderiv ℝ ρ q (ex j)) p (ey i) =
      fderiv ℝ (fun q => fderiv ℝ ρ q (ey i)) p (ex j) := by
    intro i j
    rw [PG.fderiv_slot_eq hρ, PG.fderiv_slot_eq hρ, PG.fderiv_symm hρ]
  simp only [hm]
  have hs : ∑ i, ∑ j, fderiv ℝ (fun q => fderiv ℝ ρ q (ey i)) p (ex j) * u i * v j =
      ∑ i, ∑ j, fderiv ℝ (fun q => fderiv ℝ ρ q (ey j)) p (ex i) * v i * u j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hs]; ring

theorem QF_neg (g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ) (ρ : P n → ℝ) (p : P n)
    (u v : Fin n → ℝ) : PG.QF g₁ g₂ ρ p (-u) (-v) = PG.QF g₁ g₂ ρ p u v := by
  unfold PG.QF; simp only [Pi.neg_apply]; ring_nf

/-- **Swap of the mixed test.**  Exchanging the factors exchanges the metrics. -/
theorem mixedTest_swap {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ} {ρ : P n → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) {p : P n} (h : MixedTest g₁ g₂ ρ p) :
    MixedTest g₂ g₁ (ρ ∘ Prod.swap) p.swap := by
  rw [PG.mixedTest_iff] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  simp only [rx_swap, ry_swap, Prod.fst_swap, Prod.snd_swap, QF_swap hρ]
  refine ⟨h2, h1, fun v₁ v₂ a b c d => ?_⟩
  have := h3 v₂ v₁ b a d c
  rw [← QF_neg g₁ g₂ ρ p, neg_neg] at this
  exact this

theorem mixedTest_of_swap {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ} {ρ : P n → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) {p : P n} (h : MixedTest g₂ g₁ (ρ ∘ Prod.swap) p.swap) :
    MixedTest g₁ g₂ ρ p := by
  have hc : ContDiff ℝ ∞ (ρ ∘ Prod.swap) := hρ.comp (swapL n).contDiff
  have := mixedTest_swap hc h
  have e : (ρ ∘ Prod.swap) ∘ Prod.swap = ρ := by funext q; simp
  rwa [e, Prod.swap_swap] at this

/-- **MixedTest at positive levels, `x` lower.** -/
theorem mixedTest_level_x (I : Interface n) {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg₁ : SmoothElliptic (I.U : Set (E n)) g₁) (hg₂ : SmoothElliptic (I.U : Set (E n)) g₂)
    (h0 : g₁ 0 = g₂ 0) {δ A : ℝ} (hδ : 0 < δ) (hδA : δ ≤ A) :
    ∃ r > 0, ∀ (c : ℝ) (ρ : P n → ℝ) (p : P n), δ ≤ c → c ≤ A → ContDiff ℝ ∞ ρ →
      ‖p.1‖ < r → ‖p.2‖ < r → p.1 ≠ p.2 → I.ρ p.1 ≤ I.ρ p.2 →
      ρ =ᶠ[𝓝 p] (fun q => c * nrm (g₁ 0) (q.1 - q.2) - I.ρ q.1) → MixedTest g₁ g₂ ρ p := by
  obtain ⟨r, hr, H⟩ := mixedTest_level I hg₂ hg₁ h0.symm hδ hδA
  refine ⟨r, hr, fun c ρ p hc hcA hρ hx hy hxy hlow hloc => ?_⟩
  apply mixedTest_of_swap hρ
  have hc' : ContDiff ℝ ∞ (ρ ∘ Prod.swap) := hρ.comp (swapL n).contDiff
  refine H c (ρ ∘ Prod.swap) p.swap hc hcA hc' hy hx
    (fun h => hxy h.symm) hlow ?_
  have hc' : Continuous (Prod.swap : P n → P n) := continuous_swap
  have ht : Tendsto Prod.swap (𝓝 p.swap) (𝓝 p) := by
    simpa using hc'.tendsto p.swap
  have := ht.eventually hloc
  filter_upwards [this] with q hq
  simp only [Function.comp, hq, Prod.fst_swap, Prod.snd_swap, ← h0]
  congr 2
  unfold nrm
  have : (fun i => (q.2 - q.1) i) = -(fun i => (q.1 - q.2) i) := by
    funext i; simp
  rw [this, qd_neg]

end LocalCalderon.Thm21.Geom.C8.MT
