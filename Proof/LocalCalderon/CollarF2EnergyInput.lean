module

public import Proof.LocalCalderon.CollarDefs
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.ProductUCPEquiv

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom.Trace

open LocalCalderon.Thm21 LocalCalderon.Thm21.PU
open Set MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff

variable {n : ℕ}

/-- A product coordinate direction in the first factor. -/
def axisLeft (i : Fin n) : P n := (axis i, 0)

/-- A product coordinate direction in the second factor. -/
def axisRight (i : Fin n) : P n := (0, axis i)

/-- A factor operator applied to the value and weak derivatives on the product. -/
def factorJet (L : Op n) (project : P n → E n) (directions : Fin n → P n)
    (V : P n → ℂ) (DV : P n → P n →L[ℝ] ℂ)
    (D2V : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (p : P n) : ℂ :=
  -(∑ i, ∑ k, L.a (project p) i k * D2V p (directions i) (directions k)) +
    ∑ i, L.b (project p) i * DV p (directions i) + L.c (project p) * V p


private theorem pd_pd_eq_jet {V : P n → ℂ} {p : P n} (hV : ContDiffAt ℝ 2 V p)
    (i k : Fin n ⊕ Fin n) :
    pd (pd V k) i p = fderiv ℝ (fderiv ℝ V) p (dirv i) (dirv k) := by
  have hD := (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold pd
  rw [(hD.hasFDerivAt.clm_apply (hasFDerivAt_const (dirv k) p)).fderiv]
  simp

/-- The product jets agree with the first smooth slice operator. -/
theorem factorJet_left_smooth (L : Op n) {V : P n → ℂ} {p : P n}
    (hV : ContDiffAt ℝ 2 V p) :
    factorJet L Prod.fst axisLeft V (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V)) p =
      inX L.app V p := by
  rcases p with ⟨x, y⟩
  have hsl : ContDiffAt ℝ 2 (fun z => V (z, y)) x :=
    hV.comp x (contDiffAt_id.prodMk contDiffAt_const)
  unfold inX
  rw [PU.Op.app_eq_d L hsl]
  simp only [factorJet, PU.d2_slice_fst hV,
    PU.d1_slice_fst (hV.differentiableAt (by norm_num)), pd_pd_eq_jet hV]
  rfl

/-- The product jets agree with the second smooth slice operator. -/
theorem factorJet_right_smooth (L : Op n) {V : P n → ℂ} {p : P n}
    (hV : ContDiffAt ℝ 2 V p) :
    factorJet L Prod.snd axisRight V (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V)) p =
      inY L.app V p := by
  rcases p with ⟨x, y⟩
  have hsl : ContDiffAt ℝ 2 (fun z => V (x, z)) y :=
    hV.comp y (contDiffAt_const.prodMk contDiffAt_id)
  unfold inY
  rw [PU.Op.app_eq_d L hsl]
  simp only [factorJet, PU.d2_slice_snd hV,
    PU.d1_slice_snd (hV.differentiableAt (by norm_num)), pd_pd_eq_jet hV]
  rfl

/-- Weak form of the product energy estimate used by the annulus proof.
The lateral support condition is relative to `Ωs`, allowing a nonzero trace at
`ell = 1`. The value and weak jets are locally square integrable on the ambient open
neighborhood, including across the inner level used in approximation. -/
def WeakProductEnergy (n : ℕ) : Prop :=
  ∀ (_hn : 2 ≤ n) (K : ℕ → ℝ) (Kc C₀mb : ℝ),
    ∃ C₀ : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
    ∀ C : Collar n, C.Bounded K → C.MetricBound C₀mb m s →
    ∀ L₁ L₂ : Op n, C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
    ∀ (V : P n → ℂ) (DV : P n → P n →L[ℝ] ℂ)
      (D2V : P n → P n →L[ℝ] P n →L[ℝ] ℂ),
      (∃ (Q : Set (P n)) (O : Opens (P n)), IsCompact Q ∧
        Q ⊆ {p | p.2 ∈ interior C.Y ∧ C.ed p.1 p.2 < ENNReal.ofReal (4 * C.z m s p.2)} ∧
        Q ⊆ O ∧ C.Ωs m s ⊆ O ∧
        (∀ p ∈ C.Ωs m s, p ∉ Q → V p = 0) ∧
        MemLp V 2 (volume.restrict Q) ∧ MemLp DV 2 (volume.restrict Q) ∧
        MemLp D2V 2 (volume.restrict Q) ∧
        (∀ K ⊆ (O : Set (P n)), IsCompact K →
          MemLp V 2 (volume.restrict K) ∧ MemLp DV 2 (volume.restrict K) ∧
            MemLp D2V 2 (volume.restrict K)) ∧
        TauCeti.HasWeakFDerivOn volume O V DV ∧ TauCeti.HasWeakFDerivOn volume O DV D2V) →
      (∫⁻ p in C.Ωs m s, ENNReal.ofReal (C.W₀ m s p * C.β m s p.2 *
        (‖DV p‖ ^ 2 + (C.d p.1 p.2)⁻¹ ^ 2 * ‖V p‖ ^ 2))) ≤
        ENNReal.ofReal C₀ * ∫⁻ p in C.Ωs m s, ENNReal.ofReal (C.W₀ m s p *
          (‖factorJet L₁ Prod.fst axisLeft V DV D2V p‖ ^ 2 +
            ‖factorJet L₂ Prod.snd axisRight V DV D2V p‖ ^ 2))

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.factorJet_left_smooth
#print axioms LocalCalderon.Thm21.Geom.Trace.factorJet_right_smooth
