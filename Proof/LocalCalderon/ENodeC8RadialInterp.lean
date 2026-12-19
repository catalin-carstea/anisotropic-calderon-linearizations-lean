module

public import Proof.LocalCalderon.ENodeC8RadialCut
public import Proof.LocalCalderon.ENodeC8InterpChain
public import Proof.LocalCalderon.ENodeC8StrictParam
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology Matrix
open scoped ContDiff
open LocalCalderon.Thm21
variable {n : ℕ}

def radialBall (G : Matrix (Fin n) (Fin n) ℝ) (a : E n) (r : ℝ) : Set (E n) :=
  {z | radiusSq G (z - a) < r}

theorem radialBall_isOpen (G : Matrix (Fin n) (Fin n) ℝ) (a : E n) (r : ℝ) :
    IsOpen (radialBall G a r) :=
  isOpen_lt ((radiusSq_smooth G).continuous.comp (continuous_id.sub continuous_const)) continuous_const

theorem radialBall_mono (G : Matrix (Fin n) (Fin n) ℝ) (a : E n) {r s : ℝ} (h : r ≤ s) :
    radialBall G a r ⊆ radialBall G a s := fun _ hx => lt_of_lt_of_le hx h

/-- Uniform observation exponent for concentric balls. The input and output
balls are fixed while the metric and equation vary. -/
theorem radial_interp_eventually {X : Type*} [TopologicalSpace X] {p₀ : X} {l : Filter X} (hl : l ≤ 𝓝 p₀)
    {g : X → E n → Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hG₀ : g p₀ = fun _ => G)
    (a : E n) {a₀ a₁ a₂ b c₁ c₂ c : ℝ}
    (h0 : 0 < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h2b : a₂ < b)
    (hb1 : b < c₁) (h12c : c₁ < c₂) (h2c : c₂ < c)
    (hm : ∀ x, g p₀ x = G → ∀ i j,
      ContinuousAt (fun q : X × E n => g q.1 q.2 i j) (p₀,x))
    (hΓ : ∀ x, g p₀ x = G → ∀ k i j,
      ContinuousAt (fun q : X × E n => christoffel (g q.1) q.2 k i j) (p₀,x))
    (T : X → (E n → ℂ) → E n → ℂ)
    (hinterp : ∀ᶠ p in l, ∀ {ψ χ : E n → ℝ} {K Sc O S : Set (E n)}
      {l m u : ℝ}, PG.CutData (g p) ψ χ (radialBall G a c) K Sc O S l m u →
      Interp (T p) (radialBall G a c) S O ((m - l) / (u - l))) :
    ∀ᶠ p in l, Interp (T p) (radialBall G a c) (radialBall G a a₂)
      (radialBall G a b) ((b⁻¹ - c₁⁻¹) / (a₀⁻¹ - c₁⁻¹)) := by
  obtain ⟨ψ,χ,K,Sc,W⟩ := radial_cut_data hG a h0 h01 h12 h2b hb1 h12c h2c
  have hst : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, StrictAt (g p) ψ x := by
    refine strict_parameter_compact W.hK W.hψ (fun x _ => ?_)
      (fun x _ => hm x (congrFun hG₀ x)) (fun x _ => hΓ x (congrFun hG₀ x)) ?_
    · rw [hG₀]
      exact hG
    · rw [hG₀]
      exact W.hstrict
  let O := {x | radiusSq G (x - a) ∈ Ioo a₁ b}
  let S := radialBall G a a₂
  have hsO : S ∪ O = radialBall G a b := by
    ext x
    change radiusSq G (x-a) < a₂ ∨ (a₁ < radiusSq G (x-a) ∧ radiusSq G (x-a) < b) ↔ _
    change _ ↔ radiusSq G (x-a) < b
    constructor
    · exact fun h => h.elim (fun hx => hx.trans h2b) And.right
    · intro hx
      by_cases hr : radiusSq G (x-a) < a₂
      · exact Or.inl hr
      · exact Or.inr ⟨h12.trans_le (le_of_not_gt hr), hx⟩
  let σ := (b⁻¹ - c₁⁻¹) / (a₀⁻¹ - c₁⁻¹)
  have hb : 0 < b := ((h0.trans h01).trans h12).trans h2b
  have hci : c₁⁻¹ < b⁻¹ := (inv_lt_inv₀ (hb.trans hb1) hb).2 hb1
  have hbi : b⁻¹ < a₀⁻¹ := (inv_lt_inv₀ hb h0).2 ((h01.trans h12).trans h2b)
  have hden : 0 < a₀⁻¹ - c₁⁻¹ := sub_pos.mpr (hci.trans hbi)
  have hσ0 : 0 ≤ σ := div_nonneg (sub_nonneg.mpr hci.le) hden.le
  have hσ1 : σ ≤ 1 := (div_le_one hden).mpr (by linarith)
  filter_upwards [hl hst, hinterp] with p hp hIp
  have W' : PG.CutData (g p) ψ χ (radialBall G a c) K Sc O S c₁⁻¹ b⁻¹ a₀⁻¹ :=
    { W with hstrict := hp }
  rw [← hsO]
  exact interp_output_union W.hSΩ W.hOΩ W.hS.measurableSet W.hO.measurableSet
    (interp_lower_exponent W.hSΩ hσ0 hσ1 le_rfl (interp_identity _ _ _)) (hIp W')

end LocalCalderon.Thm21.Geom.C8
