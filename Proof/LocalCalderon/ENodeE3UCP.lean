module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ProductUCP
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21.PU
open scoped ContDiff Topology
variable {n : ℕ}

private theorem e3_ucp_op (O : Opens (E n)) (hc : IsConnected (O : Set (E n)))
    (L : Op n) (hL : L.Admissible O) (w : E n → ℂ) (hw : L2Loc (O : Set (E n)) w)
    (he : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, w x * L.appT φ x = 0)
    (V : Set (E n)) (hV : IsOpen V) (hne : V.Nonempty) (hVO : V ⊆ O)
    (hzero : w =ᵐ[volume.restrict V] 0) : w =ᵐ[volume.restrict (O : Set (E n))] 0 := by
  have hv : VeryWeakSol L O w (fun _ => 0) := by
    refine ⟨hw, ?_⟩
    intro φ hφ hφc hφs
    simpa using he φ hφ hφc hφs
  obtain ⟨Dw, D2w, hH2, hjet⟩ := interiorH2 n L O hL w (fun _ => 0)
    (fun K _ _ => MemLp.zero) hv
  obtain ⟨κ, hκ, hκ0, ha, hb, hcc, m, hm, ham⟩ := Nrm_data hL
  have heq : ∀ᵐ x ∂volume.restrict (O : Set (E n)),
      ndOp m (Nrm κ L).b (Nrm κ L).c w Dw D2w x = 0 := by
    filter_upwards [hjet, ae_restrict_mem O.isOpen.measurableSet] with x hx hxO
    have ha' : ∀ i k, (κ x)⁻¹ * L.a x i k = ((m x i k : ℝ) : ℂ) := by
      intro i k
      have h := congrFun (congrFun (ham x hxO) i) k
      simpa [Nrm, cplx, Matrix.smul_apply] using h
    simp only [Op.jet] at hx
    simp only [ndOp, Nrm]
    simp only [← ha']
    simp_rw [mul_assoc, ← Finset.mul_sum]
    linear_combination (κ x)⁻¹ * hx
  exact weakUCP n O hc m (Nrm κ L).b (Nrm κ L).c hm hb hcc w Dw D2w hH2 heq V hV hne hVO hzero

theorem very_weak_ucp : VeryWeakUCPStmt n := by
  intro hn O hc L hL tr w hw he V hV hne hVO hz
  cases tr with
  | true =>
      exact e3_ucp_op O hc L hL w hw (by simpa using he) V hV hne hVO hz
  | false =>
      apply e3_ucp_op O hc (Lt L) (Lt_admissible O.isOpen hL) w hw _ V hV hne hVO hz
      intro φ hφ hφc hφs
      have ht : (Lt L).appT φ = L.app φ := by
        funext x
        exact Op.appT_Lt L O.isOpen hL.1 hL.2.1 hφ hφs x
      simpa [ht] using he φ hφ hφc hφs
end LocalCalderon.Thm21.Geom
