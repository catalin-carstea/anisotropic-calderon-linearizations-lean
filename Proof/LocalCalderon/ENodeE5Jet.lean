module
public import Proof.LocalCalderon.ENodeE5Coef
public import Proof.LocalCalderon.ENodeE5R1Pt
import Proof.LocalCalderon.CutRegGeom
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.ENodeGlue
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open LocalCalderon.Thm21.Geom.CutReg
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem remainder_near {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K)
    {m : ℕ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K) {x y : E n} (hy : y ∈ C.Y)
    (hxy : C.ed x y < ENNReal.ofReal (4 * C.r m s y))
    {l : ℕ} (hl : l ≤ 1) {q : ℕ} {Uf : Fin q → E n → ℂ} {Cf : ℝ} (hU : C.JetFamily l Cf Uf)
    {F : E n → ℂ} (hF : ContDiff ℝ ∞ F) {c : Fin q → ℂ}
    (hv : ∑ k, c k * Uf k x = F x)
    (hd : l = 1 → fderiv ℝ (fun z => ∑ k, c k * Uf k z) x = fderiv ℝ F x)
    {BF : ℝ} (hBF : 0 ≤ BF)
    (hF1 : ∀ z ∈ C.Ω, ‖fderiv ℝ F z‖ ≤ BF)
    (hF2 : ∀ z ∈ C.Ω, ‖iteratedFDeriv ℝ 2 F z‖ ≤ BF) :
    let B := BF + (∑ k, ‖c k‖) * Cf
    let A := B * (EC n K ^ 2 + EC n K + 1)
    ‖jetErr Uf c F y‖ ≤ A * C.r m s y ^ (1 + l) ∧
      ‖fderiv ℝ (jetErr Uf c F) y‖ ≤ A * C.r m s y ^ l ∧
      (l = 1 → ‖iteratedFDeriv ℝ 2 (jetErr Uf c F) y‖ ≤ A) := by
  obtain ⟨hn, hlt, hx, _⟩ := near_facts C hC hs hy h1 h2 hxy
  have hyΩ := C.Y_sub_Ω hy
  have hseg : segment ℝ x y ⊆ (C.Ω : Set (E n)) := by
    rw [segment_symm]
    exact segment_sub_of fun t ht =>
      ball_in_Omega C hC hy (RhoE_pos K) le_rfl x (by simpa [dist_eq_norm] using hlt) t ht
  let B := BF + (∑ k, ‖c k‖) * Cf
  let r := C.r m s y
  let E := EC n K
  let M := E ^ 2 + E + 1
  have hB : 0 ≤ B := by
    have := e5_Cf_nonneg C hU
    unfold B
    positivity
  have hr : 0 < r := BG.Collar_r_pos C (m := m) hs.1 y
  have hE : 0 < E := EC_pos (n := n) K
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith
  have hM2 : E ≤ M := by dsimp [M]; nlinarith
  have hM3 : E ^ 2 ≤ M := by dsimp [M]; nlinarith
  have hn' : ‖y - x‖ ≤ E * r := by rwa [norm_sub_rev]
  change _ ≤ B * M * r ^ (1 + l) ∧ _ ≤ B * M * r ^ l ∧ _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with h | h
  · subst l
    obtain ⟨hder, hval⟩ := jetErr_zero C hU hF hseg hv fun z hz => hF1 z (hseg hz)
    simp only [add_zero, pow_one, pow_zero, mul_one, zero_ne_one, IsEmpty.forall_iff, and_true]
    refine ⟨hval.trans ?_, hder.trans ?_⟩
    · calc
        B * ‖y - x‖ ≤ B * (E * r) := by gcongr
        _ = B * E * r := by ring
        _ ≤ B * M * r := by gcongr
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hM1 hB
  · subst l
    obtain ⟨hder, hval⟩ := jetErr_one C hU hF hseg hx hv (hd rfl) fun z hz => hF2 z (hseg hz)
    refine ⟨hval.trans ?_, hder.trans ?_, fun _ => ?_⟩
    · calc
        B * ‖y - x‖ ^ 2 ≤ B * (E * r) ^ 2 := by gcongr
        _ = B * E ^ 2 * r ^ (1 + 1) := by ring
        _ ≤ B * M * r ^ (1 + 1) := by gcongr
    · calc
        B * ‖y - x‖ ≤ B * (E * r) := by gcongr
        _ = B * E * r ^ 1 := by ring
        _ ≤ B * M * r ^ 1 := by gcongr
    · have hFa : ContDiffAt ℝ 2 F y := (hF.of_le (by simp)).contDiffAt
      have hSa : ContDiffAt ℝ 2 (fun z => ∑ k, c k * Uf k z) y := by
        refine ContDiffAt.sum fun k _ => contDiffAt_const.mul ?_
        exact (hU.1 k).1.contDiffAt (C.Ω.isOpen.mem_nhds hyΩ)
      change ‖iteratedFDeriv ℝ 2 (F - (fun z => ∑ k, c k * Uf k z)) y‖ ≤ _
      rw [iteratedFDeriv_sub_apply hFa hSa]
      have hsum := (iter_sum_bound C.Ω.isOpen (fun k => (hU.1 k).1)
        (fun k => (hU.1 k).2) c hyΩ (j := 2) (by norm_num)).2
      exact (norm_sub_le _ _).trans ((add_le_add (hF2 y hyΩ) hsum).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM1 hB))

end LocalCalderon.Thm21.Geom.E5
