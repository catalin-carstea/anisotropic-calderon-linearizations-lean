module

public import Proof.LocalCalderon.ENodeC8Norm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix
open scoped ContDiff
open LocalCalderon.Thm21 MT
variable {n : ℕ}


theorem radialAnnulus_connected (hn : 2 ≤ n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsConnected {x : E n | nrm G x ∈ Ioo a b} := by
  have hn' : 1 < Module.rank ℝ (E n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n by omega)
  let P₀ := (sphere (0 : E n) 1) ×ˢ Ioo a b
  have hP : IsConnected P₀ := (isConnected_sphere hn' 0 (by norm_num)).prod (isConnected_Ioo hab)
  let f : E n × ℝ → E n := fun p => (p.2 / nrm G p.1) • p.1
  have hf : ContinuousOn f P₀ := by
    refine (continuous_snd.continuousOn.div ((continuous_nrm G).comp continuous_fst).continuousOn ?_).smul
      continuous_fst.continuousOn
    intro p hp
    refine (nrm_pos hG ?_).ne'
    intro h
    have hh := hp.1
    simp [h] at hh
  have he : f '' P₀ = {x : E n | nrm G x ∈ Ioo a b} := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      have hpne : p.1 ≠ 0 := by
        intro h
        have hh := hp.1
        simp [h] at hh
      have hp20 : 0 < p.2 := ha.trans_lt hp.2.1
      change nrm G ((p.2 / nrm G p.1) • p.1) ∈ Ioo a b
      rw [nrm_smul, abs_of_pos (div_pos hp20 (nrm_pos hG hpne)),
        div_mul_cancel₀ _ (nrm_pos hG hpne).ne']
      exact hp.2
    · intro hx
      have hx0 : 0 < nrm G x := ha.trans_lt hx.1
      have hne : x ≠ 0 := by
        intro h
        simp [h, nrm, qd, bf] at hx0
      have hxnorm := norm_pos_iff.mpr hne
      let x₀ := ‖x‖⁻¹ • x
      have hxs : x₀ ∈ sphere (0 : E n) 1 := by
        simp [x₀, norm_smul, hxnorm.ne']
      refine ⟨(x₀,nrm G x),⟨hxs,hx⟩,?_⟩
      change (nrm G x / nrm G x₀) • x₀ = x
      rw [show nrm G x₀ = ‖x‖⁻¹ * nrm G x by
        rw [nrm_smul, abs_of_pos (inv_pos.mpr hxnorm)]]
      have hscalar : nrm G x / (‖x‖⁻¹ * nrm G x) = ‖x‖ := by field_simp
      rw [hscalar]
      simp [x₀, smul_smul, hxnorm.ne']
  rw [← he]
  exact hP.image f hf

theorem radialBall_convex {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (a : E n) {r : ℝ} (hr : 0 < r) :
    Convex ℝ (radialBall G a (r ^ 2)) := by
  rw [radialBall_eq_nrm hG a hr]
  have hc : Convex ℝ {x | nrm G (x-a) < r} := by
    intro x hx y hy s t hs ht hst
    change nrm G (s • x + t • y - a) < r
    have he : s • x + t • y - a = s • (x-a) + t • (y-a) := by
      calc
        _ = s • x + t • y - (s+t) • a := by rw [hst, one_smul]
        _ = _ := by module
    rw [he]
    refine (nrm_add_le hG _ _).trans_lt ?_
    rw [nrm_smul, nrm_smul, abs_of_nonneg hs, abs_of_nonneg ht]
    change nrm G (x-a) < r at hx
    change nrm G (y-a) < r at hy
    have h1 := mul_nonneg hs (sub_nonneg.mpr hx.le)
    have h2 := mul_nonneg ht (sub_nonneg.mpr hy.le)
    have heq : (s + t) * r = r := by rw [hst, one_mul]
    by_cases hs' : s = 0
    · have hp := mul_pos (show 0 < t by linarith) (sub_pos.mpr hy)
      nlinarith only [hp,h1,heq]
    · have hp := mul_pos (lt_of_le_of_ne hs (Ne.symm hs')) (sub_pos.mpr hx)
      nlinarith only [hp,h2,heq]
  exact hc

theorem radialBall_connected {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (a : E n) {r : ℝ} (hr : 0 < r) :
    IsConnected (radialBall G a (r ^ 2)) := by
  apply (radialBall_convex hG a hr).isConnected
  refine ⟨a,?_⟩
  rw [radialBall_eq_nrm hG a hr]
  change nrm G (a-a) < r
  simpa [nrm, qd, bf] using hr

/-- A unit vector in the positive gradient direction, and the dual norm bound. -/
theorem normal_dual_direction {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {β : E n →L[ℝ] ℝ} (hβ : β ≠ 0) :
    ∃ v : E n, nrm G v = 1 ∧ 0 < β v ∧ ∀ x : E n, β x ≤ β v * nrm G x := by
  let γ : Fin n → ℝ := G⁻¹ *ᵥ (fun i => β (axis i))
  have hGγ : G *ᵥ γ = fun i => β (axis i) := mulVec_inv_mulVec hG _
  have hγ : γ ≠ 0 := by
    intro h
    apply hβ
    ext x
    have hb (i : Fin n) : β (axis i) = 0 := by
      have := congrFun hGγ i
      simpa [h] using this.symm
    rw [clm_expand]
    simp [hb]
  let g : E n := WithLp.toLp 2 γ
  have hβg (x : E n) : β x = bf G (fun i => x i) γ := by
    rw [clm_expand, bf, hGγ]
    rfl
  have hq : 0 < qd G γ := hG.dotProduct_mulVec_pos hγ
  have hg : 0 < nrm G g := Real.sqrt_pos.mpr hq
  let v := (nrm G g)⁻¹ • g
  have hv : nrm G v = 1 := by
    rw [nrm_smul, abs_of_pos (inv_pos.mpr hg), inv_mul_cancel₀ hg.ne']
  have hβv : β v = nrm G g := by
    rw [show v = (nrm G g)⁻¹ • g from rfl, map_smul, smul_eq_mul, hβg]
    change (nrm G g)⁻¹ * qd G γ = nrm G g
    rw [← show nrm G g ^ 2 = qd G γ from nrm_sq hG g, pow_two, ← mul_assoc, inv_mul_cancel₀ hg.ne', one_mul]
  refine ⟨v,hv,hβv ▸ hg,fun x => ?_⟩
  have hxx := bf_sq_le G (transpose_eq_of_posDef hG) (qd_nonneg_of_posDef hG) (fun i => x i) γ
  rw [← hβg] at hxx
  change β x ^ 2 ≤ radiusSq G x * radiusSq G g at hxx
  rw [hβv]
  rw [← nrm_sq hG x, ← nrm_sq hG g] at hxx
  have hge : 0 ≤ nrm G g * nrm G x := mul_nonneg hg.le (Real.sqrt_nonneg _)
  by_cases hb : 0 ≤ β x
  · apply (pow_le_pow_iff_left₀ hb hge two_ne_zero).mp
    nlinarith only [hxx]
  · exact (lt_of_not_ge hb).le.trans hge

end LocalCalderon.Thm21.Geom.C8
