module

public import Proof.LocalCalderon.CollarD5Velocity
public import Proof.LocalCalderon.ENodeGlueDistance
import Mathlib

/-! Joint smoothness of the physical logarithm on a uniform short collar. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter LocalCalderon.Thm21 D4X D4Local D1 Idx Construct
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- The separated short-pair domain, with the base point in the interior of
the compact collar. -/
def Collar.logDomain (C : Collar n) (a : ℝ) : Set (P n) :=
  {p | p.2 ∈ interior C.Y ∧ p ∈ offDiag ∧ C.ed p.1 p.2 < ENNReal.ofReal a}

theorem Collar.logDomain_open (C : Collar n) (a : ℝ) : IsOpen (C.logDomain a) := by
  change IsOpen (Prod.snd ⁻¹' interior C.Y ∩ ((diagonal (E n))ᶜ ∩ {p | C.ed p.1 p.2 < ENNReal.ofReal a}))
  exact (isOpen_interior.preimage continuous_snd).inter
    (isClosed_diagonal.isOpen_compl.inter (C.enode_ed_isOpen_lt (ENNReal.ofReal a)))

/-- The physical logarithm agrees with the smoothly parameterized shooting
logarithm on a neighborhood of every sufficiently short pair. -/
theorem velocityLog_local_charts (K : ℕ → ℝ) (hK : 0 < K 0) :
    ∃ a > (0 : ℝ), ∀ (C : Collar n), C.Bounded K →
      a < 2 * C.R ∧ ∀ o ∈ interior C.Y, ∃ O : Set (E n), IsOpen O ∧ o ∈ O ∧
        ∃ F : P n → E n, ∃ J : E n × E n → P n,
          ContDiffOn ℝ ∞ F (C.logDomain a ∩ Prod.snd ⁻¹' O) ∧ ContDiff ℝ ∞ J ∧
          ∀ q ∈ C.logDomain a, q.2 ∈ O →
            C.velocityLog q = F q ∧ J (q.2, C.velocityLog q) = q := by
  obtain ⟨l, hl, δ, hδ, r, hr, _, _, hShoot⟩ := uniform_collar_shooting (n := n) K hK
  let b := l⁻¹
  let ε := min (1 / 4) (min (δ / 4) r)
  let A := b * (2 * Real.sqrt (ccΛ K))
  let a := min (K 0)⁻¹ (ε / (|A| + 1))
  have hb : 0 < b := inv_pos.mpr hl
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) hr)
  have ha : 0 < a := lt_min (inv_pos.mpr hK) (by positivity)
  refine ⟨a, ha, fun C hC => ?_⟩
  have haR : a < 2 * C.R := (min_le_left ..).trans_lt
    ((show (K 0)⁻¹ ≤ C.R from hC.2.2.2.2.2.2.2.2.2.2.1).trans_lt (by linarith [C.R_pos]))
  refine ⟨haR, fun o ho' => ?_⟩
  have ho : o ∈ C.Y := interior_subset ho'
  have hoΩ := C.Ωc_sub ((C.Y_def ▸ ho) : _ ∧ _ ∧ _).1
  have hΛ := cc_Λ_pos C hC hoΩ
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨_, γ, hγ, hpd, hks, _, hG⟩ := hShoot C hC o ho
  obtain ⟨W, hWsm, hW⟩ := chart_shooting_log hγ hG
  let z : P n → E n × E n := fun q => (aff o b q.2, aff o b q.1)
  have hz : ContDiff ℝ ∞ z := by
    dsimp [z, aff]
    fun_prop
  let O : Set (E n) := {w | ‖aff o b w‖ < 1 / 4}
  have hao : Continuous (aff o b) := by unfold aff; fun_prop
  have hO : IsOpen O := isOpen_lt hao.norm continuous_const
  have hoO : o ∈ O := by simp [O, aff_self]
  have hlocal :
      ∀ q ∈ C.logDomain a, q.2 ∈ O →
        z q ∈ chartEndpointDomain n r ∧ C.velocityLog q = (l * δ) • W (z q) := by
    intro q hq hqo
    have hy : q.2 ∈ C.Y := interior_subset hq.1
    have hn : q.1 ≠ q.2 := hq.2.1
    have hs : C.ed q.1 q.2 < ENNReal.ofReal (2 * C.R) :=
      hq.2.2.trans_le (ENNReal.ofReal_le_ofReal haR.le)
    obtain ⟨u, hu, hτ, hτR, hx⟩ := exists_unit_ray_of_ed C hy hn hs
    let τ := C.d q.1 q.2
    have he : τ < a := by
      have H := (ENNReal.toReal_lt_toReal (hs.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).2 hq.2.2
      rwa [ENNReal.toReal_ofReal ha.le] at H
    have hAτ : A * τ < ε := by
      calc
        _ ≤ (|A| + 1) * τ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) hτ.le
        _ < (|A| + 1) * a := mul_lt_mul_of_pos_left he (by positivity)
        _ ≤ (|A| + 1) * (ε / (|A| + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)
        _ = _ := by field_simp
    have hbnd : b * (2 * Real.sqrt (ccΛ K) * τ) < ε := by rwa [← mul_assoc]
    have hD : z q ∈ chartEndpointDomain n r := by
      refine ⟨hqo, ?_⟩
      have hh : (z q).2 - (z q).1 = b • (q.1 - q.2) := by
        simp only [z, aff, ← smul_sub]
        congr 1
        abel
      change dist (z q).2 (z q).1 < r
      rw [dist_eq_norm, hh, norm_smul, Real.norm_of_nonneg hb.le, ← hx]
      exact (mul_le_mul_of_nonneg_left (ray_dist_le C hC hy hu hτ hτR) hb.le).trans_lt
        (hbnd.trans_le ((min_le_right ..).trans (min_le_right ..)))
    have hf : δ • W (z q) = (b * τ) • deriv (ray C q.2 u) 0 := by
      have h := short_ray_chart_log hC hl hδ (o := o) hy hu hqo hτ hτR hbnd hG hks hpd
        (fun w hw => (hW w hw).2.2.2.2.2)
      rwa [hx] at h
    have heq : C.velocityLog q = τ • deriv (ray C q.2 u) 0 := by
      have hh := velocityLog_ray C hy hu hτ.le hτR
      rw [hx, Prod.eta] at hh
      exact hh
    refine ⟨hD, ?_⟩
    rw [heq, mul_smul, hf, smul_smul, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
  let F := fun q => (l * δ) • W (z q)
  have hfsm : ContDiffOn ℝ ∞ F (C.logDomain a ∩ Prod.snd ⁻¹' O) :=
    (hWsm.comp (hz.contDiffOn (s := C.logDomain a ∩ Prod.snd ⁻¹' O))
      (fun q hq => (hlocal q hq.1 hq.2).1)).const_smul _
  let J : E n × E n → P n := fun w =>
    (o + l • γ ((aff o b w.1, (l * δ)⁻¹ • w.2), 1), w.1)
  have hJ : ContDiff ℝ ∞ J := by
    dsimp [J, aff]
    fun_prop
  refine ⟨O, hO, hoO, F, J, hfsm, hJ, fun q hq hqo => ?_⟩
  have hf := (hlocal q hq hqo).2
  refine ⟨hf, ?_⟩
  rw [hf]
  change (o + l • γ ((aff o b q.2, (l * δ)⁻¹ • ((l * δ) • W (z q))), 1), q.2) = q
  rw [smul_smul, inv_mul_cancel₀ (mul_pos hl hδ).ne', one_smul]
  have h := (hW (z q) (hlocal q hq hqo).1).2.1
  change γ ((aff o b q.2, W (z q)), 1) = aff o b q.1 at h
  rw [h]
  exact Prod.ext (by simpa [b] using back_aff o hb.ne' q.1) rfl

/-- The physical logarithm is smooth on the uniform short domain. -/
theorem velocityLog_smooth (K : ℕ → ℝ) (hK : 0 < K 0) :
    ∃ a > (0 : ℝ), ∀ (C : Collar n), C.Bounded K →
      a < 2 * C.R ∧ ContDiffOn ℝ ∞ C.velocityLog (C.logDomain a) := by
  obtain ⟨a, ha, hA⟩ := velocityLog_local_charts (n := n) K hK
  refine ⟨a, ha, fun C hC => ⟨(hA C hC).1, ?_⟩⟩
  intro p hp
  obtain ⟨O, hO, hpO, F, _, hF, _, hrep⟩ := (hA C hC).2 p.2 hp.1
  let V := C.logDomain a ∩ Prod.snd ⁻¹' O
  have hV : IsOpen V := (C.logDomain_open a).inter (hO.preimage continuous_snd)
  have hpV : p ∈ V := ⟨hp, hpO⟩
  have he : C.velocityLog =ᶠ[𝓝 p] F :=
    Filter.mem_of_superset (hV.mem_nhds hpV) (fun q hq => (hrep q hq.1 hq.2).1)
  exact ((hF.contDiffAt (hV.mem_nhds hpV)).congr_of_eventuallyEq he).contDiffWithinAt

end LocalCalderon.Thm21.Geom
