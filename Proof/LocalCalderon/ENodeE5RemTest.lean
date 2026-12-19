module
public import Proof.LocalCalderon.ENodeE5Jet
public import Proof.LocalCalderon.ENodeE5Meas
import Proof.LocalCalderon.ENodeE3MassD
import Proof.LocalCalderon.ENodeGlue
import Proof.LocalCalderon.ENodeGlueMetric
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open LocalCalderon.Thm21.Geom.CutReg
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

def remTest (C : Collar n) {q : ℕ} (g F : E n → ℂ) (Uf : Fin q → E n → ℂ)
    (c : E n → Fin q → ℂ) (p : P n) : ℂ :=
  g p.1 * ((C.χ p.2 : ℂ) * jetErr Uf (c p.1) F p.2)

theorem remTest_expand (C : Collar n) {q : ℕ} (g F : E n → ℂ) (Uf : Fin q → E n → ℂ)
    (c : E n → Fin q → ℂ) (p : P n) :
    remTest C g F Uf c p = g p.1 * ((C.χ p.2 : ℂ) * F p.2) -
      ∑ k, (g p.1 * c p.1 k) * ((C.χ p.2 : ℂ) * Uf k p.2) := by
  simp only [remTest, jetErr, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem χ_eventually_one (C : Collar n) {x y : E n} (hx : x ∈ C.Y₀)
    (hxy : C.ed x y < ENNReal.ofReal (2 * C.R)) :
    C.χ =ᶠ[𝓝 y] fun _ => 1 := by
  have ho := (C.enode_ed_isOpen_lt (ENNReal.ofReal (2 * C.R))).preimage
    (continuous_const.prodMk continuous_id : Continuous fun z : E n => (x,z))
  filter_upwards [ho.mem_nhds hxy] with z hz
  exact C.near_one x hx z hz

theorem remTest_data {K : ℕ → ℝ} (S : Setting n) (hC : S.C.Bounded K)
    {m : ℕ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    {φ : E n → ℂ} (hφY : tsupport φ ⊆ S.C.Y₀)
    {l : ℕ} (hl : l ≤ 1) {q : ℕ} {Uf : Fin q → E n → ℂ} {Cf : ℝ} (hU : S.C.JetFamily l Cf Uf)
    {F : E n → ℂ} (hF : ContDiff ℝ ∞ F) {c : E n → Fin q → ℂ}
    (hcm : ∀ k, Measurable (fun x => c x k))
    (hv : ∀ x ∈ S.C.Ω, ∑ k, c x k * Uf k x = F x)
    (hd : ∀ x ∈ S.C.Ω, l = 1 → fderiv ℝ (fun z => ∑ k, c x k * Uf k z) x = fderiv ℝ F x)
    {BC BF : ℝ} (hBC : 0 ≤ BC) (hBF : 0 ≤ BF)
    (hc : ∀ x ∈ S.C.Ω, ∑ k, ‖c x k‖ ≤ BC)
    (hF1 : ∀ z ∈ S.C.Ω, ‖fderiv ℝ F z‖ ≤ BF)
    (hF2 : ∀ z ∈ S.C.Ω, ‖iteratedFDeriv ℝ 2 F z‖ ≤ BF)
    {g : E n → ℂ} (hgm : Measurable g) (hg0 : ∀ x ∉ tsupport φ, g x = 0)
    {Bg : ℝ} (hBg : 0 ≤ Bg) (hg : ∀ x, ‖g x‖ ≤ Bg) :
    let ρ := (S.C.rsup m s φ).toReal
    let Φ := remTest S.C g F Uf c
    let A := Bg * ((BF + BC * Cf) * (EC n K ^ 2 + EC n K + 1))
    Measurable Φ ∧
    (∃ Q : Set (E n), IsCompact Q ∧ Q ⊆ interior S.C.Y ∧ ∀ p : P n, Φ p ≠ 0 → p.2 ∈ Q) ∧
    (∀ x, ContDiffOn ℝ 1 (fun y => Φ (x, y)) {y | (x, y) ∈ S.C.annWideP m s}) ∧
    (∀ p ∈ S.C.annP m s,
      ‖Φ p‖ ≤ A * S.C.r m s p.2 ^ (1+l) ∧
      ‖fderiv ℝ (fun y => Φ (p.1,y)) p.2‖ ≤ A * S.C.r m s p.2 ^ l) ∧
    (∀ p ∈ S.C.annP m s, p.2 ∉ D2 S.C m s ρ →
      Φ p = 0 ∧ fderiv ℝ (fun y => Φ (p.1,y)) p.2 = 0) := by
  let Φ := remTest S.C g F Uf c
  have hχU (k : Fin q) : Continuous (fun y => (S.C.χ y : ℂ) * Uf k y) :=
    (e3_chiu S (hU.1 k).1.continuousOn).1
  have hχF : Continuous (fun y => (S.C.χ y : ℂ) * F y) :=
    (e3_chiu S hF.continuous.continuousOn).1
  have hχc : IsCompact (tsupport S.C.χ) := IsCompact.of_isClosed_subset S.C.Y_compact
    (isClosed_tsupport _) (S.C.χ_supp.trans interior_subset)
  have hm : Measurable Φ := by
    change Measurable (fun p => remTest S.C g F Uf c p)
    simp_rw [remTest_expand]
    refine ((hgm.comp measurable_fst).mul (hχF.measurable.comp measurable_snd)).sub ?_
    exact Finset.measurable_fun_sum _ fun k _ =>
      ((hgm.mul (hcm k)).comp measurable_fst).mul ((hχU k).measurable.comp measurable_snd)
  have hQ : ∃ Q : Set (E n), IsCompact Q ∧ Q ⊆ interior S.C.Y ∧ ∀ p : P n, Φ p ≠ 0 → p.2 ∈ Q :=
    ⟨_, hχc, S.C.χ_supp, fun p hp => subset_tsupport _ (fun hz => hp (by simp [Φ, remTest, hz]))⟩
  have hχcd : ContDiff ℝ 1 (fun y => (S.C.χ y : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp S.C.χ_smooth).of_le (by simp)
  have hUcd (k : Fin q) : ContDiffOn ℝ 1 (Uf k) S.C.Ω :=
    (hU.1 k).1.of_le (by exact_mod_cast Nat.le_add_left 1 l)
  have hEcd (x : E n) : ContDiffOn ℝ 1 (jetErr Uf (c x) F) S.C.Ω :=
    (hF.of_le (by simp) : ContDiff ℝ 1 F).contDiffOn.sub
      (ContDiffOn.sum fun k _ => contDiffOn_const.mul (hUcd k))
  have hcd (x : E n) : ContDiffOn ℝ 1 (fun y => Φ (x,y)) (S.C.Ω : Set (E n)) :=
    (contDiffOn_const (c := g x)).mul (hχcd.contDiffOn.mul (hEcd x))
  have hnear (p : P n) (hp : p ∈ S.C.annP m s) (hx : p.1 ∈ tsupport φ) :
      p.2 ∈ D2 S.C m s (S.C.rsup m s φ).toReal ∧
      S.C.ed p.1 p.2 < ENNReal.ofReal (4 * S.C.r m s p.2) ∧
      (fun y => Φ (p.1,y)) =ᶠ[𝓝 p.2] fun y => g p.1 * jetErr Uf (c p.1) F y := by
    have hr := BG.Collar_r_pos S.C (m := m) hs.1 p.2
    have hed := hp.2.2.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 4 * S.C.r m s p.2)).2 (by linarith))
    obtain ⟨hD, he⟩ := mem_D2 S.C hC hs h1 h2 hsmall hφY hx hp.1 hed
    refine ⟨hD, hed, ?_⟩
    filter_upwards [χ_eventually_one S.C (hφY hx) he] with y hy
    simp [Φ, remTest, hy]
  refine ⟨hm, hQ, fun x => (hcd x).mono (fun y hy => S.C.Y_sub_Ω (interior_subset hy.1)), ?_, ?_⟩
  · intro p hp
    change ‖Φ p‖ ≤ _ ∧ ‖fderiv ℝ (fun y => Φ (p.1,y)) p.2‖ ≤ _
    by_cases hx : p.1 ∈ tsupport φ
    · obtain ⟨_, hed, heq⟩ := hnear p hp hx
      have hxΩ := S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int (hφY hx)))
      have hyΩ := S.C.Y_sub_Ω hp.1
      obtain ⟨hval, hder, _⟩ :=
        remainder_near S.C hC hs h1 h2 hp.1 hed hl hU hF (hv _ hxΩ) (hd _ hxΩ) hBF hF1 hF2
      have hn : BF + (∑ k, ‖c p.1 k‖) * Cf ≤ BF + BC * Cf :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (hc _ hxΩ) (e5_Cf_nonneg _ hU))
      have hE0 := EC_pos (n := n) K
      have hr := BG.Collar_r_pos S.C (m := m) hs.1 p.2
      have hdiff := ((hEcd p.1).contDiffAt (S.C.Ω.isOpen.mem_nhds hyΩ)).differentiableAt one_ne_zero
      have hv' : Φ p = g p.1 * jetErr Uf (c p.1) F p.2 := heq.eq_of_nhds
      rw [hv', norm_mul, heq.fderiv_eq]
      have hsm := fderiv_fun_const_smul hdiff (g p.1)
      change fderiv ℝ (fun y => g p.1 * jetErr Uf (c p.1) F y) p.2 = _ at hsm
      rw [hsm, norm_smul]
      have hcf := e5_Cf_nonneg S.C hU
      constructor
      · calc
          _ ≤ Bg * (((BF + (∑ k, ‖c p.1 k‖) * Cf) * (EC n K ^ 2 + EC n K + 1)) *
              S.C.r m s p.2 ^ (1 + l)) := mul_le_mul (hg _) hval (norm_nonneg _) hBg
          _ ≤ _ := by
            rw [mul_assoc Bg ((BF + BC * Cf) * (EC n K ^ 2 + EC n K + 1))]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity))
                (by positivity)) hBg
      · calc
          _ ≤ Bg * (((BF + (∑ k, ‖c p.1 k‖) * Cf) * (EC n K ^ 2 + EC n K + 1)) *
              S.C.r m s p.2 ^ l) := mul_le_mul (hg _) hder (norm_nonneg _) hBg
          _ ≤ _ := by
            rw [mul_assoc Bg ((BF + BC * Cf) * (EC n K ^ 2 + EC n K + 1))]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity))
                (by positivity)) hBg
    · have hz : (fun y => Φ (p.1,y)) = 0 := by ext y; simp [Φ, remTest, hg0 _ hx]
      have hv' : Φ p = 0 := congr_fun hz p.2
      have hcf := e5_Cf_nonneg S.C hU
      have he := EC_pos (n := n) K
      have hr := BG.Collar_r_pos S.C (m := m) hs.1 p.2
      change ‖Φ p‖ ≤ _ ∧ ‖fderiv ℝ (fun y => Φ (p.1,y)) p.2‖ ≤ _
      rw [hv', hz]
      simp only [Pi.zero_apply, fderiv_zero, norm_zero]
      constructor <;> positivity
  · intro p hp hy
    have hx : p.1 ∉ tsupport φ := fun hx => hy (hnear p hp hx).1
    have hz : (fun y => Φ (p.1,y)) = 0 := by ext y; simp [Φ, remTest, hg0 _ hx]
    exact ⟨congr_fun hz p.2, by rw [hz, fderiv_zero]; rfl⟩

end LocalCalderon.Thm21.Geom.E5
