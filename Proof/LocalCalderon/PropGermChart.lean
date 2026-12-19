module

public import Proof.LocalCalderon.Thm21Defs
import Mathlib

/-! The straightening chart of a weight near a non-critical point (TeX 2580–2600): in the chart
`x ↦ zt x + ψ x • ν` the weight is a linear coordinate, and the cylinders
`{a < ψ < b, ‖zt‖ < R}` are images of convex sets, hence connected. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PG
open Set Metric Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- The transversal coordinate. -/
def zt (lam : E n →L[ℝ] ℝ) (ν x₀ x : E n) : E n := (x - x₀) - lam (x - x₀) • ν

theorem continuous_zt (lam : E n →L[ℝ] ℝ) (ν x₀ : E n) : Continuous (zt lam ν x₀) := by
  unfold zt; fun_prop

theorem norm_zt_le (lam : E n →L[ℝ] ℝ) (ν x₀ x : E n) :
    ‖zt lam ν x₀ x‖ ≤ (1 + ‖lam‖ * ‖ν‖) * ‖x - x₀‖ := by
  unfold zt
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have := lam.le_opNorm (x - x₀)
  rw [← Real.norm_eq_abs]
  nlinarith [norm_nonneg ν, norm_nonneg (x - x₀), norm_nonneg lam]

theorem zt_add_smul (lam : E n →L[ℝ] ℝ) {ν : E n} (hν : lam ν = 1) (x₀ x : E n) (t : ℝ) :
    zt lam ν x₀ (x + t • ν) = zt lam ν x₀ x := by
  unfold zt
  have : x + t • ν - x₀ = (x - x₀) + t • ν := by abel
  rw [this, map_add, map_smul, hν, smul_eq_mul, mul_one, add_smul]
  abel

/-- A direction on which a nonzero functional takes the value one. -/
theorem exists_dir {lam : E n →L[ℝ] ℝ} (hd : lam ≠ 0) : ∃ ν : E n, lam ν = 1 := by
  obtain ⟨v, hv⟩ : ∃ v, lam v ≠ 0 := by
    by_contra h; push Not at h; exact hd (ContinuousLinearMap.ext h)
  exact ⟨(lam v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩

/-- The straightening chart. -/
theorem chart {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) {x₀ : E n} (hψ0 : ψ x₀ = 0)
    (ν : E n) (hν : fderiv ℝ ψ x₀ ν = 1) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ rs ε Lψ : ℝ, 0 < rs ∧ rs ≤ r₀ ∧ 0 < ε ∧ 0 < Lψ ∧
      (∀ x ∈ ball x₀ rs, ‖x - x₀‖ ≤ 2 * (‖zt (fderiv ℝ ψ x₀) ν x₀ x‖ + |ψ x| * ‖ν‖)) ∧
      (∀ x ∈ ball x₀ rs, |ψ x| ≤ Lψ * ‖x - x₀‖) ∧
      (∀ x ∈ ball x₀ rs, 1 / 2 ≤ fderiv ℝ ψ x ν) ∧
      (∀ a b R : ℝ, a < 0 → 0 < b → 0 < R → ‖ν‖ * max (-a) b + R < ε →
        IsConnected (ball x₀ rs ∩
          {x | a < ψ x ∧ ψ x < b ∧ ‖zt (fderiv ℝ ψ x₀) ν x₀ x‖ < R})) := by
  set lam := fderiv ℝ ψ x₀ with hlam
  have hψd : ∀ x, HasStrictFDerivAt ψ (fderiv ℝ ψ x) x := fun x =>
    (hψ.contDiffAt).hasStrictFDerivAt ((hψ.differentiable (by simp)) x).hasFDerivAt (by simp)
  set f : E n → E n := fun x => (x - x₀) + (ψ x - lam (x - x₀)) • ν with hfdef
  have hfz : ∀ x, f x = zt lam ν x₀ x + ψ x • ν := fun x => by
    simp only [hfdef, zt, sub_smul]; abel
  have hlf : ∀ x, lam (f x) = ψ x := fun x => by
    simp only [hfdef, map_add, map_smul, hν, smul_eq_mul, mul_one]; ring
  have hzf : ∀ x, f x - lam (f x) • ν = zt lam ν x₀ x := fun x => by
    rw [hlf, hfz]; abel
  have hf : HasStrictFDerivAt f ((ContinuousLinearEquiv.refl ℝ (E n)) : E n →L[ℝ] E n) x₀ := by
    have h1 : HasStrictFDerivAt (fun x : E n => x - x₀) (ContinuousLinearMap.id ℝ (E n)) x₀ :=
      (hasStrictFDerivAt_id x₀).sub_const x₀
    have h2 : HasStrictFDerivAt (fun x => ψ x - lam (x - x₀)) (lam - lam) x₀ :=
      (hψd x₀).sub (lam.hasStrictFDerivAt.comp x₀ h1)
    have h3 := h1.add (h2.smul_const ν)
    convert h3 using 1
    ext w; simp
  set Φ0 := hf.toOpenPartialHomeomorph f with hΦ0
  have hΦ0c : (Φ0 : E n → E n) = f := hf.toOpenPartialHomeomorph_coe
  -- eventual properties at `x₀`
  have ev1 : ∀ᶠ x in 𝓝 x₀, ‖x - x₀‖ ≤ 2 * ‖f x‖ := by
    have := (hf.hasFDerivAt.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [this] with x hx
    have hf0 : f x₀ = 0 := by simp [hfdef, hψ0]
    have hr : ((ContinuousLinearEquiv.refl ℝ (E n)) : E n →L[ℝ] E n) (x - x₀) = x - x₀ := rfl
    rw [hf0, sub_zero, hr] at hx
    have := norm_sub_norm_le (x - x₀) (f x)
    rw [norm_sub_rev] at hx
    linarith
  have ev2 : ∀ᶠ x in 𝓝 x₀, |ψ x| ≤ (‖lam‖ + 1) * ‖x - x₀‖ := by
    have := ((hψd x₀).hasFDerivAt.isLittleO.bound (by norm_num : (0 : ℝ) < 1))
    filter_upwards [this] with x hx
    rw [hψ0, sub_zero, one_mul] at hx
    have h1 := lam.le_opNorm (x - x₀)
    have h2 := norm_sub_norm_le (ψ x) (lam (x - x₀))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h2
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self (lam (x - x₀))]
  have ev3 : ∀ᶠ x in 𝓝 x₀, 1 / 2 < fderiv ℝ ψ x ν := by
    have hc : Continuous fun x => fderiv ℝ ψ x ν :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have : (1 : ℝ) / 2 < fderiv ℝ ψ x₀ ν := by rw [← hlam, hν]; norm_num
    exact hc.continuousAt.eventually (lt_mem_nhds this)
  have ev4 : Φ0.source ∈ 𝓝 x₀ := Φ0.open_source.mem_nhds hf.mem_toOpenPartialHomeomorph_source
  obtain ⟨rs', hrs', hball⟩ := Metric.mem_nhds_iff.1 (((ev1.and ev2).and ev3).and ev4)
  set rs := min rs' r₀ with hrsdef
  have hrs : 0 < rs := lt_min hrs' hr₀
  have hbs : ball x₀ rs ⊆ ball x₀ rs' := ball_subset_ball (min_le_left _ _)
  set Φ := Φ0.restrOpen (ball x₀ rs) isOpen_ball with hΦ
  have hΦc : (Φ : E n → E n) = f := by rw [hΦ, OpenPartialHomeomorph.coe_restrOpen, hΦ0c]
  have hΦs : Φ.source = ball x₀ rs := by
    rw [hΦ, OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.2 fun x hx => (hball (hbs hx)).2
  have hx₀s : x₀ ∈ Φ.source := by rw [hΦs]; exact mem_ball_self hrs
  have htg : Φ.target ∈ 𝓝 (f x₀) := by
    rw [← hΦc]; exact Φ.open_target.mem_nhds (Φ.map_source hx₀s)
  have hf0 : f x₀ = 0 := by simp [hfdef, hψ0]
  rw [hf0] at htg
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 htg
  refine ⟨rs, ε, ‖lam‖ + 1, hrs, min_le_right _ _, hε, by positivity, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1 := (hball (hbs hx)).1.1.1
    refine h1.trans ?_
    rw [hfz]
    have := norm_add_le (zt lam ν x₀ x) (ψ x • ν)
    rw [norm_smul, Real.norm_eq_abs] at this
    linarith
  · intro x hx; exact (hball (hbs hx)).1.1.2
  · intro x hx; exact (hball (hbs hx)).1.2.le
  · intro a b R ha hb hR habR
    set Q : Set (E n) := {y | a < lam y ∧ lam y < b ∧ ‖y - lam y • ν‖ < R} with hQ
    have hQt : Q ⊆ Φ.target := by
      intro y hy
      apply hεt
      rw [mem_ball, dist_zero_right]
      have hy' : y = (y - lam y • ν) + lam y • ν := by abel
      have h1 : |lam y| ≤ max (-a) b := abs_le.2 ⟨by
        have := le_max_left (-a) b; linarith [hy.1], (hy.2.1.le.trans (le_max_right _ _))⟩
      calc ‖y‖ ≤ ‖y - lam y • ν‖ + ‖lam y • ν‖ := by
            conv_lhs => rw [hy']
            exact norm_add_le _ _
        _ ≤ R + max (-a) b * ‖ν‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add hy.2.2.le (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
        _ < ε := by linarith [mul_comm (max (-a) b) ‖ν‖]
    have hQc : Convex ℝ Q := by
      have c1 : Convex ℝ {y : E n | a < lam y} := convex_halfSpace_gt lam.isLinear a
      have c2 : Convex ℝ {y : E n | lam y < b} := convex_halfSpace_lt lam.isLinear b
      have c3 : Convex ℝ {y : E n | ‖y - lam y • ν‖ < R} := by
        have hlin : IsLinearMap ℝ (fun y : E n => y - lam y • ν) := by
          constructor
          · intro y w; simp only [map_add, add_smul]; abel
          · intro c y; simp only [map_smul, smul_eq_mul, smul_sub, mul_smul]
        have := (convex_ball (0 : E n) R).is_linear_preimage hlin
        simpa [Set.preimage, mem_ball, dist_zero_right] using this
      exact c1.inter (c2.inter c3)
    have hQne : (0 : E n) ∈ Q := by simp [hQ, ha, hb, hR]
    have hQconn : IsConnected Q := ⟨⟨0, hQne⟩, hQc.isPreconnected⟩
    have himg := hQconn.image Φ.symm (Φ.continuousOn_symm.mono hQt)
    rw [Φ.symm_image_eq_source_inter_preimage hQt, hΦs, hΦc] at himg
    convert himg using 2
    ext x
    have hzf' : ∀ x, f x - ψ x • ν = zt lam ν x₀ x := fun x => by rw [← hlf x]; exact hzf x
    simp only [mem_preimage, hQ, hlf, hzf', Set.mem_ofPred_eq]
end LocalCalderon.Thm21.PG
