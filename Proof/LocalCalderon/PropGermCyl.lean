module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.PropGermChart
public import Proof.LocalCalderon.PropGermC2
import Mathlib

/-! The cylinder `{-ℓ < ψ < b, ‖zt‖ < R}` and its cut-off (TeX 2580–2600): the data of
`interp_cutoff` for one factor. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PG
open Set Metric Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- The cylinder in straightened coordinates. -/
def box (ψ : E n → ℝ) (lam : E n →L[ℝ] ℝ) (ν x₀ : E n) (rs a b R : ℝ) : Set (E n) :=
  ball x₀ rs ∩ {x | a < ψ x ∧ ψ x < b ∧ ‖zt lam ν x₀ x‖ < R}

theorem isOpen_box {ψ : E n → ℝ} (hψ : Continuous ψ) (lam : E n →L[ℝ] ℝ) (ν x₀ : E n)
    (rs a b R : ℝ) : IsOpen (box ψ lam ν x₀ rs a b R) := by
  have hz := continuous_zt lam ν x₀
  exact isOpen_ball.inter ((isOpen_lt continuous_const hψ).inter
    ((isOpen_lt hψ continuous_const).inter (isOpen_lt hz.norm continuous_const)))

theorem box_subset_ball {ψ : E n → ℝ} {lam : E n →L[ℝ] ℝ} {ν x₀ : E n} {rs a b R : ℝ} :
    box ψ lam ν x₀ rs a b R ⊆ ball x₀ rs := inter_subset_left

/-- Vanishing of the derivatives of a locally constant function. -/
theorem fderiv_eq_zero_of_ev_const {χ : E n → ℝ} {x : E n} {c : ℝ}
    (h : χ =ᶠ[𝓝 x] fun _ => c) : fderiv ℝ χ x = 0 ∧ fderiv ℝ (fderiv ℝ χ) x = 0 := by
  have h1 : ∀ y, χ =ᶠ[𝓝 y] (fun _ => c) → fderiv ℝ χ y = 0 := fun y hy => by
    rw [hy.fderiv_eq]; simp
  refine ⟨h1 x h, ?_⟩
  have : fderiv ℝ χ =ᶠ[𝓝 x] fun _ => 0 := h.eventuallyEq_nhds.mono fun y hy => h1 y hy
  rw [this.fderiv_eq]; simp

/-- **The cut-off data of a cylinder.** -/
theorem cyl {g : E n → Matrix (Fin n) (Fin n) ℝ} {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {lam : E n →L[ℝ] ℝ} {ν x₀ : E n} {rs : ℝ} (hrs : 0 < rs)
    (hlow : ∀ x ∈ ball x₀ rs, ‖x - x₀‖ ≤ 2 * (‖zt lam ν x₀ x‖ + |ψ x| * ‖ν‖))
    (hstrict : ∀ x ∈ ball x₀ rs, StrictAt g ψ x)
    {ℓ δ b tS tO R : ℝ} (hδ : 0 < δ) (hℓ : 4 * δ < ℓ) (hb0 : 0 < b) (hbℓ : b ≤ ℓ)
    (htS : tS < b - 2 * δ) (htO : tO ≤ b - 2 * δ) (hR : 0 < R)
    (hloc : 2 * (3 * R / 4 + ℓ * ‖ν‖) < rs / 2) :
    ∃ χ K Sc, CutData g ψ χ (box ψ lam ν x₀ rs (-ℓ) b R) K Sc
      (box ψ lam ν x₀ rs (-ℓ) b R ∩ {x | -δ < ψ x ∧ ψ x < tO ∧ ‖zt lam ν x₀ x‖ < R / 8})
      (box ψ lam ν x₀ rs (-ℓ) b R ∩ {x | tS < ψ x ∨ R / 4 < ‖zt lam ν x₀ x‖})
      (-ℓ + 2 * δ) (-δ) b := by
  have hψc : Continuous ψ := hψ.continuous
  have hzc := continuous_zt lam ν x₀
  set Ω := box ψ lam ν x₀ rs (-ℓ) b R with hΩ
  have hΩo : IsOpen Ω := isOpen_box hψc lam ν x₀ rs (-ℓ) b R
  -- the three bumps
  let h : ContDiffBump ((b - ℓ) / 2 : ℝ) :=
    ⟨(b + ℓ) / 2 - 2 * δ, (b + ℓ) / 2 - δ, by linarith, by linarith⟩
  let k : ContDiffBump (0 : E n) := ⟨R / 2, 3 * R / 4, by linarith, by linarith⟩
  let ζ : ContDiffBump x₀ := ⟨rs / 2, 3 * rs / 4, by linarith, by linarith⟩
  have hh1 : ∀ t, -ℓ + 2 * δ ≤ t → t ≤ b - 2 * δ → h t = 1 := fun t h1 h2 =>
    h.one_of_mem_closedBall (by
      rw [Real.closedBall_eq_Icc]; constructor <;> simp only [h] <;> linarith)
  have hhs : ∀ t, t ∈ tsupport h → -ℓ + δ ≤ t ∧ t ≤ b - δ := fun t ht => by
    rw [h.tsupport_eq, Real.closedBall_eq_Icc] at ht
    simp only [h, mem_Icc] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hk1 : ∀ y : E n, ‖y‖ ≤ R / 2 → k y = 1 := fun y hy =>
    k.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hy)
  have hks : ∀ y : E n, y ∈ tsupport k → ‖y‖ ≤ 3 * R / 4 := fun y hy => by
    rw [k.tsupport_eq, mem_closedBall, dist_zero_right] at hy; exact hy
  have hζ1 : ∀ x, ‖x - x₀‖ ≤ rs / 2 → ζ x = 1 := fun x hx =>
    ζ.one_of_mem_closedBall (by rw [mem_closedBall, dist_eq_norm]; exact hx)
  have hζs : tsupport ζ ⊆ ball x₀ rs := by
    rw [ζ.tsupport_eq]; exact closedBall_subset_ball (by simp only [ζ]; linarith)
  set χt : E n → ℝ := fun x => h (ψ x) * k (zt lam ν x₀ x) with hχt
  set χ : E n → ℝ := fun x => ζ x * χt x with hχ
  -- localization
  have hloc' : ∀ x ∈ ball x₀ rs, |ψ x| ≤ ℓ → ‖zt lam ν x₀ x‖ ≤ 3 * R / 4 →
      ‖x - x₀‖ < rs / 2 := fun x hx h1 h2 => by
    refine (hlow x hx).trans_lt (lt_of_le_of_lt ?_ hloc)
    have := mul_le_mul_of_nonneg_right h1 (norm_nonneg ν)
    linarith
  have hχts : tsupport χt ⊆ {x | -ℓ + δ ≤ ψ x ∧ ψ x ≤ b - δ ∧ ‖zt lam ν x₀ x‖ ≤ 3 * R / 4} := by
    intro x hx
    have h1 : x ∈ tsupport (h ∘ ψ) := tsupport_mul_subset_left hx
    have h2 : x ∈ tsupport (k ∘ zt lam ν x₀) := tsupport_mul_subset_right hx
    obtain ⟨a1, a2⟩ := hhs _ (tsupport_comp_subset_preimage h hψc h1)
    exact ⟨a1, a2, hks _ (tsupport_comp_subset_preimage k hzc h2)⟩
  have habs : ∀ x, -ℓ + δ ≤ ψ x → ψ x ≤ b - δ → |ψ x| ≤ ℓ := fun x h1 h2 =>
    abs_le.2 ⟨by linarith, by linarith⟩
  have hχeq : ∀ x ∈ ball x₀ rs, χ x = χt x := by
    intro x hx
    by_cases h0 : χt x = 0
    · simp [hχ, h0]
    · have hm : x ∈ tsupport χt := subset_tsupport _ h0
      obtain ⟨a1, a2, a3⟩ := hχts hm
      rw [hχ]; dsimp only
      rw [hζ1 x (hloc' x hx (habs x a1 a2) a3).le, one_mul]
  set K := closedBall x₀ (rs / 2) ∩
    {x | -ℓ + δ ≤ ψ x ∧ ψ x ≤ b - δ ∧ ‖zt lam ν x₀ x‖ ≤ 3 * R / 4} with hKdef
  set Sc := K ∩ {x | b - 2 * δ ≤ ψ x ∨ R / 2 ≤ ‖zt lam ν x₀ x‖} with hScdef
  have hKc : IsClosed {x | -ℓ + δ ≤ ψ x ∧ ψ x ≤ b - δ ∧ ‖zt lam ν x₀ x‖ ≤ 3 * R / 4} :=
    (isClosed_le continuous_const hψc).inter
      ((isClosed_le hψc continuous_const).inter (isClosed_le hzc.norm continuous_const))
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right hKc
  have hKball : K ⊆ ball x₀ rs := fun x hx =>
    closedBall_subset_ball (by linarith) hx.1
  have hKΩ : K ⊆ Ω := fun x hx => by
    refine ⟨hKball hx, ?_, ?_, ?_⟩
    · linarith [hx.2.1]
    · linarith [hx.2.2.1]
    · linarith [hx.2.2.2]
  refine ⟨χ, K, Sc, ?_⟩
  exact {
    hψ := hψ
    hχ := ζ.contDiff.mul ((h.contDiff.comp hψ).mul
      (k.contDiff.comp (by unfold zt; fun_prop)))
    hK := hK
    hKΩ := hKΩ
    hχK := by
      intro x hx
      have h1 : x ∈ tsupport ζ := tsupport_mul_subset_left hx
      have h2 : x ∈ tsupport χt := tsupport_mul_subset_right hx
      have hxb := hζs h1
      obtain ⟨a1, a2, a3⟩ := hχts h2
      exact ⟨mem_closedBall.2 (by rw [dist_eq_norm]; exact
        (hloc' x hxb (habs x a1 a2) a3).le), a1, a2, a3⟩
    hstrict := fun x hx => hstrict x (hKball hx)
    hO := hΩo.inter ((isOpen_lt continuous_const hψc).inter
      ((isOpen_lt hψc continuous_const).inter (isOpen_lt hzc.norm continuous_const)))
    hOΩ := inter_subset_left
    hSc := hK.inter_right ((isClosed_le continuous_const hψc).union
      (isClosed_le continuous_const hzc.norm))
    hS := hΩo.inter ((isOpen_lt continuous_const hψc).union
      (isOpen_lt continuous_const hzc.norm))
    hSΩ := inter_subset_left
    hScS := by
      intro x hx
      refine ⟨hKΩ hx.1, ?_⟩
      rcases hx.2 with h1 | h1
      · left; linarith
      · right; linarith
    h1 := by linarith
    h2 := by linarith
    hχO := by
      intro x hx
      rw [hχeq x (box_subset_ball hx.1)]
      simp only [hχt]
      rw [hh1 _ (by linarith [hx.2.1]) (by linarith [hx.2.2.1]),
        hk1 _ (by linarith [hx.2.2.2]), mul_one]
    hψO := fun x hx => hx.2.1.le
    hψK := fun x hx => by linarith [hx.2.2.1]
    hcut := by
      intro x hxK hxS hψx
      have hb2 : ψ x < b - 2 * δ := by
        by_contra hc; exact hxS ⟨hxK, Or.inl (not_lt.1 hc)⟩
      have hz2 : ‖zt lam ν x₀ x‖ < R / 2 := by
        by_contra hc; exact hxS ⟨hxK, Or.inr (not_lt.1 hc)⟩
      refine fderiv_eq_zero_of_ev_const (c := 1) ?_
      have hV : IsOpen (ball x₀ rs ∩ {y | -ℓ + 2 * δ < ψ y ∧ ψ y < b - 2 * δ ∧
          ‖zt lam ν x₀ y‖ < R / 2}) :=
        isOpen_ball.inter ((isOpen_lt continuous_const hψc).inter
          ((isOpen_lt hψc continuous_const).inter (isOpen_lt hzc.norm continuous_const)))
      filter_upwards [hV.mem_nhds ⟨hKball hxK, hψx, hb2, hz2⟩] with y hy
      rw [hχeq y hy.1]
      simp only [hχt]
      rw [hh1 _ hy.2.1.le hy.2.2.1.le, hk1 _ hy.2.2.2.le, mul_one] }

end LocalCalderon.Thm21.PG
