module

public import Proof.LocalCalderon.Sobolev
public import Proof.LocalCalderon.CarlemanComplex
public import Proof.LocalCalderon.UCPSetup
public import Proof.LocalCalderon.UCPAlgebra
public import Proof.LocalCalderon.UCPCoeff
public import Proof.LocalCalderon.UCPComm
import Mathlib

/-! The local step of weak unique continuation.

-- Adapted from Proof/CalderonN/Continuation.lean (calderon-theorem-1-1): `local_step`. -/

@[expose] public section

noncomputable section
open MeasureTheory Metric Filter Topology Set TopologicalSpace Finset
open scoped ContDiff ENNReal

namespace LocalCalderon.Carleman

variable {d : ℕ}

/-- Zero of the jet on a ball where `u` vanishes. -/
theorem jet_ae_zero {Ω : Opens (E d)} {u : E d → ℂ} {Du : E d → E d →L[ℝ] ℂ}
    {D2u : E d → E d →L[ℝ] E d →L[ℝ] ℂ} (hu : H2Loc Ω u Du D2u) {z : E d} {s : ℝ}
    (hzΩ : ball z s ⊆ Ω) (hz : u =ᵐ[volume.restrict (ball z s)] 0) (k : Fin d) :
    jh Du k =ᵐ[volume.restrict (ball z s)] 0 := by
  let Bz : Opens (E d) := ⟨ball z s, isOpen_ball⟩
  have hle : Bz ≤ Ω := fun x hx => hzΩ hx
  have h1 := ((h2loc_coord_first hu k).mono hle).congr_ae (w := (0 : E d → ℂ)) hz
  exact h1.ae_eq TauCeti.hasWeakLineDerivOn_zero

theorem ucp_local_step {Ω : Opens (E d)} {a : E d → Matrix (Fin d) (Fin d) ℝ}
    {b : E d → Fin d → ℂ} {c : E d → ℂ}
    (hA : SmoothElliptic Ω a) (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) Ω)
    (hc : LInfLoc Ω c) {u : E d → ℂ} {Du : E d → E d →L[ℝ] ℂ}
    {D2u : E d → E d →L[ℝ] E d →L[ℝ] ℂ} (hu : H2Loc Ω u Du D2u)
    (heq : ∀ᵐ x ∂volume.restrict Ω, ndOp a b c u Du D2u x = 0)
    {x₁ z : E d} {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hd : dist x₁ z = s)
    (hball : ball x₁ ρ ⊆ Ω) (hzΩ : ball z s ⊆ Ω) (hz : u =ᵐ[volume.restrict (ball z s)] 0) :
    ∃ δ > 0, u =ᵐ[volume.restrict (ball x₁ δ)] 0 := by
  set r₀ := min (s / 4) (ρ / 2) with hr₀def
  have hr₀ : 0 < r₀ := lt_min (by linarith) (by linarith)
  have hr₀s : r₀ ≤ s / 4 := min_le_left _ _
  have hr₀ρ : r₀ < ρ := (min_le_right _ _).trans_lt (by linarith)
  set S := closedBall x₁ r₀ with hSdef
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hSΩ : S ⊆ (Ω : Set (E d)) := (closedBall_subset_ball hr₀ρ).trans hball
  obtain ⟨χ, hχin, hχout⟩ : ∃ χ : ContDiffBump x₁, χ.rIn = r₀ / 2 ∧ χ.rOut = 3 * r₀ / 4 :=
    ⟨⟨r₀ / 2, 3 * r₀ / 4, by positivity, by linarith⟩, rfl, rfl⟩
  obtain ⟨χ', hχ'in, hχ'out⟩ : ∃ χ : ContDiffBump x₁, χ.rIn = 7 * r₀ / 8 ∧ χ.rOut = r₀ :=
    ⟨⟨7 * r₀ / 8, r₀, by positivity, by linarith⟩, rfl, rfl⟩
  obtain ⟨a', b', ha', hsymm, hquad, hb', hev, haeq, hbeq⟩ :=
    exists_global_coeff Ω.isOpen hA.1 hA.2 hb χ' (by rw [hχ'out]; exact hSΩ)
  obtain ⟨lam, hlam, τ₀, C, hC, hmain⟩ := carleman_complex ha' hsymm hquad
    (contDiff_wt s z x₁) x₁ hr₀ (fun x hx => fderiv_wt_ne hs hd hr₀s hx)
  -- the data
  have hχΩ : closedBall x₁ χ.rOut ⊆ (Ω : Set (E d)) := by
    rw [hχout]; exact (closedBall_subset_closedBall (by linarith)).trans hSΩ
  have hdata := cut_data hu χ hχΩ
  set W := cutW χ u with hW
  set H := fun k => cutH χ u (jh Du) k with hH
  set G := fun i k => cutG χ u (jh Du) (jg D2u) i k with hG
  have hvan : ∀ x, x ∉ closedBall x₁ (3 * r₀ / 4) →
      W x = 0 ∧ (∀ k, H k x = 0) ∧ ∀ i k, G i k x = 0 := fun x hx =>
    cut_vanish χ u (jh Du) (jg D2u) (by rw [hχout]; exact hx)
  -- the forcing term
  set F := Fcomm a' b' χ u (jh Du) with hF
  have hK'S : closedBall x₁ (3 * r₀ / 4) ⊆ S := closedBall_subset_closedBall (by linarith)
  have hFmem : MemLp F 2 volume :=
    memLp_Fcomm ha' hb' χ hSc (by rw [hχout]; exact hK'S) (h2loc_memLp_u hu hSΩ hSc)
      (fun k => h2loc_memLp_h hu hSΩ hSc k)
  have hFvan : ∀ x, x ∉ S → F x = 0 := fun x hx =>
    Fcomm_zero_of_cut (fun k => ((cut_zero χ (by rw [hχout]; exact fun h' => hx (hK'S h'))).2.1 k))
      (fun i k => (cut_zero χ (by rw [hχout]; exact fun h' => hx (hK'S h'))).2.2 i k)
  set Φ : E d → ℝ := fun x => ‖F x‖ with hΦ
  have hΦmem : MemLp Φ 2 volume := hFmem.norm
  have hΦ0 : ∀ x, x ∉ S → Φ x = 0 := fun x hx => by simp [hΦ, hFvan x hx]
  -- bounds on the lower-order coefficients
  set β : Fin d → E d → ℝ := fun k x => ∑ i, pd i (a' i k) x with hβ
  have hβc : ∀ k, Continuous (β k) := fun k => by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((ha' i k).continuous_fderiv (by simp)).clm_apply continuous_const
  have hpc : Continuous fun x => ∑ k, ‖b' k x + ((β k x : ℝ) : ℂ)‖ :=
    continuous_finsetSum _ fun k _ =>
      ((hb' k).continuous.add (Complex.continuous_ofReal.comp (hβc k))).norm
  obtain ⟨Bp, hBp0, hBp⟩ := exists_bound_on hSc hpc
  obtain ⟨Bc, hBc0, hBc⟩ := ae_bound_of_memLp_top (hc S hSΩ hSc)
  set B := max Bp Bc with hBdef
  have hB0 : 0 ≤ B := (le_max_left _ _).trans' hBp0
  set M := 2 * ((d : ℝ) + 1) * B ^ 2 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hBcS : ∀ᵐ x ∂volume, x ∈ S → ‖c x‖ ≤ B := by
    have := (ae_restrict_iff' hSc.isClosed.measurableSet).1 hBc
    filter_upwards [this] with x hx hxS using (hx hxS).trans (le_max_right _ _)
  have heqΩ : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ndOp a b c u Du D2u x = 0 :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).1 heq
  have hbd : ∀ᵐ x ∂volume, ‖PjetC a' H G x‖ ^ 2 ≤
      2 * Φ x ^ 2 + 2 * M * (‖W x‖ ^ 2 + ∑ k, ‖H k x‖ ^ 2) := by
    filter_upwards [hBcS, heqΩ] with x hxc hxe
    by_cases hxK : x ∈ closedBall x₁ (3 * r₀ / 4)
    swap
    · obtain ⟨hW0, hH0, hG0⟩ := hvan x hxK
      simp only [PjetC, hH0, hG0, mul_zero, sum_const_zero, add_zero, norm_zero, hW0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero, add_zero]
      positivity
    have hxS : x ∈ S := hK'S hxK
    have hxin : x ∈ closedBall x₁ χ'.rIn := by
      rw [hχ'in]; exact closedBall_subset_closedBall (by linarith) hxK
    have hxball : x ∈ ball x₁ χ'.rIn := by
      rw [hχ'in]; rw [mem_closedBall] at hxK; rw [mem_ball]; linarith
    have hE := hxe (hSΩ hxS)
    have haeq' := haeq x hxin
    have hbeq' := hbeq x hxin
    have hpdeq : ∀ i k, pd i (a' i k) x = pd i (fun y => a y i k) x := fun i k => by
      show fderiv ℝ (a' i k) x (axis i) = fderiv ℝ (fun y => a y i k) x (axis i)
      rw [(hev x hxball i k).fderiv_eq]
    have hE' : -(∑ i, ∑ k, ((a' i k x : ℝ) : ℂ) * jg D2u i k x) +
        ∑ i, b' i x * jh Du i x + c x * u x = 0 := by
      simp only [haeq', hbeq']; exact hE
    have hP := algebra_P (fun i k => a' i k x) (fun k => β k x) (fun k => b' k x) (c x) (u x)
      (χ x) (fun i => dchi χ i x) (fun i k => ddchi χ i k x) (fun k => jh Du k x)
      (fun i k => jg D2u i k x) hE'
    have hPeq : PjetC a' H G x = (∑ k, (b' k x + ((β k x : ℝ) : ℂ)) * H k x + c x * W x) + F x := by
      simp only [PjetC, hH, hG, hW, cutH, cutG, cutW, Complex.real_smul, hF, Fcomm]
      exact hP
    have hΛ := lower_bound B hB0 (fun k => b' k x + ((β k x : ℝ) : ℂ)) (c x) (fun k => H k x)
      (W x)
      (fun k => by
        have h1 := single_le_sum (f := fun k => ‖b' k x + ((β k x : ℝ) : ℂ)‖)
          (fun _ _ => norm_nonneg _) (mem_univ k)
        have h2 := (le_abs_self _).trans (hBp x hxS)
        exact h1.trans (h2.trans (le_max_left _ _)))
      (hxc hxS)
    rw [hPeq]
    have h1 := norm_add_le (∑ k, (b' k x + ((β k x : ℝ) : ℂ)) * H k x + c x * W x) (F x)
    have h2 : Φ x = ‖F x‖ := rfl
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : (‖∑ k, (b' k x + ((β k x : ℝ) : ℂ)) * H k x + c x * W x‖ + ‖F x‖) ^ 2 ≤
        2 * ‖∑ k, (b' k x + ((β k x : ℝ) : ℂ)) * H k x + c x * W x‖ ^ 2 + 2 * ‖F x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖∑ k, (b' k x + ((β k x : ℝ) : ℂ)) * H k x + c x * W x‖ - ‖F x‖)]
    rw [h2]
    nlinarith
  -- where the forcing term can be nonzero
  have hzero : ∀ᵐ x ∂volume, x ∈ ball z s → u x = 0 ∧ ∀ k, jh Du k x = 0 := by
    have h0 : ∀ᵐ x ∂volume.restrict (ball z s), u x = 0 ∧ ∀ k, jh Du k x = 0 := by
      have hk : ∀ᵐ x ∂volume.restrict (ball z s), ∀ k, jh Du k x = 0 :=
        (ae_all_iff).2 fun k => jet_ae_zero hu hzΩ hz k
      filter_upwards [hz, hk] with x h1 h2 using ⟨h1, h2⟩
    exact (ae_restrict_iff' measurableSet_ball).1 h0
  have hFsupp : ∀ᵐ x ∂volume, Φ x ≠ 0 → wt s z x₁ x ≤ -(r₀ ^ 2 / 4) := by
    filter_upwards [hzero] with x hx hΦx
    have hFx : F x ≠ 0 := fun h0 => hΦx (by simp [hΦ, h0])
    have hxz : s ≤ ‖x - z‖ := by
      by_contra hlt; rw [not_le] at hlt
      have hxb : x ∈ ball z s := by rw [mem_ball, dist_eq_norm]; exact hlt
      obtain ⟨h1, h2⟩ := hx hxb
      exact hFx (Fcomm_zero_of_vanish h2 h1)
    have hxx : r₀ / 2 ≤ ‖x - x₁‖ := by
      by_contra hlt; rw [not_le] at hlt
      have hxb : x ∈ ball x₁ χ.rIn := by rw [mem_ball, dist_eq_norm, hχin]; exact hlt
      obtain ⟨h1, h2⟩ := cut_const χ hxb
      exact hFx (Fcomm_zero_of_cut h1 h2)
    unfold wt
    nlinarith [norm_nonneg (x - z), norm_nonneg (x - x₁)]
  set δ := r₀ ^ 2 / (16 * (s + r₀)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδr : δ ≤ r₀ / 2 := by rw [hδdef, div_le_iff₀ (by positivity)]; nlinarith
  have hψB : ∀ x ∈ ball x₁ δ, -(r₀ ^ 2 / 8) ≤ wt s z x₁ x := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    refine wt_ge hs hr₀ (norm_nonneg _) hx (norm_nonneg _) ?_
    have : ‖x₁ - z‖ = s := by rw [← dist_eq_norm]; exact hd
    calc ‖x - z‖ = ‖(x - x₁) + (x₁ - z)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ = _ := by rw [this]
  have hW2 : Integrable (fun x => ‖W x‖ ^ 2) := hdata.memLp_W.norm.integrable_sq
  have hΦ2 : Integrable (fun x => Φ x ^ 2) := hΦmem.integrable_sq
  have hWvan : ∀ x, x ∉ S → ‖W x‖ = 0 := fun x hx => by
    simp [(hvan x (fun h' => hx (hK'S h'))).1]
  set I := ∫ x in ball x₁ δ, ‖W x‖ ^ 2 with hIdef
  set a₀ := Real.exp (lam * -(r₀ ^ 2 / 4)) with ha₀
  set b₀ := Real.exp (lam * -(r₀ ^ 2 / 8)) with hb₀
  have hI : I ≤ 0 := by
    refine le_zero_of_decay (T := max (max τ₀ (C * M)) 1) (K := C * ∫ x, Φ x ^ 2) (a := a₀)
      (b := b₀) ?_ ?_
    · exact Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left (by nlinarith) hlam)
    intro τ hτ
    have hτ1 : 1 ≤ τ := (le_max_right _ _).trans hτ
    have hτ0 : 0 ≤ τ := by linarith
    have hτ2 : τ₀ ≤ τ := (le_max_left _ _).trans ((le_max_left _ _).trans hτ)
    have hτ3 : C * M ≤ τ := (le_max_right _ _).trans ((le_max_left _ _).trans hτ)
    have hcar := hmain τ hτ2 M hM0 hτ3 W H G hdata (3 * r₀ / 4) (by linarith) hvan Φ hΦmem hΦ0 hbd
    have iW : Integrable (fun x => Real.exp (2 * τ * phi (wt s z x₁) lam x) * ‖W x‖ ^ 2) :=
      integrable_exp_sq hSc (contDiff_wt s z x₁) lam τ hdata.memLp_W.norm hWvan
    have iΦ : Integrable (fun x => Real.exp (2 * τ * phi (wt s z x₁) lam x) * Φ x ^ 2) :=
      integrable_exp_sq hSc (contDiff_wt s z x₁) lam τ hΦmem hΦ0
    have iΦ' : Integrable (fun x => Real.exp (2 * τ * a₀) * Φ x ^ 2) := hΦ2.const_mul _
    have hJ0 : 0 ≤ ∫ x, Real.exp (2 * τ * phi (wt s z x₁) lam x) * ‖W x‖ ^ 2 :=
      integral_nonneg fun x => by positivity
    have hHs : 0 ≤ ∫ x, Real.exp (2 * τ * phi (wt s z x₁) lam x) * ∑ k, ‖H k x‖ ^ 2 :=
      integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (sum_nonneg fun k _ => sq_nonneg _)
    calc Real.exp (2 * τ * b₀) * I
        = ∫ x in ball x₁ δ, Real.exp (2 * τ * b₀) * ‖W x‖ ^ 2 := (integral_const_mul _ _).symm
      _ ≤ ∫ x in ball x₁ δ, Real.exp (2 * τ * phi (wt s z x₁) lam x) * ‖W x‖ ^ 2 := by
          refine setIntegral_mono_on (hW2.const_mul _).integrableOn iW.integrableOn
            measurableSet_ball fun x hx => ?_
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hψB x hx) hlam.le)
      _ ≤ ∫ x, Real.exp (2 * τ * phi (wt s z x₁) lam x) * ‖W x‖ ^ 2 :=
          setIntegral_le_integral iW (Eventually.of_forall fun x => by positivity)
      _ ≤ τ ^ 3 * ∫ x, Real.exp (2 * τ * phi (wt s z x₁) lam x) * ‖W x‖ ^ 2 := by
          refine le_mul_of_one_le_left hJ0 ?_
          exact one_le_pow₀ hτ1
      _ ≤ C * ∫ x, Real.exp (2 * τ * phi (wt s z x₁) lam x) * Φ x ^ 2 := by
          have : 0 ≤ τ * ∫ x, Real.exp (2 * τ * phi (wt s z x₁) lam x) * ∑ k, ‖H k x‖ ^ 2 :=
            mul_nonneg hτ0 hHs
          linarith
      _ ≤ C * ∫ x, Real.exp (2 * τ * a₀) * Φ x ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          refine integral_mono_ae iΦ iΦ' ?_
          filter_upwards [hFsupp] with x hx
          by_cases h0 : Φ x = 0
          · simp [h0]
          · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hx h0) hlam.le)
      _ = C * (∫ x, Φ x ^ 2) * Real.exp (2 * τ * a₀) := by
          rw [integral_const_mul]; ring
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _
  have hae : (fun x => ‖W x‖ ^ 2) =ᵐ[volume.restrict (ball x₁ δ)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg ‖W x‖)
      hW2.integrableOn).mp (le_antisymm hI hI0)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_ball] with x hx hxb
  have h1 : ‖W x‖ ^ 2 = 0 := hx
  have h2 : W x = 0 := norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1)
  have h3 : χ x = 1 := χ.one_of_mem_closedBall (by
    rw [hχin]; exact closedBall_subset_closedBall hδr (ball_subset_closedBall hxb))
  simpa [hW, cutW, h3] using h2

end LocalCalderon.Carleman
