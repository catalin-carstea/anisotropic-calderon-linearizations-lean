module

public import Proof.LocalCalderon.CollarD4Elliptic
import Proof.LocalCalderon.CollarD1Elem
import Mathlib

/-! # D4: Euclidean balls inside the collar and curve reversal -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set Metric MeasureTheory
open scoped ContDiff ENNReal
variable {n : ℕ}

/-- Reversing a curve preserves its length. -/
theorem curveLen_reverse (g : MetricField n) {c : ℝ → E n} (hc : ContDiff ℝ 1 c) :
    curveLen g (fun t => c (1 - t)) = curveLen g c := by
  have hd : ∀ t, deriv (fun t => c (1 - t)) t = -deriv c (1 - t) := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h2 := (hc.differentiable one_ne_zero (1 - t)).hasDerivAt.scomp t h1
    exact (h2.congr_deriv (by simp)).deriv
  have hn : ∀ x (v : E n), gNorm g x (-v) = gNorm g x v := by
    intro x v
    simp only [gNorm, gIn, gInner]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp
  unfold curveLen
  simp only [hd, hn]
  rw [intervalIntegral.integral_comp_sub_left (fun t => gNorm g (c t) (deriv c t)) 1]
  simp

theorem reverse_adm {Ω : Set (E n)} {x y : E n} {c : ℝ → E n} (hc : c ∈ Adm Ω x y) :
    (fun t => c (1 - t)) ∈ Adm Ω y x := by
  obtain ⟨h1, h0, h1', hm⟩ := hc
  refine ⟨h1.comp (contDiff_const.sub contDiff_id), by simpa using h1', by simpa using h0, ?_⟩
  intro t ht
  exact hm _ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Intrinsic distance is symmetric. -/
theorem cedist_comm' (g : MetricField n) (Ω : Set (E n)) (x y : E n) :
    cedist g Ω x y = cedist g Ω y x := by
  have key : ∀ x y : E n, cedist g Ω y x ≤ cedist g Ω x y := by
    intro x y
    refine le_iInf₂ fun c hc => ?_
    calc cedist g Ω y x ≤ ENNReal.ofReal (curveLen g (fun t => c (1 - t))) :=
          iInf₂_le _ (reverse_adm hc)
      _ = _ := by rw [curveLen_reverse g hc.1]
  exact le_antisymm (key y x) (key x y)

theorem cdist_comm' (g : MetricField n) (Ω : Set (E n)) (x y : E n) :
    cdist g Ω x y = cdist g Ω y x := by
  unfold cdist; rw [cedist_comm']

/-- The straight segment from `y` to `z` bounds the intrinsic distance. -/
theorem cedist_segment_le (g : MetricField n) {Ω : Set (E n)} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i j, ContinuousOn (fun x => g x i j) Ω)
    (hu : ∀ x ∈ Ω, ∀ v : E n, gIn g x v v ≤ B * ‖v‖ ^ 2)
    {y z : E n} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (z - y) ∈ Ω) :
    cedist g Ω y z ≤ ENNReal.ofReal (Real.sqrt B * ‖z - y‖) := by
  let c : ℝ → E n := fun t => y + t • (z - y)
  have hc : ContDiff ℝ 1 c := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hder : ∀ t, deriv c t = z - y := by
    intro t
    have hd := ((hasDerivAt_id t).smul_const (z - y)).const_add y
    simpa [c] using hd.deriv
  have hadm : c ∈ Adm Ω y z := by
    refine ⟨hc, ?_, ?_, hseg⟩ <;> simp [c]
  have hF := Construct.curve_gNorm_continuousOn hg hc hseg
  have hFI : IntervalIntegrable (fun t => gNorm g (c t) (deriv c t)) volume 0 1 :=
    hF.intervalIntegrable_of_Icc zero_le_one
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1, gNorm g (c t) (deriv c t) ≤ Real.sqrt B * ‖z - y‖ := by
    intro t ht
    have he := Real.sqrt_le_sqrt (hu (c t) (hseg t ht) (deriv c t))
    rw [Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg _), hder] at he
    simpa [gNorm, hder] using he
  have hlen : curveLen g c ≤ Real.sqrt B * ‖z - y‖ := by
    unfold curveLen
    calc
      (∫ t in (0 : ℝ)..1, gNorm g (c t) (deriv c t)) ≤
          ∫ _ in (0 : ℝ)..1, Real.sqrt B * ‖z - y‖ :=
            intervalIntegral.integral_mono_on zero_le_one hFI intervalIntegrable_const hspeed
      _ = _ := by simp
  exact (iInf₂_le c hadm).trans (ENNReal.ofReal_le_ofReal hlen)

/-- A Euclidean ball around a point of `Y`, of `g`-radius below `2R`, lies in the collar band. -/
theorem euclid_ball_in_collar (C : Collar n) {Λ : ℝ} (hΛ : 0 < Λ)
    (hup : ∀ x ∈ (C.Ω : Set (E n)), ∀ v : E n, gIn C.g x v v ≤ Λ * ‖v‖ ^ 2)
    {y : E n} (hy : y ∈ C.Y) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : Real.sqrt Λ * ρ < 2 * C.R) :
    ∀ x ∈ Metric.ball y ρ, x ∈ (C.Ωc : Set (E n)) ∧ |C.t x| < 1 / 16 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ (C.Ωc : Set (E n)) ∧
        |C.t (y + t • (x - y))| < 1 / 16 := by
  obtain ⟨Kc, hKc, hKcΩ, hnear⟩ := C.near_collar
  have hyc : y ∈ (C.Ωc : Set (E n)) := by rw [C.Y_def] at hy; exact hy.1
  have hK : ∀ x ∈ Metric.ball y ρ, (∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ (C.Ωc : Set (E n))) →
      ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ Kc ∧ |C.t (y + t • (x - y))| < 1 / 16 := by
    intro x hx hseg t ht
    have hxn : ‖x - y‖ < ρ := by simpa [dist_eq_norm] using hx
    have hseg' : ∀ u ∈ Icc (0 : ℝ) 1,
        y + u • ((y + t • (x - y)) - y) ∈ (C.Ω : Set (E n)) := by
      intro u hu
      have : y + u • ((y + t • (x - y)) - y) = y + (u * t) • (x - y) := by
        rw [add_sub_cancel_left, smul_smul]
      rw [this]
      exact C.Ωc_sub (hseg _ ⟨mul_nonneg hu.1 ht.1, by nlinarith [mul_le_mul_of_nonneg_right hu.2 ht.1, ht.2]⟩)
    have hlt : cedist C.g C.Ω y (y + t • (x - y)) < ENNReal.ofReal (2 * C.R) := by
      refine (cedist_segment_le C.g hΛ.le (BG.g_entries_continuousOn C) hup hseg').trans_lt ?_
      rw [ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])]
      have h1 : ‖y + t • (x - y) - y‖ ≤ ρ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        nlinarith [norm_nonneg (x - y), ht.2]
      calc Real.sqrt Λ * ‖y + t • (x - y) - y‖ ≤ Real.sqrt Λ * ρ := by gcongr
        _ < _ := hρ
    exact hnear y hy _ hlt
  let U : Set (E n) := {x | x ∈ Metric.ball y ρ ∧
    ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ (C.Ωc : Set (E n))}
  have hUopen : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx, hseg⟩
    have hxn : ‖x - y‖ < ρ := by simpa [dist_eq_norm] using hx
    let S : Set (E n) := (fun t : ℝ => y + t • (x - y)) '' Icc 0 1
    have hS : IsCompact S := isCompact_Icc.image (by fun_prop)
    have hSsub : S ⊆ (C.Ωc : Set (E n)) := by
      rintro _ ⟨t, ht, rfl⟩; exact hseg t ht
    obtain ⟨δ, hδ, hth⟩ := hS.exists_thickening_subset_open C.Ωc.isOpen hSsub
    refine ⟨min δ (ρ - ‖x - y‖), lt_min hδ (by linarith), fun x' hx' => ?_⟩
    have hd : dist x' x < min δ (ρ - ‖x - y‖) := hx'
    have hd1 : dist x' x < δ := hd.trans_le (min_le_left _ _)
    have hd2 : dist x' x < ρ - ‖x - y‖ := hd.trans_le (min_le_right _ _)
    refine ⟨?_, fun t ht => hth ?_⟩
    · rw [mem_ball, dist_eq_norm]
      have := norm_sub_le (x' - x) (y - x)
      have h3 : ‖x' - y‖ ≤ ‖x' - x‖ + ‖x - y‖ := by
        calc ‖x' - y‖ = ‖(x' - x) + (x - y)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      rw [dist_eq_norm] at hd2
      linarith
    · rw [Metric.mem_thickening_iff]
      refine ⟨y + t • (x - y), ⟨t, ht, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have : y + t • (x' - y) - (y + t • (x - y)) = t • (x' - x) := by
        rw [smul_sub, smul_sub, smul_sub]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      rw [dist_eq_norm] at hd1
      nlinarith [norm_nonneg (x' - x), ht.2]
  have hycl : y ∈ U := ⟨mem_ball_self hρ0, fun t _ => by simpa using hyc⟩
  have hcl : closure U ∩ Metric.ball y ρ ⊆ U := by
    rintro x ⟨hxcl, hxb⟩
    refine ⟨hxb, fun t ht => ?_⟩
    have hcont : Continuous (fun x : E n => y + t • (x - y)) := by fun_prop
    have hmaps : MapsTo (fun x : E n => y + t • (x - y)) U Kc := by
      intro x' hx'
      exact (hK x' hx'.1 hx'.2 t ht).1
    have := map_mem_closure hcont hxcl hmaps
    rw [hKc.isClosed.closure_eq] at this
    exact hKcΩ this
  have hsub := (convex_ball y ρ).isPreconnected.subset_of_closure_inter_subset hUopen
    ⟨y, mem_ball_self hρ0, hycl⟩ hcl
  intro x hx
  have hxU := hsub hx
  have h1 := hK x hx hxU.2
  refine ⟨?_, ?_, fun t ht => ⟨hKcΩ (h1 t ht).1, (h1 t ht).2⟩⟩
  · simpa using hKcΩ (h1 1 ⟨zero_le_one, le_rfl⟩).1
  · simpa using (h1 1 ⟨zero_le_one, le_rfl⟩).2

end LocalCalderon.Thm21.Geom.D4Local
