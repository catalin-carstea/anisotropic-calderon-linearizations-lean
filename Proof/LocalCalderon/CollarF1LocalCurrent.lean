module

public import Proof.LocalCalderon.CollarF1LevelVanishing
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib

/-! Local coordinate currents above a regular collar level. -/

public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set MeasureTheory Filter
open scoped ContDiff Topology
variable {d : ℕ}

private theorem coordDiv_congr_germ {V W : E d → Fin d → ℝ} {x : E d}
    (h : V =ᶠ[𝓝 x] W) : coordDiv V x = coordDiv W x := by
  unfold coordDiv
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ (fun y => V y i) x (axis i) = fderiv ℝ (fun y => W y i) x (axis i)
  exact congrArg (fun f : E d →L[ℝ] ℝ => f (axis i)) (h.fun_comp (fun v => v i)).fderiv_eq

private theorem coordDiv_zero_off {V : E d → Fin d → ℝ} {K : Set (E d)}
    (hK : IsClosed K) (hV : ∀ x ∉ K, V x = 0) {x : E d} (hx : x ∉ K) :
    coordDiv V x = 0 := by
  have he : V =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hx) fun y hy => hV y hy
  rw [coordDiv_congr_germ he]
  simp [coordDiv, d1]

/-- Extend the level and a current supported in a compact set, preserving
their germs where the current contributes to the chosen superlevel integral. -/
theorem localize_level_current {S U K : Set (E d)} {l : E d → ℝ} {V : E d → Fin d → ℝ}
    (hS : MeasurableSet S) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ∩ closure S ⊆ U)
    (hSlevel : ∀ x ∈ U, x ∈ S ↔ 1 < l x) (hl : ContDiffOn ℝ 1 l U)
    (hV : ∀ i, ContDiffOn ℝ 1 (fun x => V x i) U) (hVz : ∀ x ∉ K, V x = 0) :
    ∃ (l' : E d → ℝ) (V' : E d → Fin d → ℝ) (χ : E d → ℝ),
      ContDiff ℝ 1 l' ∧ (∀ i, ContDiff ℝ 1 (fun x => V' x i)) ∧
      (∀ i, HasCompactSupport (fun x => V' x i)) ∧
      HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ tsupport χ, x ∈ U ∧ l' =ᶠ[𝓝 x] l) ∧
      (∀ x i, V' x i = χ x * V x i) ∧
      IntegrableOn (coordDiv V) S ∧
      (∫ x in S, coordDiv V x) = ∫ x in {x | 1 < l' x}, coordDiv V' x := by
  have hK' := hK.inter_right (isClosed_closure (s := S))
  obtain ⟨χ, hχ, hχb, hχone, hχc, hχU⟩ := hK'.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  obtain ⟨η, hη, _, hηone, _, hηU⟩ := hχc.exists_contDiff_cutoff_eventuallyEq_one hU hχU
  let l' := fun x => η x * l x
  let V' := fun x i => χ x * V x i
  have prod_contDiff (φ f : E d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφU : tsupport φ ⊆ U)
      (hf : ContDiffOn ℝ 1 f U) : ContDiff ℝ 1 (fun x => φ x * f x) := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport φ
    · exact (hφ.of_le (by simp)).contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hφU hx)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      exact (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => by simp [hy]
  have hl' : ContDiff ℝ 1 l' := prod_contDiff η l hη hηU hl
  have hV' (i : Fin d) : ContDiff ℝ 1 (fun x => V' x i) :=
    prod_contDiff χ (fun x => V x i) hχ hχU (hV i)
  have hV'c (i : Fin d) : HasCompactSupport (fun x => V' x i) :=
    hχc.mul_right
  have hV'χ (x) (hx : x ∉ tsupport χ) : V' x = 0 := by
    ext i
    simp [V', image_eq_zero_of_notMem_tsupport hx]
  have hV'K (x) (hx : x ∉ K) : V' x = 0 := by
    ext i
    simp [V', hVz x hx]
  have heq (x) (hx : x ∈ S) : coordDiv V' x = coordDiv V x := by
    by_cases h : x ∈ K
    · have hloc := hχone x ⟨h, subset_closure hx⟩
      apply coordDiv_congr_germ
      refine hloc.mono fun y hy => ?_
      funext i
      simp [V', hy]
    · rw [coordDiv_zero_off hK.isClosed hVz h, coordDiv_zero_off hK.isClosed hV'K h]
  have hl'eq (x) (hx : x ∈ tsupport χ) : l' =ᶠ[𝓝 x] l :=
    (hηone x hx).mono fun y hy => by simp [l', hy]
  have hcut : S.indicator (coordDiv V') = {x | 1 < l' x}.indicator (coordDiv V') := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · have hiff : x ∈ S ↔ x ∈ {x | 1 < l' x} := by
        change x ∈ S ↔ 1 < l' x
        rw [(hl'eq x hx).self_of_nhds]
        exact hSlevel x (hχU hx)
      by_cases hs : x ∈ S
      · rw [indicator_of_mem hs, indicator_of_mem (hiff.mp hs)]
      · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs (hiff.mpr h))]
    · have hz := coordDiv_zero_off (isClosed_tsupport χ) hV'χ hx
      simp [indicator_apply, hz]
  refine ⟨l', V', χ, hl', hV', hV'c, hχc, fun x => hχb (mem_range_self x), fun x hx => ⟨hχU hx, hl'eq x hx⟩, fun _ _ => rfl, ?_, ?_⟩
  · have h := (coordDiv_integrable hV' hV'c).integrableOn (s := S)
    exact h.congr ((ae_restrict_mem hS).mono heq)
  calc
    _ = ∫ x in S, coordDiv V' x := setIntegral_congr_fun hS fun x hx => (heq x hx).symm
    _ = _ := by rw [← integral_indicator hS,
      ← integral_indicator (isOpen_lt continuous_const hl'.continuous).measurableSet, hcut]

theorem local_integral_coordDiv_le_zero {S U K : Set (E d)} {l : E d → ℝ} {V : E d → Fin d → ℝ}
    (hS : MeasurableSet S) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ∩ closure S ⊆ U)
    (hSlevel : ∀ x ∈ U, x ∈ S ↔ 1 < l x) (hl : ContDiffOn ℝ 1 l U)
    (hV : ∀ i, ContDiffOn ℝ 1 (fun x => V x i) U) (hVz : ∀ x ∉ K, V x = 0)
    (hflux : ∀ x ∈ U, 0 ≤ coordDot (fun i => d1 l i x) (V x)) :
    (∫ x in S, coordDiv V x) ≤ 0 := by
  obtain ⟨l', V', χ, hl', hV', hV'c, _, hχ, hχU, he, _, hi⟩ :=
    localize_level_current hS hU hK hKU hSlevel hl hV hVz
  rw [hi]
  apply integral_coordDiv_above_le_zero hl' hV' hV'c
  intro x
  by_cases hx : x ∈ tsupport χ
  · obtain ⟨hxU, hel⟩ := hχU x hx
    have hdl (i) : d1 l' i x = d1 l i x := congrArg (fun f : E d →L[ℝ] ℝ => f (axis i)) hel.fderiv_eq
    simp only [hdl, he, coordDot, mul_left_comm (d1 l _ x), ← Finset.mul_sum]
    exact mul_nonneg (hχ x).1 (hflux x hxU)
  · simp [coordDot, he, image_eq_zero_of_notMem_tsupport hx]

theorem local_integral_coordDiv_eq_zero {S U K : Set (E d)} {l : E d → ℝ} {V : E d → Fin d → ℝ}
    (hS : MeasurableSet S) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ∩ closure S ⊆ U)
    (hSlevel : ∀ x ∈ U, x ∈ S ↔ 1 < l x) (hl : ContDiffOn ℝ 1 l U)
    (hV : ∀ i, ContDiffOn ℝ 1 (fun x => V x i) U) (hVz : ∀ x ∉ K, V x = 0)
    {D : ℝ} (hD : 0 ≤ D)
    (hflux : ∀ x ∈ U, |coordDot (fun i => d1 l i x) (V x)| ≤ D * |l x - 1|) :
    (∫ x in S, coordDiv V x) = 0 := by
  obtain ⟨l', V', χ, hl', hV', hV'c, _, hχ, hχU, he, _, hi⟩ :=
    localize_level_current hS hU hK hKU hSlevel hl hV hVz
  rw [hi]
  apply integral_coordDiv_above_eq_zero hl' hV' hV'c hD
  intro x
  by_cases hx : x ∈ tsupport χ
  · obtain ⟨hxU, hel⟩ := hχU x hx
    have hdl (i) : d1 l' i x = d1 l i x := congrArg (fun f : E d →L[ℝ] ℝ => f (axis i)) hel.fderiv_eq
    simp only [hdl, he, coordDot, mul_left_comm (d1 l _ x), ← Finset.mul_sum, abs_mul,
      abs_of_nonneg (hχ x).1, hel.self_of_nhds]
    have h := mul_le_mul_of_nonneg_right (hχ x).2
      (abs_nonneg (coordDot (fun i => d1 l i x) (V x)))
    rw [one_mul] at h
    exact h.trans (hflux x hxU)
  · simp [coordDot, he, image_eq_zero_of_notMem_tsupport hx, mul_nonneg hD (abs_nonneg _)]


theorem local_integral_coordDiv_eq_zero_of_factor
    {S U K : Set (E d)} {l F : E d → ℝ} {V : E d → Fin d → ℝ}
    (hS : MeasurableSet S) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ∩ closure S ⊆ U)
    (hSlevel : ∀ x ∈ U, x ∈ S ↔ 1 < l x) (hl : ContDiffOn ℝ 1 l U)
    (hV : ∀ i, ContDiffOn ℝ 1 (fun x => V x i) U) (hVz : ∀ x ∉ K, V x = 0)
    (hF : ContinuousOn F U)
    (hflux : ∀ x ∈ U, coordDot (fun i => d1 l i x) (V x) = (l x - 1) * F x) :
    (∫ x in S, coordDiv V x) = 0 := by
  obtain ⟨l', V', χ, hl', hV', hV'c, hχc, hχ, hχU, he, _, hi⟩ :=
    localize_level_current hS hU hK hKU hSlevel hl hV hVz
  obtain ⟨D, hD⟩ := hχc.exists_bound_of_continuousOn (hF.mono fun x hx => (hχU x hx).1)
  rw [hi]
  apply integral_coordDiv_above_eq_zero hl' hV' hV'c (show 0 ≤ max 0 D from le_max_left _ _)
  intro x
  by_cases hx : x ∈ tsupport χ
  · obtain ⟨hxU, hel⟩ := hχU x hx
    have hdl (i) : d1 l' i x = d1 l i x :=
      congrArg (fun f : E d →L[ℝ] ℝ => f (axis i)) hel.fderiv_eq
    have hd : |F x| ≤ max 0 D := (Real.norm_eq_abs (F x) ▸ hD x hx).trans (le_max_right _ _)
    have hscale : coordDot (fun i => d1 l' i x) (V' x) =
        χ x * coordDot (fun i => d1 l i x) (V x) := by
      simp only [hdl, he, coordDot, mul_left_comm (d1 l _ x), ← Finset.mul_sum]
    rw [hscale, hflux x hxU, hel.self_of_nhds, abs_mul, abs_mul, abs_of_nonneg (hχ x).1]
    calc
      _ ≤ 1 * (|l x - 1| * |F x|) := mul_le_mul_of_nonneg_right (hχ x).2 (by positivity)
      _ ≤ _ := by rw [one_mul, mul_comm (max 0 D)]; gcongr
  · simp [coordDot, he, image_eq_zero_of_notMem_tsupport hx]
    positivity

end LocalCalderon.Thm21.Geom.Energy
