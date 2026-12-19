module

public import Proof.LocalCalderon.CollarD5JointCont
import Mathlib

/-! Continuous inverses for strictly increasing radial changes of coordinate. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter
open scoped Topology

/-- Increasing surjective changes of the last coordinate give a partial
homeomorphism over an open set of horizontal variables. -/
theorem vertical_homeomorph {Z : Type} [TopologicalSpace Z] {U : Set Z} (hU : IsOpen U)
    {f : Z × ℝ → ℝ} (hf : ContinuousOn f (U ×ˢ univ))
    (hmono : ∀ z ∈ U, StrictMono (fun t => f (z,t)))
    (hsurj : ∀ z ∈ U, Function.Surjective (fun t => f (z,t))) :
    ∃ e : OpenPartialHomeomorph (Z × ℝ) (Z × ℝ),
      e.source = U ×ˢ univ ∧ e.target = U ×ˢ univ ∧
        ∀ q, e q = (q.1, f q) := by
  classical
  let inv : Z × ℝ → ℝ := fun q => Function.invFun (fun t => f (q.1,t)) q.2
  have hl (z : Z) (hz : z ∈ U) (t : ℝ) : inv (z, f (z,t)) = t :=
    Function.leftInverse_invFun (hmono z hz).injective t
  have hr (z : Z) (hz : z ∈ U) (t : ℝ) : f (z, inv (z,t)) = t :=
    Function.rightInverse_invFun (hsurj z hz) t
  have hc : ContinuousOn inv (U ×ˢ univ) := by
    intro q hq
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let a := inv q - ε / 2
    let b := inv q + ε / 2
    have ha : a < inv q := by dsimp [a]; linarith
    have hb : inv q < b := by dsimp [b]; linarith
    have hfa : f (q.1, a) < q.2 := ((hmono q.1 hq.1) ha).trans_eq (hr q.1 hq.1 q.2)
    have hfb : q.2 < f (q.1, b) := (hr q.1 hq.1 q.2).symm.trans_lt ((hmono q.1 hq.1) hb)
    have hfc (t : ℝ) : ContinuousAt (fun w : Z × ℝ => f (w.1,t)) q := by
      let g : Z × ℝ → Z × ℝ := fun w => (w.1,t)
      have hg : Continuous g := continuous_fst.prodMk continuous_const
      have H : ContinuousAt f (g q) :=
        hf.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hq.1, mem_univ _⟩)
      exact H.comp hg.continuousAt
    have heₐ := (continuous_snd.continuousAt.sub (hfc a)).eventually (lt_mem_nhds (sub_pos.mpr hfa))
    have heᵦ := ((hfc b).sub continuous_snd.continuousAt).eventually (lt_mem_nhds (sub_pos.mpr hfb))
    have hU' : ∀ᶠ w : Z × ℝ in 𝓝 q, w.1 ∈ U :=
      continuous_fst.continuousAt.eventually (hU.mem_nhds hq.1)
    filter_upwards [heₐ, heᵦ, hU'] with w hwa hwb hwU
    change 0 < w.2 - f (w.1,a) at hwa
    change 0 < f (w.1,b) - w.2 at hwb
    have ha' := (hmono w.1 hwU).lt_iff_lt.1 ((sub_pos.mp hwa).trans_eq (hr w.1 hwU w.2).symm)
    have hb' := (hmono w.1 hwU).lt_iff_lt.1 ((hr w.1 hwU w.2).trans_lt (sub_pos.mp hwb))
    rw [Real.dist_eq, abs_lt]
    dsimp only [a,b] at ha' hb'
    constructor <;> linarith
  let e : OpenPartialHomeomorph (Z × ℝ) (Z × ℝ) := {
    toFun := fun q => (q.1, f q)
    invFun := fun q => (q.1, inv q)
    source := U ×ˢ univ
    target := U ×ˢ univ
    map_source' := fun _ hx => ⟨hx.1, mem_univ _⟩
    map_target' := fun _ hx => ⟨hx.1, mem_univ _⟩
    left_inv' := fun q hq => Prod.ext rfl (hl q.1 hq.1 q.2)
    right_inv' := fun q hq => Prod.ext rfl (hr q.1 hq.1 q.2)
    continuousOn_toFun := continuous_fst.continuousOn.prodMk hf
    continuousOn_invFun := continuous_fst.continuousOn.prodMk hc
    open_source := hU.prod isOpen_univ
    open_target := hU.prod isOpen_univ
  }
  exact ⟨e, rfl, rfl, fun _ => rfl⟩

/-- Clamping the slice argument and extending with unit slope preserves strict
monotonicity and makes the extension surjective. -/
theorem clamp_extend_strict_surj {l r : ℝ} (hlr : l ≤ r) {f : ℝ → ℝ}
    (hmono : StrictMonoOn f (Icc l r)) (hc : ContinuousOn f (Icc l r)) :
    let c := fun t => min r (max l t)
    let g := fun t => f (c t) + (t - c t)
    StrictMono g ∧ Function.Surjective g := by
  let c := fun t => min r (max l t)
  let g := fun t => f (c t) + (t - c t)
  have hmem (t : ℝ) : c t ∈ Icc l r :=
    ⟨le_min hlr (le_max_left _ _), min_le_left _ _⟩
  have hcm : Monotone c := fun _ _ h => min_le_min_left r (max_le_max_left l h)
  have hdm : Monotone (fun t => t - c t) := by
    intro s t hst
    change s - min r (max l s) ≤ t - min r (max l t)
    rcases le_total s l with hs | hs <;> rcases le_total t l with ht | ht <;>
      rcases le_total s r with hs' | hs' <;> rcases le_total t r with ht' | ht' <;>
      simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, hs, ht, hs', ht', hlr] <;>
      linarith
  have hg : StrictMono g := by
    intro s t hst
    rcases eq_or_lt_of_le (hcm hst.le) with h | h
    · exact add_lt_add_of_le_of_lt (by rw [h]) (by rw [h]; linarith)
    · exact add_lt_add_of_lt_of_le (hmono (hmem s) (hmem t) h) (hdm hst.le)
  have hc₀ : Continuous c := continuous_const.min (continuous_const.max continuous_id)
  have hgc : Continuous g :=
    (hc.comp_continuous hc₀ hmem).add (continuous_id.sub hc₀)
  refine ⟨hg, fun v => ?_⟩
  let t₁ := min l (v + l - f l)
  let t₂ := max r (v + r - f r)
  have ht₁ : t₁ ≤ l := min_le_left ..
  have ht₂ : r ≤ t₂ := le_max_left ..
  have hg₁ : g t₁ ≤ v := by
    have H := min_le_right l (v + l - f l)
    change f (min r (max l t₁)) + (t₁ - min r (max l t₁)) ≤ _
    rw [max_eq_left ht₁, min_eq_right hlr]
    linarith
  have hg₂ : v ≤ g t₂ := by
    have H := le_max_right r (v + r - f r)
    change _ ≤ f (min r (max l t₂)) + (t₂ - min r (max l t₂))
    rw [max_eq_right (hlr.trans ht₂), min_eq_left ht₂]
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (ht₁.trans (hlr.trans ht₂)) hgc.continuousOn
    (show v ∈ Icc (g t₁) (g t₂) from ⟨hg₁,hg₂⟩)
  exact ⟨t, ht⟩

end LocalCalderon.Thm21.Geom
