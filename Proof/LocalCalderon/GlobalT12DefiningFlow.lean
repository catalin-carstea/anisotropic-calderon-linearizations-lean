module

public import Proof.LocalCalderon.Geometry
import Mathlib
import TauCeti.Analysis.ODE.LocalFlow

/-! # T12: the flow of the normalized gradient straightens the defining function -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter Set Metric
open scoped ContDiff Topology

variable {n : ℕ}

private def faceProjection (k : Fin n) (x : E n) : E n := x - x k • axis k

private theorem faceProjection_coord (k : Fin n) (x : E n) : faceProjection k x k = 0 := by
  simp [faceProjection, axis]

private theorem faceProjection_face (k : Fin n) {x : E n} (hx : x k = 0) :
    faceProjection k x = x := by simp [faceProjection, hx]

private theorem faceProjection_slide (k : Fin n) (x : E n) (s : ℝ) :
    faceProjection k (x + s • axis k) = faceProjection k x := by
  simp only [faceProjection, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h : (axis k : E n) k = 1 := by simp [axis]
  rw [h, mul_one, add_smul]
  abel

/-- Integrate a vector field taking the defining function to unit speed, starting on the
horizontal face. The height and the velocity are tracked simultaneously near the base point. -/
theorem exists_defining_flow_map {k : Fin n} {a : E n} (ha : a k = 0)
    {Ω : Set (E n)} (hΩ : IsOpen Ω) (haΩ : a ∈ Ω)
    {t : E n → ℝ} (ht : ContDiffOn ℝ ∞ t Ω)
    (htface : ∀ x ∈ Ω, x k = 0 → t x = 0)
    {v : E n → E n} (hv : ContDiffOn ℝ ∞ v Ω)
    (hvt : ∀ x ∈ Ω, fderiv ℝ t x (v x) = 1)
    (hvpos : ∀ x ∈ Ω, 0 < v x k) :
    ∃ Ψ : E n → E n, (∀ y, y k = 0 → Ψ y = y) ∧
      ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ Ψ y ∧ Ψ y ∈ Ω ∧
        fderiv ℝ Ψ y (axis k) = v (Ψ y) ∧ t (Ψ y) = y k ∧
        (0 < y k → 0 < Ψ y k) ∧ (y k < 0 → Ψ y k < 0) := by
  obtain ⟨F, U, hU, haU, hF, hF₀, _, hFder⟩ :=
    ODE.exists_contDiffOn_localFlow (n := ⊤) v (by simpa using hv) (hΩ.mem_nhds haΩ)
  let f : E n × ℝ → E n := fun p => F p.1 p.2
  have hfa : f (a, 0) = a := hF₀ a
  have hFc : ContDiffOn ℝ ∞ f U := by simpa [f] using hF
  have hfΩ : ∀ᶠ p in 𝓝 ((a, 0) : E n × ℝ), f p ∈ Ω :=
    (hFc.continuousOn.continuousAt (hU.mem_nhds haU)).preimage_mem_nhds (by
      rw [hfa]
      exact hΩ.mem_nhds haΩ)
  obtain ⟨B, hB, I, hI, hBI⟩ := mem_nhds_prod_iff.1
    (inter_mem (hU.mem_nhds haU) (hfΩ.and hFder))
  obtain ⟨δ, hδ, hδI⟩ := Metric.mem_nhds_iff.1 hI
  have hδ' : Ioo (-δ) δ ⊆ I := by
    simpa [Real.ball_eq_Ioo] using hδI
  have hpair {z : E n} {b : ℝ} (hz : z ∈ B) (hb : b ∈ Ioo (-δ) δ) :
      (z, b) ∈ U ∧ F z b ∈ Ω ∧ HasDerivAt (F z) (v (F z b)) b :=
    hBI ⟨hz, hδ' hb⟩
  let input : E n → E n × ℝ := fun y => (faceProjection k y, y k)
  let Ψ : E n → E n := f ∘ input
  have hinput : ContDiff ℝ ∞ input := by
    have hp := (EuclideanSpace.proj k : E n →L[ℝ] ℝ).contDiff (n := ∞)
    exact (contDiff_id.sub (hp.smul contDiff_const)).prodMk hp
  have he₁ : ∀ᶠ y in 𝓝 a, faceProjection k y ∈ B :=
    (hinput.continuous.continuousAt.fst).preimage_mem_nhds (by
      change B ∈ 𝓝 (faceProjection k a)
      rwa [faceProjection_face k ha])
  have he₂ : ∀ᶠ y in 𝓝 a, y k ∈ Ioo (-δ) δ :=
    (hinput.continuous.continuousAt.snd).preimage_mem_nhds (by
      change Ioo (-δ) δ ∈ 𝓝 (a k)
      rw [ha]
      exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩)
  refine ⟨Ψ, fun y hy => ?_, ?_⟩
  · change F (faceProjection k y) (y k) = y
    rw [faceProjection_face k hy, hy, hF₀]
  · filter_upwards [he₁, he₂] with y hB' hI'
    have hdata := hpair hB' hI'
    have hΨ : ContDiffAt ℝ ∞ Ψ y :=
      (hFc.contDiffAt (hU.mem_nhds hdata.1)).comp y hinput.contDiffAt
    refine ⟨hΨ, hdata.2.1, ?_, ?_, ?_⟩
    · have hcurve : HasDerivAt (fun s : ℝ => y + s • (axis k : E n)) (axis k) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis k : E n)).const_add y
      have hΨD : HasFDerivAt Ψ (fderiv ℝ Ψ y) (y + (0 : ℝ) • axis k) := by
        simpa using (hΨ.differentiableAt (by simp)).hasFDerivAt
      have hchain := hΨD.comp_hasDerivAt 0 hcurve
      have hcurveEq : (Ψ ∘ fun s : ℝ => y + s • (axis k : E n)) =
          fun s => F (faceProjection k y) (y k + s) := by
        funext s
        change F (faceProjection k (y + s • axis k)) ((y + s • axis k) k) = _
        rw [faceProjection_slide]
        simp [axis]
      have hspeed := hdata.2.2.scomp_of_eq 0
        ((hasDerivAt_id (0 : ℝ)).const_add (y k)) (by simp)
      rw [hcurveEq] at hchain
      exact hchain.unique (by simpa [Function.comp_def, Ψ, f, input] using hspeed)
    · let T : ℝ → ℝ := fun s => t (F (faceProjection k y) s)
      have hunit (s : ℝ) (hs : s ∈ Ioo (-δ) δ) : HasDerivAt T 1 s := by
        have hs' := hpair hB' hs
        have hd := (ht.contDiffAt (hΩ.mem_nhds hs'.2.1)).differentiableAt (by simp)
        have hchain := hd.hasFDerivAt.comp_hasDerivAt s hs'.2.2
        simpa only [hvt _ hs'.2.1, Function.comp_def, T] using hchain
      have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
      have h0T : T 0 = id 0 := by
        have hface := (hpair hB' h0δ).2.1
        rw [hF₀] at hface
        simpa [T, hF₀] using htface _ hface (faceProjection_coord k y)
      have hEq := isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-δ) δ).isPreconnected
        (fun s hs => (hunit s hs).differentiableAt.differentiableWithinAt)
        differentiable_id.differentiableOn
        (fun s hs => (hunit s hs).deriv.trans (hasDerivAt_id s).deriv.symm) h0δ h0T
      exact hEq hI'
    · let R : ℝ → ℝ := fun s => F (faceProjection k y) s k
      have hr (s : ℝ) (hs : s ∈ Ioo (-δ) δ) :
          HasDerivAt R (v (F (faceProjection k y) s) k) s :=
        (EuclideanSpace.proj k : E n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hpair hB' hs).2.2
      have hmono := strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ)
        (fun s hs => (hr s hs).continuousAt.continuousWithinAt) (fun s hs => by
          have hs' := interior_subset hs
          rw [(hr s hs').deriv]
          exact hvpos _ (hpair hB' hs').2.1)
      have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
      have hR0 : R 0 = 0 := by simp [R, hF₀, faceProjection_coord]
      constructor <;> intro he
      · have h := hmono h0δ hI' he
        rwa [hR0] at h
      · have h := hmono hI' h0δ he
        rwa [hR0] at h

/-- The defining flow gives local coordinates preserving the half-space. The last identity
expresses that the differential of the defining function vanishes in every tangent direction
to a coordinate slice. -/
theorem exists_defining_flow_chart {k : Fin n} {a : E n} (ha : a k = 0)
    {Ω : Set (E n)} (hΩ : IsOpen Ω) (haΩ : a ∈ Ω)
    {t : E n → ℝ} (ht : ContDiffOn ℝ ∞ t Ω)
    (htface : ∀ x ∈ Ω, x k = 0 → t x = 0)
    {v : E n → E n} (hv : ContDiffOn ℝ ∞ v Ω)
    (hvt : ∀ x ∈ Ω, fderiv ℝ t x (v x) = 1)
    (hvpos : ∀ x ∈ Ω, 0 < v x k) :
    ∃ (r : ℝ) (Ψ Φ : E n → E n), 0 < r ∧
      ContDiffOn ℝ ∞ Ψ (ball a r) ∧ IsOpen (Ψ '' ball a r) ∧
      ContDiffOn ℝ ∞ Φ (Ψ '' ball a r) ∧
      (∀ y ∈ ball a r, Φ (Ψ y) = y) ∧ Ψ '' ball a r ⊆ Ω ∧
      (∀ y, y k = 0 → Ψ y = y) ∧
      ∀ y ∈ ball a r, t (Ψ y) = y k ∧ fderiv ℝ Ψ y (axis k) = v (Ψ y) ∧
        (0 < y k → 0 < Ψ y k) ∧ (y k < 0 → Ψ y k < 0) ∧
        ∀ u, fderiv ℝ t (Ψ y) (fderiv ℝ Ψ y u) = u k := by
  obtain ⟨Ψ, hface, hgood⟩ := exists_defining_flow_map ha hΩ haΩ ht htface hv hvt hvpos
  have h0 := hgood.self_of_nhds
  have hΨa : Ψ a = a := hface a ha
  have hfaceD (u : E n) (hu : u k = 0) : fderiv ℝ Ψ a u = u := by
    have hl : HasDerivAt (fun s : ℝ => a + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add a
    have hΨD : HasFDerivAt Ψ (fderiv ℝ Ψ a) (a + (0 : ℝ) • u) := by
      simpa using (h0.1.differentiableAt (by simp)).hasFDerivAt
    have h := hΨD.comp_hasDerivAt 0 hl
    have hEq : (Ψ ∘ fun s : ℝ => a + s • u) = fun s : ℝ => a + s • u := by
      funext s
      exact hface _ (by simp [ha, hu])
    rw [hEq] at h
    exact h.unique hl
  have hsplit (u : E n) : fderiv ℝ Ψ a u = (u - u k • axis k) + u k • v a := by
    have he : u = (u - u k • axis k) + u k • axis k := by abel
    conv_lhs => rw [he]
    rw [map_add, map_smul, hfaceD (u - u k • axis k) (faceProjection_coord k u), h0.2.2.1, hΨa]
  have hinj : Function.Injective (fderiv ℝ Ψ a) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have he := congrArg (fun z : E n => z k) hu
    have h0' : (u - u k • axis k : E n) k = 0 := faceProjection_coord k u
    simp only [hsplit, PiLp.add_apply, h0', zero_add, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at he
    have hk := (mul_eq_zero.mp he).resolve_right (hvpos a haΩ).ne'
    rwa [hfaceD u hk] at hu
  let L : E n ≃L[ℝ] E n :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ Ψ a : E n →ₗ[ℝ] E n) hinj).toContinuousLinearEquiv
  have hL : (L : E n →L[ℝ] E n) = fderiv ℝ Ψ a := by ext u; rfl
  have hD : HasFDerivAt Ψ (L : E n →L[ℝ] E n) a := by
    rw [hL]
    exact (h0.1.differentiableAt (by simp)).hasFDerivAt
  let e := h0.1.toOpenPartialHomeomorph Ψ hD (by simp)
  have he : (e : E n → E n) = Ψ := rfl
  have hsrc : a ∈ e.source := h0.1.mem_toOpenPartialHomeomorph_source hD (by simp)
  have hfdc : ContinuousAt (fderiv ℝ Ψ) a :=
    (h0.1.fderiv_right (m := 1) (by simp)).continuousAt
  have hinv : ∀ᶠ y in 𝓝 a,
      fderiv ℝ Ψ y ∈ range ((↑) : (E n ≃L[ℝ] E n) → (E n →L[ℝ] E n)) :=
    hfdc.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨L, hL⟩)
  have hsrc' : ∀ᶠ y in 𝓝 a, y ∈ e.source := e.open_source.mem_nhds hsrc
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hgood.and (hinv.and hsrc'))
  refine ⟨r, Ψ, e.symm, hr, fun y hy => (hb y hy).1.1.contDiffWithinAt, ?_, ?_, ?_, ?_, hface, ?_⟩
  · rw [← he]
    exact e.isOpen_image_of_subset_source isOpen_ball (fun y hy => (hb y hy).2.2)
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨hdata, ⟨L', hL'⟩, hsy⟩ := hb y hy
    have hzt : Ψ y ∈ e.target := by rw [← he]; exact e.map_source hsy
    have hleft : e.symm (Ψ y) = y := by rw [← he]; exact e.left_inv hsy
    refine (e.contDiffAt_symm (f₀' := L') hzt ?_ ?_).contDiffWithinAt
    · rw [hleft, he, hL']
      exact (hdata.1.differentiableAt (by simp)).hasFDerivAt
    · rw [hleft, he]
      exact hdata.1
  · intro y hy
    rw [← he]
    exact e.left_inv (hb y hy).2.2
  · rintro z ⟨y, hy, rfl⟩
    exact (hb y hy).1.2.1
  · intro y hy
    obtain ⟨hΨ, hmem, hspeed, hheight, hpos, hneg⟩ := (hb y hy).1
    refine ⟨hheight, hspeed, hpos, hneg, fun u => ?_⟩
    have heq : t ∘ Ψ =ᶠ[𝓝 y] (EuclideanSpace.proj k : E n →L[ℝ] ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with q hq
      exact (hb q hq).1.2.2.2.1
    have htD := ((ht.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    have hΨD := (hΨ.differentiableAt (by simp)).hasFDerivAt
    have h := (htD.comp y hΨD).congr_of_eventuallyEq heq.symm
    exact congrArg (fun d : E n →L[ℝ] ℝ => d u)
      (h.unique (EuclideanSpace.proj k : E n →L[ℝ] ℝ).hasFDerivAt)

end LocalCalderon.Global.T12
