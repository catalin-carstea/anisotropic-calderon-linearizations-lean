module

public import Proof.LocalCalderon.GlobalT1DivXuH1
import Proof.LocalCalderon.GlobalT1DivXuTrace
import Proof.LocalCalderon.TransportMult
import Mathlib

/-! # T12: vanishing of the normal trace from the defining field component -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Manifold

variable {n : ℕ} [NeZero n]

/-- A relatively open portion of the closed half-space has the same restricted Lebesgue
measure as its Euclidean interior. -/
theorem restrict_relOpen_eq_interior {T : Set (E n)} (hT : RelOpen T) :
    volume.restrict T = (volume : Measure (E n)).restrict (interior T) := by
  obtain ⟨O, hO, rfl⟩ := hT
  rw [interior_inter, hO.interior_eq]
  apply Measure.restrict_congr_set
  have hn := ((𝓡∂ n).convex_range).addHaar_frontier (μ := (volume : Measure (E n)))
  have hn' : ∀ᵐ x ∂(volume : Measure (E n)), x ∉ frontier (range (𝓡∂ n)) := by
    rw [ae_iff]
    simpa using hn
  filter_upwards [hn'] with x hx
  change (x ∈ O ∧ x ∈ range (𝓡∂ n)) ↔
    (x ∈ O ∧ x ∈ interior (range (𝓡∂ n)))
  refine and_congr_right fun _ => ⟨fun h => ?_, fun hi => interior_subset hi⟩
  by_contra hi
  exact hx ⟨subset_closure h, hi⟩

theorem byParts_congr_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {T : Set (E n)} {i : Fin n} {u u' d d' : E n → F}
    (hu : u =ᵐ[volume.restrict T] u') (hd : d =ᵐ[volume.restrict T] d')
    (h : ByParts T i u d) : ByParts T i u' d' := by
  intro φ hφ hc hs
  have h₁ : (∫ x in T, partialD i φ x • u x) = ∫ x in T, partialD i φ x • u' x :=
    integral_congr_ae (hu.mono fun x hx => congrArg (partialD i φ x • ·) hx)
  have h₂ : (∫ x in T, φ x • d x) = ∫ x in T, φ x • d' x :=
    integral_congr_ae (hd.mono fun x hx => congrArg (φ x • ·) hx)
  rw [← h₁, ← h₂]
  exact h φ hφ hc hs

omit [NeZero n] in
theorem localL2_re {T : Set (E n)} {u : E n → ℂ} (hu : LocalL2 T u) :
    LocalL2 T (fun y => (u y).re) :=
  fun K hK hKc => Complex.reCLM.comp_memLp' (hu K hK hKc)

omit [NeZero n] in
theorem weakPartial_re {T : Set (E n)} {u d : E n → ℂ} {i : Fin n}
    (h : WeakPartial T i u d) : WeakPartial T i (fun y => (u y).re) (fun y => (d y).re) :=
  ⟨localL2_re h.1, h.2.clm_comp Complex.reCLM⟩

theorem byParts_re {T : Set (E n)} (hT : RelOpen T) {u d : E n → ℂ} {i : Fin n}
    (hu : LocalL2 T u) (hd : LocalL2 T d) (h : ByParts T i u d) :
    ByParts T i (fun y => (u y).re) (fun y => (d y).re) := by
  intro φ hφ hc hs
  obtain ⟨hcD, hcC, hcS⟩ := partialD_data hφ hc i
  have huI : IntegrableOn (fun y => partialD i φ y • u y) T :=
    integrableOn_smul_of_localL2 hT hcD hcC (fun y hy => hs ⟨hcS hy.1, hy.2⟩) hu
  have hdI : IntegrableOn (fun y => φ y • d y) T :=
    integrableOn_smul_of_localL2 hT hφ.continuous hc hs hd
  have hf := congrArg Complex.reCLM (h φ hφ hc hs)
  rw [map_neg, ← Complex.reCLM.integral_comp_comm huI, ← Complex.reCLM.integral_comp_comm hdI] at hf
  simpa [Function.comp_def, map_smul, Complex.reCLM_apply] using hf

private theorem normal_trace_weighted_term {T : Set (E n)} (hT : RelOpen T)
    {f u d : E n → ℝ} (hf : ContDiffOn ℝ ∞ f T)
    (hf₀ : ∀ y ∈ T, y 0 = 0 → f y = 0)
    (hu : LocalL2 T u) (hd : WeakPartial T 0 u d) :
    ByParts T 0 (fun y => f y * u y)
      (fun y => f y * d y + fderivWithin ℝ f (range (𝓡∂ n)) y (axis 0) * u y) := by
  have hm := T1Div.weakPartial_mul_real hT hf hu hd
  have hfu : LocalL2 T (fun y => f y * u y) :=
    LocalL2.smul_continuousOn hf.continuousOn hu
  refine T1Div.byParts_zero_weighted hT hfu hm.1 hm.2 u hu ?_
  intro K hKT hK
  obtain ⟨L, hL⟩ := T1Div.exists_lip_of_vanish_face hT hf hf₀ hK hKT
  refine ⟨L, fun y hy => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hL y hy) (norm_nonneg _)

private theorem byParts_neg_real {T : Set (E n)} {u d : E n → ℝ} {i : Fin n}
    (h : ByParts T i u d) : ByParts T i (fun y => -u y) (fun y => -d y) := by
  intro φ hφ hc hs
  simp only [smul_neg, integral_neg]
  rw [h φ hφ hc hs]

/-- Once the weak field has its full first jet through the face, zero trace of its action on a
defining function forces zero trace of the normal component in the preferred chart. -/
theorem byParts_normal_of_defining_action {T : Set (E n)} (hT : RelOpen T)
    {V : Fin n → E n → ℝ} {D : Fin n → Fin n → E n → ℝ}
    (hV : ∀ i, LocalL2 T (V i)) (hD : ∀ i a, WeakPartial T i (V a) (D i a))
    {c : Fin n → E n → ℝ} (hc : ∀ i, ContDiffOn ℝ ∞ (c i) T)
    (hc₀ : ∀ y ∈ T, c 0 y ≠ 0)
    (hface : ∀ i ≠ 0, ∀ y ∈ T, y 0 = 0 → c i y = 0)
    {w dw : E n → ℝ} (hw : LocalL2 T w) (hdw : LocalL2 T dw)
    (heq : EqOn w (fun y => ∑ i, c i y * V i y) T) (hwb : ByParts T 0 w dw) :
    ByParts T 0 (V 0) (D 0 0) := by
  let b : E n → ℝ := fun y => (c 0 y)⁻¹
  have hb : ContDiffOn ℝ ∞ b T := (hc 0).inv hc₀
  let s := Finset.univ.erase (0 : Fin n)
  let a (i : Fin n) : E n → ℝ := fun y => b y * c i y
  let q (i : Fin n) : E n → ℝ := fun y => a i y * V i y
  let dq (i : Fin n) : E n → ℝ :=
    fun y => a i y * D 0 i y + fderivWithin ℝ (a i) (range (𝓡∂ n)) y (axis 0) * V i y
  have ha (i : Fin n) : ContDiffOn ℝ ∞ (a i) T := hb.mul (hc i)
  have hq (i : Fin n) : LocalL2 T (q i) := LocalL2.smul_continuousOn (ha i).continuousOn (hV i)
  have hdq (i : Fin n) : LocalL2 T (dq i) := (T1Div.weakPartial_mul_real hT (ha i) (hV i) (hD 0 i)).1
  have hqTrace (i : Fin n) (hi : i ∈ s) : ByParts T 0 (q i) (dq i) :=
    normal_trace_weighted_term hT (ha i)
      (fun y hy h₀ => by simp [a, hface i (Finset.ne_of_mem_erase hi) y hy h₀]) (hV i) (hD 0 i)
  have hSum := T1Div.byParts_finsetSum hT s (fun i _ => hq i) (fun i _ => hdq i) hqTrace
  let Bw : E n → ℝ := fun y => b y * w y
  let BD : E n → ℝ := fun y => b y * dw y + fderivWithin ℝ b (range (𝓡∂ n)) y (axis 0) * w y
  have hBw : LocalL2 T Bw := LocalL2.smul_continuousOn hb.continuousOn hw
  have hBD : LocalL2 T BD := (LocalL2.smul_continuousOn hb.continuousOn hdw).add
    (LocalL2.smul_continuousOn (contDiffOn_dpart_real hT hb 0).continuousOn hw)
  have hBwTrace : ByParts T 0 Bw BD := by
    simpa only [smul_eq_mul] using byParts_mul_real hT hb hw hdw hwb
  let Z : E n → ℝ := fun y => Bw y + -(∑ i ∈ s, q i y)
  let DZ : E n → ℝ := fun y => BD y + -(∑ i ∈ s, dq i y)
  have hnq : LocalL2 T (fun y => -(∑ i ∈ s, q i y)) := fun K hK hKc => by
    convert ((LocalL2.sum s fun i _ => hq i) K hK hKc).neg using 1
  have hndq : LocalL2 T (fun y => -(∑ i ∈ s, dq i y)) := fun K hK hKc => by
    convert ((LocalL2.sum s fun i _ => hdq i) K hK hKc).neg using 1
  have hZ : LocalL2 T Z := hBw.add hnq
  have hDZ : LocalL2 T DZ := hBD.add hndq
  have hZb : ByParts T 0 Z DZ :=
    byParts_add hT hBw hnq hBD hndq hBwTrace (byParts_neg_real hSum)
  have hZeq : EqOn Z (V 0) T := by
    intro y hy
    change b y * w y + -(∑ i ∈ s, b y * c i y * V i y) = V 0 y
    rw [heq hy]
    change b y * (∑ i, c i y * V i y) + -(∑ i ∈ s, b y * c i y * V i y) = V 0 y
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin n)), mul_add]
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [show b y * c 0 y = 1 from inv_mul_cancel₀ (hc₀ y hy), one_mul]
    ring
  have hZweak := weakPartial_of_byParts hT hZ hDZ hZb
  have hZv := (hZweak.2.congr_ae ((ae_restrict_mem isOpen_interior.measurableSet).mono
    fun y hy => hZeq (interior_subset hy))).ae_eq (hD 0 0).2
  have hZv' : DZ =ᵐ[volume.restrict T] D 0 0 := by
    rwa [restrict_relOpen_eq_interior hT]
  exact byParts_congr_ae ((ae_restrict_mem hT.measurableSet).mono fun _ hy => hZeq hy) hZv' hZb

end LocalCalderon.Global.T12
