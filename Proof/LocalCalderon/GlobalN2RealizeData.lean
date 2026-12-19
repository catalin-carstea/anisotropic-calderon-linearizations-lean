module

public import Proof.LocalCalderon.GlobalN2SignedData
import Mathlib

/-! # N2: smooth enlarged data with a common restriction to the attached caps -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N2

open Set Cap
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
  {M N : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Cc" => 𝓘(ℝ, ℂ)

variable {Γ : Set M} {Δ : Set N} {p : M} {Θ : M → N} {O : Set M}
variable (D : CommonProductCharts (n := n) Γ Δ p Θ O)
variable {z₀ : Zt n} (P : PairedCaps D.D₁ D.D₂ Γ Δ z₀)

structure CommonData (g₁ : Metric n M) (g₂ : Metric n N) (A₁ : Form n M) (A₂ : Form n N)
    (q₁ : M → ℂ) (q₂ : N → ℂ) where
  metric₁ : Metric n M
  metric₂ : Metric n N
  form₁ : Form n M
  form₂ : Form n N
  potential₁ : M → ℂ
  potential₂ : N → ℂ
  metric_ext₁ : CapMetric P.left.cap g₁ metric₁
  metric_ext₂ : CapMetric P.right.cap g₂ metric₂
  form_ext₁ : CapForm P.left.cap A₁ form₁
  form_ext₂ : CapForm P.right.cap A₂ form₂
  pot_ext₁ : ∀ x, potential₁ (P.left.cap.emb x) = q₁ x
  pot_ext₂ : ∀ y, potential₂ (P.right.cap.emb y) = q₂ y
  form_smooth₁ : SmoothForm form₁
  form_smooth₂ : SmoothForm form₂
  pot_smooth₁ : ContMDiff J Cc ∞ potential₁
  pot_smooth₂ : ContMDiff J Cc ∞ potential₂
  metric_match : ∀ x ∈ P.left.cap.E, ∀ v w : TangentSpace J x,
    metric₂.inner (capMap D x) (mfderiv J J (capMap D) x v) (mfderiv J J (capMap D) x w) =
      metric₁.inner x v w
  form_match : ∀ x ∈ P.left.cap.E, ∀ v : TangentSpace J x,
    form₂ (capMap D x) (mfderiv J J (capMap D) x v) = form₁ x v
  pot_match : ∀ x ∈ P.left.cap.E, potential₂ (capMap D x) = potential₁ x

theorem exists_common_data (hO : IsOpen O) (hΘ : ContMDiffOn J J ∞ Θ O)
    {g₁ : Metric n M} {g₂ : Metric n N} {A₁ : Form n M} {A₂ : Form n N}
    (hA₁ : SmoothForm A₁) (hA₂ : SmoothForm A₂)
    {q₁ : M → ℂ} {q₂ : N → ℂ} (hq₁ : ContMDiff J Cc ∞ q₁) (hq₂ : ContMDiff J Cc ∞ q₂)
    (F : SignedData p Θ (coeffDomain D.D₁) g₁ g₂ A₁ A₂ q₁ q₂) :
    Nonempty (CommonData D P g₁ g₂ A₁ A₂ q₁ q₂) := by
  let U₁ := D.D₁.coord.source
  let U₂ := D.D₂.coord.source
  let R₁ := signedRead D.D₁ P.push
  let R₂ := signedRead D.D₂ P.push
  let K₁ := closure P.left.cap.E
  let K₂ := closure P.right.cap.E
  have hK₁ : IsCompact K₁ := isClosed_closure.isCompact
  have hK₂ : IsCompact K₂ := isClosed_closure.isCompact
  have hR₁ := signedRead_smooth D.D₁ P.smooth_inv
  have hR₂ := signedRead_smooth D.D₂ P.smooth_inv
  have hDom : coeffDomain D.D₁ = coeffDomain D.D₂ := by
    unfold coeffDomain
    rw [D.ambient_eq]
  have hm₁ : MapsTo R₁ U₁ (coeffDomain D.D₁) :=
    fun _ hx => signedRead_mem D.D₁ P.box_sub₁ P.push_fixed hx
  have hm₂ : MapsTo R₂ U₂ (coeffDomain D.D₁) :=
    fun _ hx => hDom.symm ▸ signedRead_mem D.D₂ P.box_sub₂ P.push_fixed hx
  have push₁ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (Pb : PullOp n W)
      (s : M → W) {β : E n → W}
      (hβ : EqOn β (fieldRep Pb s p) (coeffDomain D.D₁ ∩ range J)) :
      ∀ x, P.left.cap.emb x ∈ U₁ →
        Pb.P (mfderiv J J P.left.cap.emb x) (pullField Pb β R₁ (P.left.cap.emb x)) = s x := by
    intro x hx
    refine signed_pull_emb Pb P.left P.smooth_inv (s := s) (β := β) ?_ hx
    intro y hy
    rw [hβ (nativeRead_mem D.D₁ hy)]
    exact read_native_left D Pb s hy
  have push₂ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (Pb : PullOp n W)
      (s : N → W) {β : E n → W}
      (hβ : EqOn β (fieldRep Pb (manifoldPull Pb s Θ) p) (coeffDomain D.D₁ ∩ range J)) :
      ∀ y, P.right.cap.emb y ∈ U₂ →
        Pb.P (mfderiv J J P.right.cap.emb y) (pullField Pb β R₂ (P.right.cap.emb y)) = s y := by
    intro y hy
    refine signed_pull_emb Pb P.right P.smooth_inv (s := s) (β := β) ?_ hy
    intro x hx
    have hm : nativeRead D.D₂ x ∈ coeffDomain D.D₁ ∩ range J :=
      hDom.symm ▸ nativeRead_mem D.D₂ hx
    rw [hβ hm]
    exact read_native_right D Pb s hO hΘ hx
  obtain ⟨g₁', hg₁, hg₁L⟩ := exists_capMetric_prescribed P.left.cap g₁ D.D₁.open_source hK₁
    P.left.closure_sub (smoothOn_pullField_on (bilinPull n) F.metric.smooth_left D.D₁.open_source hR₁ hm₁)
    (fun x hx v w => F.symm_left _ (hm₁ hx) _ _) (fun x hx v hv =>
      F.pos_left _ (hm₁ hx) _ (fun he => hv (signedRead_deriv_injective D.D₁ P.smooth_push P.smooth_inv hx
        (he.trans (map_zero _).symm))))
    (fun x hx v w => congrArg (fun b : BilinE n => b v w)
      (push₁ (bilinPull n) (fun z => g₁.inner z) F.metric.read_left x hx))
  obtain ⟨g₂', hg₂, hg₂L⟩ := exists_capMetric_prescribed P.right.cap g₂ D.D₂.open_source hK₂
    P.right.closure_sub (smoothOn_pullField_on (bilinPull n) F.metric.smooth_right D.D₂.open_source hR₂ hm₂)
    (fun x hx v w => F.symm_right _ (hm₂ hx) _ _) (fun x hx v hv =>
      F.pos_right _ (hm₂ hx) _ (fun he => hv (signedRead_deriv_injective D.D₂ P.smooth_push P.smooth_inv hx
        (he.trans (map_zero _).symm))))
    (fun x hx v w => congrArg (fun b : BilinE n => b v w)
      (push₂ (bilinPull n) (fun z => g₂.inner z) F.metric.read_right x hx))
  obtain ⟨A₁', hAs₁, hAe₁, hAL₁⟩ := exists_capForm_prescribed P.left.cap hA₁ D.D₁.open_source hK₁
    P.left.closure_sub (smoothOn_pullField_on (formPull n) F.magnetic.smooth_left D.D₁.open_source hR₁ hm₁)
    (fun x hx v => congrArg (fun b : E n →L[ℝ] ℂ => b v)
      (push₁ (formPull n) (fun z => A₁ z) F.magnetic.read_left x hx))
  obtain ⟨A₂', hAs₂, hAe₂, hAL₂⟩ := exists_capForm_prescribed P.right.cap hA₂ D.D₂.open_source hK₂
    P.right.closure_sub (smoothOn_pullField_on (formPull n) F.magnetic.smooth_right D.D₂.open_source hR₂ hm₂)
    (fun x hx v => congrArg (fun b : E n →L[ℝ] ℂ => b v)
      (push₂ (formPull n) (fun z => A₂ z) F.magnetic.read_right x hx))
  obtain ⟨q₁', hqs₁, hqe₁, hqL₁⟩ := exists_capPotential_prescribed P.left.cap hq₁ D.D₁.open_source hK₁
    P.left.closure_sub (smoothOn_pullField_on (scalarPull n) F.electric.smooth_left D.D₁.open_source hR₁ hm₁)
    (push₁ (scalarPull n) q₁ F.electric.read_left)
  obtain ⟨q₂', hqs₂, hqe₂, hqL₂⟩ := exists_capPotential_prescribed P.right.cap hq₂ D.D₂.open_source hK₂
    P.right.closure_sub (smoothOn_pullField_on (scalarPull n) F.electric.smooth_right D.D₂.open_source hR₂ hm₂)
    (push₂ (scalarPull n) q₂ F.electric.read_right)
  have hpull {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (Pb : PullOp n W)
      {β₁ β₂ : E n → W} {s₁ : M → W} {s₂ : N → W}
      (hβ : EqOn β₁ β₂ (coeffDomain D.D₁ ∩ (range J)ᶜ))
      (h₁ : EqOn s₁ (pullField Pb β₁ R₁) K₁) (h₂ : EqOn s₂ (pullField Pb β₂ R₂) K₂)
      (x : M) (hx : x ∈ P.left.cap.E) :
      Pb.P (mfderiv J J (capMap D) x) (s₂ (capMap D x)) = s₁ x := by
    have hx₂ : capMap D x ∈ P.right.cap.E := capMap_cap D P ▸ mem_image_of_mem _ hx
    rw [h₁ (subset_closure hx), h₂ (subset_closure hx₂)]
    exact signed_pull_agree D P Pb hβ hx
  refine ⟨⟨g₁', g₂', A₁', A₂', q₁', q₂', hg₁, hg₂, hAe₁, hAe₂, hqe₁, hqe₂,
    hAs₁, hAs₂, hqs₁, hqs₂, ?_, ?_, ?_⟩⟩
  · exact fun x hx v w => congrArg (fun b : BilinE n => b v w)
      (hpull (bilinPull n) F.metric.common_exterior hg₁L hg₂L x hx)
  · exact fun x hx v => congrArg (fun b : E n →L[ℝ] ℂ => b v)
      (hpull (formPull n) F.magnetic.common_exterior hAL₁ hAL₂ x hx)
  · exact hpull (scalarPull n) F.electric.common_exterior hqL₁ hqL₂

end LocalCalderon.Global.N2
