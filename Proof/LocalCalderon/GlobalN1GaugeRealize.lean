module

public import Proof.LocalCalderon.GlobalN10GaugePatch
public import Proof.LocalCalderon.GlobalN10ConformalLaplace
import Proof.LocalCalderon.GlobalN10BoundaryWeights
import Proof.LocalCalderon.GlobalT6
import Proof.LocalCalderon.H10Space
import Proof.LocalCalderon.TransportBridge
import Proof.LocalCalderon.GlobalN2FieldGlue
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Mathlib

/-! # Smooth gauge changes on the original manifold -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Filter Bundle
open LocalCalderon.Global LocalCalderon.Global.N10
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

def conformalGaugeMetric (g : Metric (m + 1) M) {c : M → ℝ}
    (hc : ContMDiff J Rr ∞ c) (hpos : ∀ x, 0 < c x) : Metric (m + 1) M :=
  g.rescale (fun x => c x ^ (4 / (((m + 1 : ℕ) : ℝ) - 2)))
    (contMDiff_rpow_weight hc hpos _) (fun x => Real.rpow_pos_of_pos (hpos x) _)

def magneticGaugeForm (A : Form (m + 1) M) (κ : M → ℂ) : Form (m + 1) M :=
  fun x => A x - (Complex.I * (κ x)⁻¹) • dform κ x

def electricGaugePotential (g : Metric (m + 1) M) (q : M → ℂ) (c : M → ℝ) : M → ℂ :=
  fun x => ((c x ^ (-(((m + 1 : ℕ) : ℝ) + 2) / (((m + 1 : ℕ) : ℝ) - 2)) : ℝ) : ℂ) *
    (-(laplace g c x : ℂ) + q x * c x)

theorem contMDiff_laplace_weight (g : Metric (m + 1) M) {c : M → ℝ} (hc : ContMDiff J Rr ∞ c) :
    ContMDiff J Rr ∞ (laplace g c) := by
  rw [funext (laplace_eq_T6 g hc)]
  let := g.rb
  have := g.isContinuousRiemannianBundle
  have := g.isContMDiffRiemannianBundle_one
  have := g.isContMDiffRiemannianBundle
  change ContMDiff J Rr ∞ (TauCeti.Manifold.laplaceBeltrami J c)
  refine TauCeti.Manifold.contMDiff_laplaceBeltrami (m := ∞) (k := ∞) (by simp) (by simp) ?_
  exact hc.of_le (by simp)

theorem smoothForm_magneticGaugeForm {A : Form (m + 1) M} (hA : SmoothForm A)
    {κ : M → ℂ} (hκ : ContMDiff J Cc ∞ κ) (hk : ∀ x, κ x ≠ 0) :
    SmoothForm (magneticGaugeForm A κ) := by
  intro p i
  let e := extChartAt J p
  have hκinv := contMDiff_inv_C hκ hk
  have hs : ContDiffOn ℝ ∞ (fun z => (κ (e.symm z))⁻¹) e.target :=
    contDiffOn_comp_symm hκinv p
  change ContDiffOn ℝ ∞ (fun z => A (e.symm z) (frame p z i) -
    (Complex.I * (κ (e.symm z))⁻¹) * dhk κ p i z) e.target
  exact (hA p i).sub ((contDiffOn_const.mul hs).mul (contDiffOn_dhk hκ p i))


theorem contMDiff_electricGaugePotential (g : Metric (m + 1) M)
    {q : M → ℂ} {c : M → ℝ} (hq : ContMDiff J Cc ∞ q)
    (hc : ContMDiff J Rr ∞ c) (hp : ∀ x, 0 < c x) :
    ContMDiff J Cc ∞ (electricGaugePotential g q c) := by
  refine contMDiff_mul_C (contMDiff_ofReal_C (contMDiff_rpow_weight hc hp _)) ?_
  exact (contMDiff_ofReal_C (contMDiff_laplace_weight g hc)).neg.add
    (contMDiff_mul_C hq (contMDiff_ofReal_C hc))

theorem gaugeAt_realize_id (g : Metric (m + 1) M) (A : Form (m + 1) M) (q : M → ℂ)
    {c : M → ℝ} (hc : ContMDiff J Rr ∞ c) (hp : ∀ x, 0 < c x) (κ : M → ℂ) (x : M) :
    GaugeAt g (conformalGaugeMetric g hc hp) A (magneticGaugeForm A κ) q (electricGaugePotential g q c)
      id c κ x := by
  have hid : mfderiv J J (id : M → M) x = ContinuousLinearMap.id ℝ (TangentSpace J x) :=
    (hasMFDerivAt_id (I := J) x).mfderiv
  refine ⟨fun v w => ?_, fun v => ?_, rfl⟩
  · rw [hid]
    exact Bundle.ContMDiffRiemannianMetric.rescale_inner _ _ _ _ _ _ _
  · rw [hid]
    rfl

theorem gauges_realize_id (g : Metric (m + 1) M) (A : Form (m + 1) M) (q : M → ℂ)
    {Γ : Set M} (hΓ : Patch (m + 1) Γ)
    {c : M → ℝ} {κ : M → ℂ} (hc : ContMDiff J Rr ∞ c) (hκ : ContMDiff J Cc ∞ κ)
    (hp : ∀ x, 0 < c x) (hk : ∀ x, κ x ≠ 0)
    (hcΓ : EqOn c 1 Γ) (hκΓ : EqOn κ 1 Γ) (hcN : ∀ x ∈ Γ, mfderiv J Rr c x = 0) :
    Gauges g (conformalGaugeMetric g hc hp) Γ id A (magneticGaugeForm A κ)
      q (electricGaugePotential g q c) :=
  ⟨Diffeomorph.refl J M ∞, c, κ, fun _ _ => rfl, hc, hκ, fun x => ⟨hp x, hk x⟩, hcΓ, hκΓ,
    fun x hx => flux_eq_zero_of_normalDerivative g c ⟨x, hΓ.2.1 hx⟩
      (normalDerivative_eq_zero_of_mfderiv g c ⟨x, hΓ.2.1 hx⟩ (hcN x hx)),
    gaugeAt_realize_id g A q hc hp κ⟩

theorem gauges_magnetic_id (g : Metric (m + 1) M) (A : Form (m + 1) M) (q : M → ℂ)
    {Γ : Set M} (hΓ : Patch (m + 1) Γ) {κ : M → ℂ}
    (hκ : ContMDiff J Cc ∞ κ) (hk : ∀ x, κ x ≠ 0) (hκΓ : EqOn κ 1 Γ) :
    Gauges g g Γ id A (magneticGaugeForm A κ) q q := by
  have hc : ContMDiff J Rr ∞ (1 : M → ℝ) := contMDiff_const
  have hD (x : M) : mfderiv J Rr (1 : M → ℝ) x = 0 := mfderiv_const
  refine ⟨Diffeomorph.refl J M ∞, 1, κ, fun _ _ => rfl, hc, hκ, ?_, fun _ _ => rfl,
    hκΓ, ?_, fun x => ?_⟩
  · exact fun x => ⟨one_pos, hk x⟩
  · intro x hx
    exact flux_eq_zero_of_normalDerivative g 1 ⟨x, hΓ.2.1 hx⟩
      (normalDerivative_eq_zero_of_mfderiv g 1 ⟨x, hΓ.2.1 hx⟩ (hD x))
  · have hid : mfderiv J J (id : M → M) x = ContinuousLinearMap.id ℝ (TangentSpace J x) :=
      (hasMFDerivAt_id (I := J) x).mfderiv
    have hzero : laplace g 1 x = 0 := by
      rw [laplace_eq_T6 g hc]
      let := g.rb
      have := g.isContinuousRiemannianBundle
      have := g.isContMDiffRiemannianBundle_one
      exact TauCeti.Manifold.laplaceBeltrami_const J 1 x
    change GaugeAt g g A (magneticGaugeForm A κ) q q id 1 κ x
    refine ⟨fun v w => ?_, fun v => ?_, ?_⟩
    · rw [hid]
      simp
    · rw [hid]
      rfl
    · simp [hzero]

section Cutoff

variable {O : Set M}

theorem contMDiff_cutoff_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : M → ℝ} {u : M → V} (hO : IsOpen O) (hχ : ContMDiff J Rr ∞ χ)
    (hs : tsupport χ ⊆ O) (hu : ContMDiffOn J 𝓘(ℝ, V) ∞ u O) :
    ContMDiff J 𝓘(ℝ, V) ∞ (fun x => χ x • u x) := by
  intro x
  by_cases hx : x ∈ O
  · exact (hχ x).smul (hu.contMDiffAt (hO.mem_nhds hx))
  · have hχ₀ : χ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds (show x ∉ tsupport χ from
        fun h => hx (hs h))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have he : (fun y => χ y • u y) =ᶠ[𝓝 x] fun _ => (0 : V) := by
      filter_upwards [hχ₀] with y hy
      simp [hy]
    exact contMDiffAt_const.congr_of_eventuallyEq he

theorem mfderiv_cutoff_real_zero {χ u : M → ℝ} (hO : IsOpen O)
    (hχ : ContMDiff J Rr ∞ χ) (hs : tsupport χ ⊆ O) (hu : ContMDiffOn J Rr ∞ u O)
    {x : M} (h0 : x ∈ O → u x = 0 ∧ mfderiv J Rr u x = 0) :
    mfderiv J Rr (fun y => 1 + χ y * u y) x = 0 := by
  by_cases hx : x ∈ O
  · have hcx := hχ.mdifferentiableAt (x := x) (by simp)
    have hux := (hu.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
    have hsmooth := ((hχ x).mul (hu.contMDiffAt (hO.mem_nhds hx))).mdifferentiableAt (by simp)
    have hconst : MDifferentiableAt J Rr (fun _ : M => (1 : ℝ)) x := mdifferentiableAt_const
    change mfderiv J Rr ((fun _ : M => (1 : ℝ)) + (χ * u)) x = 0
    rw [mfderiv_add hconst hsmooth, mfderiv_const, zero_add]
    have h := TauCeti.mvfderiv_smul_algebra (F := ℝ) (𝕜' := ℝ) (a := χ) (g := u) hcx hux
    have hur : mvfderiv J u x = 0 := (h0 hx).2
    rw [hur, (h0 hx).1, smul_zero, ContinuousLinearMap.smulRight_zero, add_zero] at h
    exact h
  · have hχ₀ : (fun y => 1 + χ y * u y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds (show x ∉ tsupport χ from
        fun h => hx (hs h))] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    rw [hχ₀.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]

variable [T2Space M] [CompactSpace M]

/-- Local normalized weights extend through a smooth cutoff while retaining
their actual values near the chosen compact set. The magnetic factor is the
exponential of a local logarithm with zero boundary value. -/
theorem exists_global_normalizing_weights {K Γ : Set M} (hK : IsCompact K) (hKO : K ⊆ O)
    (hO : IsOpen O) {u : M → ℝ} {ℓ : M → ℂ}
    (hu : ContMDiffOn J Rr ∞ u O) (hℓ : ContMDiffOn J Cc ∞ ℓ O)
    (hpos : ∀ x ∈ O, 0 < 1 + u x)
    (h0 : ∀ x ∈ Γ ∩ O, u x = 0 ∧ mfderiv J Rr u x = 0 ∧ ℓ x = 0) :
    ∃ c : M → ℝ, ∃ κ : M → ℂ, ContMDiff J Rr ∞ c ∧ ContMDiff J Cc ∞ κ ∧
      (∀ x, 0 < c x) ∧ (∀ x, κ x ≠ 0) ∧ EqOn c 1 Γ ∧ EqOn κ 1 Γ ∧
      (∀ x ∈ Γ, mfderiv J Rr c x = 0) ∧
      (c =ᶠ[𝓝ˢ K] fun x => 1 + u x) ∧ (κ =ᶠ[𝓝ˢ K] fun x => Complex.exp (ℓ x)) := by
  obtain ⟨χ, hχ, hχK, _, hχO, hχI⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset J hO hKO
  let c : M → ℝ := fun x => 1 + χ x * u x
  let κ : M → ℂ := fun x => Complex.exp (χ x • ℓ x)
  have hc : ContMDiff J Rr ∞ c := contMDiff_const.add (contMDiff_cutoff_smul hO hχ hχO hu)
  have hexp : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
  have hκ : ContMDiff J Cc ∞ κ :=
    (hexp.restrict_scalars ℝ).contMDiff.comp (contMDiff_cutoff_smul hO hχ hχO hℓ)
  have hx0 (x : M) (hx : x ∉ O) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun he => hx (hχO he))
  refine ⟨c, κ, hc, hκ, ?_, fun x => Complex.exp_ne_zero _, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ O
    · have hm : c x = (1 - χ x) + χ x * (1 + u x) := by dsimp [c]; ring
      have hi := hχI x
      by_cases hz : χ x = 0
      · simp [c, hz]
      · rw [hm]
        exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hi.2)
          (mul_pos (lt_of_le_of_ne hi.1 (Ne.symm hz)) (hpos x hx))
    · simp [c, hx0 x hx]
  · intro x hx
    by_cases ho : x ∈ O
    · simp [c, (h0 x ⟨hx, ho⟩).1]
    · simp [c, hx0 x ho]
  · intro x hx
    by_cases ho : x ∈ O
    · simp [κ, (h0 x ⟨hx, ho⟩).2.2]
    · simp [κ, hx0 x ho]
  · exact fun x hx => mfderiv_cutoff_real_zero hO hχ hχO hu
      (fun ho => ⟨(h0 x ⟨hx, ho⟩).1, (h0 x ⟨hx, ho⟩).2.1⟩)
  · filter_upwards [hχK] with x hx
    simp [c, hx]
  · filter_upwards [hχK] with x hx
    simp [κ, hx]

end Cutoff

end LocalCalderon.GlobalN1
