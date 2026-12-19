module

public import Proof.LocalCalderon.GlobalN4Density
public import Proof.LocalCalderon.GlobalN4Separation
import Proof.LocalCalderon.UCP
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.GlobalN4Response
import Proof.LocalCalderon.GlobalG11K0Patch
import Proof.LocalCalderon.GlobalG11JetIBP
import Proof.LocalCalderon.GlobalG11Adm
import Proof.LocalCalderon.GlobalT1SplitAux
import Proof.LocalCalderon.GlobalG7Main
import Proof.LocalCalderon.GlobalL1InteriorDual

public section
noncomputable section

namespace LocalCalderon.Global

open Set Filter Function
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace M] [MeasurableSpace N]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Cc" => 𝓘(ℝ, ℂ)

variable {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
  {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
  {S : PreEnlarged n g g' Γ Δ ι A A' q q'}

theorem n6_density_at_of_eqOn {V : Set M} (hV : IsOpen V)
    {Θ Φ : M → N} {a₀ b₀ a b : M → ℂ} (hs : ContMDiffOn J J ∞ Θ V)
    (hdensity : DensityGaugeOn S.g₁ S.A₁ S.q₁ S.g₂ S.A₂ S.q₂ V Θ a₀ b₀)
    (heq : ∀ x ∈ V, Φ x = Θ x ∧ a x = a₀ x ∧ b x = b₀ x)
    (c : CoordPatch n M) (u : E n → ℂ) (hu : ContDiff ℝ ∞ u)
    {y : E n} (hy : y ∈ c.U) (hyC : c.φ y ∈ V) :
    (Thm21.magOp (pullMetric S.g₂ (Φ ∘ c.φ)) (pullForm S.A₂ (Φ ∘ c.φ))
        (S.q₂ ∘ Φ ∘ c.φ)).app u y =
      b (c.φ y) * (patchOp c S.g₁ S.A₁ S.q₁).app (fun z => a (c.φ z) * u z) y := by
  let d := n4_restrictPatch c hV hy hyC
  let U' := (c.U : Set (E n)) ∩ c.φ ⁻¹' V
  have hU : U' ∈ 𝓝 y := inter_mem (c.U.isOpen.mem_nhds hy)
    ((c.smooth.continuousOn.continuousAt (c.U.isOpen.mem_nhds hy)).eventually_mem
      (hV.mem_nhds hyC))
  have hm : Φ ∘ c.φ =ᶠ[𝓝 y] Θ ∘ c.φ := by
    filter_upwards [hU] with z hz
    exact (heq (c.φ z) hz.2).1
  have ha : (fun z => a (c.φ z) * u z) =ᶠ[𝓝 y] (fun z => a₀ (c.φ z) * u z) := by
    filter_upwards [hU] with z hz
    rw [(heq (c.φ z) hz.2).2.1]
  rw [n4_magOp_app_congr (n4_pullMetric_congr hm S.g₂) (n4_pullForm_congr hm S.A₂)
    (hm.fun_comp S.q₂) EventuallyEq.rfl, (heq (c.φ y) hyC).2.2]
  unfold patchOp
  rw [n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl ha]
  have hUd : d.φ '' d.U ⊆ V := n4_restrictPatch_image c hV hy hyC
  have hu' : ContDiff ℝ ∞ (fun z => u (z + y)) := hu.comp (contDiff_id.add contDiff_const)
  have hd := hdensity d hUd (fun z => u (z + y)) hu' 0 d.zero_mem
  have hshift : ∀ᶠ z : E n in 𝓝 (0 : E n), z + y ∈ U' := by
    exact (continuous_id.add continuous_const).continuousAt.eventually_mem (by simpa using hU)
  have hcder : ∀ᶠ z : E n in 𝓝 (0 : E n),
      mfderiv Ie J d.φ z = mfderiv Ie J c.φ (z + y) := by
    filter_upwards [hshift] with z hz
    exact n4_mfderiv_translate
      ((c.smooth.contMDiffAt (c.U.isOpen.mem_nhds hz.1)).mdifferentiableAt (by simp))
  have dd : ContMDiffOn Ie J ∞ (Θ ∘ c.φ) U' :=
    hs.comp (c.smooth.mono inter_subset_left) (fun _ hz => hz.2)
  have hUo : IsOpen U' := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz, hzV⟩
    exact inter_mem (c.U.isOpen.mem_nhds hz)
      ((c.smooth.continuousOn.continuousAt (c.U.isOpen.mem_nhds hz)).eventually_mem
        (hV.mem_nhds hzV))
  have hCder : ∀ᶠ z : E n in 𝓝 (0 : E n),
      mfderiv Ie J (Θ ∘ d.φ) z = mfderiv Ie J (Θ ∘ c.φ) (z + y) := by
    filter_upwards [hshift] with z hz
    exact n4_mfderiv_translate ((dd.contMDiffAt (hUo.mem_nhds hz)).mdifferentiableAt (by simp))
  have hCM : pullMetric S.g₂ (Θ ∘ d.φ) =ᶠ[𝓝 (0 : E n)]
      (fun z => pullMetric S.g₂ (Θ ∘ c.φ) (z + y)) := by
    filter_upwards [hCder] with z hz
    unfold pullMetric
    rw [hz]
    rfl
  have hCA : pullForm S.A₂ (Θ ∘ d.φ) =ᶠ[𝓝 (0 : E n)]
      (fun z => pullForm S.A₂ (Θ ∘ c.φ) (z + y)) := by
    filter_upwards [hCder] with z hz
    unfold pullForm
    rw [hz]
    rfl
  have hcM : pullMetric S.g₁ d.φ =ᶠ[𝓝 (0 : E n)]
      (fun z => pullMetric S.g₁ c.φ (z + y)) := by
    filter_upwards [hcder] with z hz
    unfold pullMetric
    rw [hz]
    rfl
  have hcA : pullForm S.A₁ d.φ =ᶠ[𝓝 (0 : E n)]
      (fun z => pullForm S.A₁ c.φ (z + y)) := by
    filter_upwards [hcder] with z hz
    unfold pullForm
    rw [hz]
    rfl
  change (Thm21.magOp _ _ (fun z => (S.q₂ ∘ Θ ∘ c.φ) (z + y))).app _ _ =
    b₀ (c.φ (0 + y)) * (Thm21.magOp _ _ (fun z => (S.q₁ ∘ c.φ) (z + y))).app
      (fun z => (fun t => a₀ (c.φ t) * u t) (z + y)) _ at hd
  rw [n4_magOp_app_congr hCM hCA EventuallyEq.rfl EventuallyEq.rfl,
    n4_magOp_app_congr hcM hcA EventuallyEq.rfl EventuallyEq.rfl] at hd
  rw [n4_magOp_app_translate,
    n4_magOp_app_translate _ _ _ (fun z => a₀ (c.φ z) * u z), zero_add] at hd
  exact hd


/-- Extend a match by an overlapping local match. Forward response separation
proves injectivity even across the old and new pieces. -/
theorem n6_enlarge_of_local_match
    {W V : Set M} {Φ Θ : M → N} {a b k l : M → ℂ} (hm : MatchOn S W Φ a b)
    (hV : IsOpen V) (hVc : IsConnected V) (hVi : V ⊆ (J).interior M)
    (hVW : (W ∩ V).Nonempty) (hnew : ¬ V ⊆ W)
    (hΘ : ContMDiffOn J J ∞ Θ V) (hk : ContMDiffOn J Cc ∞ k V)
    (hl : ContMDiffOn J Cc ∞ l V)
    (himg : Θ '' V ⊆ (J).interior N) (himgO : IsOpen (Θ '' V))
    (hInv : ∃ ψ : N → M, ContMDiffOn J J ∞ ψ (Θ '' V) ∧ LeftInvOn ψ Θ V)
    (hpos : ∀ x ∈ V, k x ≠ 0 ∧ l x ≠ 0 ∧ 0 < (k x * l x).re ∧ (k x * l x).im = 0)
    (hden : DensityGaugeOn S.g₁ S.A₁ S.q₁ S.g₂ S.A₂ S.q₂ V Θ k l)
    (hoverlap : ∀ x ∈ W ∩ V, Φ x = Θ x ∧ a x = k x ∧ b x = l x)
    {T : Type*} {u₁ : T → M → ℂ} {u₂ : T → N → ℂ}
    (hSep : N4Separates ((J).interior M) u₁)
    (hWf : ∀ x ∈ W, ∀ f, u₁ f x = a x * u₂ f (Φ x))
    (hVf : ∀ x ∈ V, ∀ f, u₁ f x = k x * u₂ f (Θ x)) :
    ∃ (W' : Set M) (Φ' : M → N) (a' b' : M → ℂ), MatchOn S W' Φ' a' b' ∧ ¬ W' ⊆ W := by
  classical
  let F (x : M) := if x ∈ W then Φ x else Θ x
  let K (x : M) := if x ∈ W then a x else k x
  let L (x : M) := if x ∈ W then b x else l x
  have hW (x : M) (hx : x ∈ W) : F x = Φ x ∧ K x = a x ∧ L x = b x := by
    simp [F, K, L, hx]
  have hV' (x : M) (hx : x ∈ V) : F x = Θ x ∧ K x = k x ∧ L x = l x := by
    by_cases hxW : x ∈ W
    · exact ⟨(hW x hxW).1.trans (hoverlap x ⟨hxW, hx⟩).1,
        (hW x hxW).2.1.trans (hoverlap x ⟨hxW, hx⟩).2.1,
        (hW x hxW).2.2.trans (hoverlap x ⟨hxW, hx⟩).2.2⟩
    · simp [F, K, L, hxW]
  have hsub : W ∪ V ⊆ (J).interior M := union_subset hm.sub hVi
  have hWpos (x : M) (hx : x ∈ W ∪ V) :
      K x ≠ 0 ∧ L x ≠ 0 ∧ 0 < (K x * L x).re ∧ (K x * L x).im = 0 := by
    rcases hx with hx | hx
    · rw [(hW x hx).2.1, (hW x hx).2.2]
      exact hm.pos x hx
    · rw [(hV' x hx).2.1, (hV' x hx).2.2]
      exact hpos x hx
  have hf (x : M) (hx : x ∈ W ∪ V) (f : T) : u₁ f x = K x * u₂ f (F x) := by
    rcases hx with hx | hx
    · rw [(hW x hx).1, (hW x hx).2.1]
      exact hWf x hx f
    · rw [(hV' x hx).1, (hV' x hx).2.1]
      exact hVf x hx f
  have hinj : InjOn F (W ∪ V) := by
    intro x hx y hy hxy
    refine (hSep.eq_of_scaled (hsub hx) (hsub hy) (b := K x) (hWpos y hy).1 ?_).1
    intro f
    rw [hf x hx f, hf y hy f, hxy]
    ring
  have himageW : F '' W = Φ '' W := image_congr (fun x hx => (hW x hx).1)
  have himageV : F '' V = Θ '' V := image_congr (fun x hx => (hV' x hx).1)
  have himage : F '' (W ∪ V) = Φ '' W ∪ Θ '' V := by rw [image_union, himageW, himageV]
  let Ψ : N → M := fun y => if hy : y ∈ F '' (W ∪ V) then hy.choose else hm.inv.choose y
  have hleft : LeftInvOn Ψ F (W ∪ V) := by
    intro x hx
    have hy : F x ∈ F '' (W ∪ V) := mem_image_of_mem F hx
    simp only [Ψ, dite_eq_left hy]
    exact hinj hy.choose_spec.1 hx hy.choose_spec.2
  refine ⟨W ∪ V, F, K, L, ?_, fun hs => hnew (subset_union_right.trans hs)⟩
  refine ⟨hm.isOpen.union hV, hm.isConnected.union hVW hVc, hsub,
    hm.cap_sub.trans subset_union_left, ?_, hinj, ?_, ?_, ⟨Ψ, ?_, hleft⟩, hWpos, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases hx with hx | hx
      · exact (((hm.smooth.1.congr (fun y hy => (hW y hy).1)) x hx).contMDiffAt
          (hm.isOpen.mem_nhds hx)).contMDiffWithinAt
      · exact (((hΘ.congr (fun y hy => (hV' y hy).1)) x hx).contMDiffAt
          (hV.mem_nhds hx)).contMDiffWithinAt
    · intro x hx
      rcases hx with hx | hx
      · exact (((hm.smooth.2.1.congr (fun y hy => (hW y hy).2.1)) x hx).contMDiffAt
          (hm.isOpen.mem_nhds hx)).contMDiffWithinAt
      · exact (((hk.congr (fun y hy => (hV' y hy).2.1)) x hx).contMDiffAt
          (hV.mem_nhds hx)).contMDiffWithinAt
    · intro x hx
      rcases hx with hx | hx
      · exact (((hm.smooth.2.2.congr (fun y hy => (hW y hy).2.2)) x hx).contMDiffAt
          (hm.isOpen.mem_nhds hx)).contMDiffWithinAt
      · exact (((hl.congr (fun y hy => (hV' y hy).2.2)) x hx).contMDiffAt
          (hV.mem_nhds hx)).contMDiffWithinAt
  · rw [himage]
    exact union_subset hm.image himg
  · rw [himage]
    exact hm.isOpen_image.union himgO
  · obtain ⟨ψ₁, hs₁, hψ₁⟩ := hm.inv
    obtain ⟨ψ₂, hs₂, hψ₂⟩ := hInv
    rw [himage]
    have he₁ : EqOn Ψ ψ₁ (Φ '' W) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [← (hW x hx).1, hleft (Or.inl hx), (hW x hx).1, hψ₁ hx]
    have he₂ : EqOn Ψ ψ₂ (Θ '' V) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [← (hV' x hx).1, hleft (Or.inr hx), (hV' x hx).1, hψ₂ hx]
    intro y hy
    rcases hy with hy | hy
    · exact (((hs₁.congr he₁) y hy).contMDiffAt (hm.isOpen_image.mem_nhds hy)).contMDiffWithinAt
    · exact (((hs₂.congr he₂) y hy).contMDiffAt (himgO.mem_nhds hy)).contMDiffWithinAt
  · intro x hx
    obtain ⟨he₁, he₂, he₃⟩ := hW x (hm.cap_sub hx)
    rw [he₁, he₂, he₃]
    exact hm.on_cap x hx
  · intro c hc u hu y hy
    obtain hyW | hyV := hc (mem_image_of_mem c.φ hy)
    · exact n6_density_at_of_eqOn hm.isOpen hm.smooth.1 hm.density hW c u hu hy hyW
    · exact n6_density_at_of_eqOn hV hΘ hden hV' c u hu hy hyV


section LocalContinuation

open MeasureTheory TopologicalSpace _root_.LocalCalderon.Thm21

/-- Smooth homogeneous solutions of an admissible operator continue from any
nonempty open side of a connected coordinate neighborhood. -/
theorem n6_local_smooth_ucp {U : Opens (E n)} (hU : IsConnected (U : Set (E n)))
    {L : Op n} (hL : L.Admissible U) {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U)
    (hzero : EqOn (L.app u) 0 U)
    {V : Set (E n)} (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U)
    (hVzero : EqOn u 0 V) : EqOn u 0 U := by
  obtain ⟨κ, _, _, _, hB, hC, m, hm, hA⟩ := PU.Nrm_data hL
  let R := PU.Nrm κ L
  have hApp (x : E n) : R.app u x = (κ x)⁻¹ * L.app u x := by
    simp only [Op.app, Op.jet, R, PU.Nrm, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_add, mul_neg, mul_assoc]
  have hZ : ∀ᵐ x ∂volume.restrict (U : Set (E n)),
      ndOp m R.b R.c u (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u)) x = 0 := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    have he : ndOp m R.b R.c u (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u)) x = R.app u x := by
      unfold ndOp Op.app Op.jet
      change _ = -(∑ i, ∑ j, R.a x i j * _) + _ + _
      rw [hA x hx]
      rfl
    rw [he, hApp, hzero hx, Pi.zero_apply, mul_zero]
  have hVZ : u =ᵐ[volume.restrict V] 0 :=
    (ae_restrict_mem hV.measurableSet).mono fun x hx => hVzero hx
  exact Measure.eqOn_open_of_ae_eq (μ := volume)
    (weakUCP n U hU m R.b R.c hm hB hC u _ _ (n4_smooth_h2Loc hu) hZ V hV hVne hVU hVZ)
    U.isOpen hu.continuousOn continuousOn_const

/-- Once the two normalized operators agree on a small connected ball, all
forward and transpose responses that agree on its known side agree throughout. -/
theorem n6_continue_reference_responses {U : Opens (E n)} (hU : IsConnected (U : Set (E n)))
    {L : Op n} (hL : L.Admissible U) {u₁ u₂ v₁ v₂ : E n → ℂ}
    (hu₁ : ContDiffOn ℝ ∞ u₁ U) (hu₂ : ContDiffOn ℝ ∞ u₂ U)
    (hv₁ : ContDiffOn ℝ ∞ v₁ U) (hv₂ : ContDiffOn ℝ ∞ v₂ U)
    (he₁ : EqOn (L.app u₁) 0 U) (he₂ : EqOn (L.app u₂) 0 U)
    (ht₁ : EqOn (L.appT v₁) 0 U) (ht₂ : EqOn (L.appT v₂) 0 U)
    {V : Set (E n)} (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U)
    (hu : EqOn u₁ u₂ V) (hv : EqOn v₁ v₂ V) :
    EqOn u₁ u₂ U ∧ EqOn v₁ v₂ U := by
  have hL' := PU.Lt_admissible U.isOpen hL
  have he₁' : EqOn ((PU.Lt L).app v₁) 0 U := by
    intro x hx
    rw [← PU.Op.appT_eq L U.isOpen hL.1 hL.2.1
      ((hv₁.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp)) hx]
    exact ht₁ hx
  have he₂' : EqOn ((PU.Lt L).app v₂) 0 U := by
    intro x hx
    rw [← PU.Op.appT_eq L U.isOpen hL.1 hL.2.1
      ((hv₂.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp)) hx]
    exact ht₂ hx
  have extend {P : Op n} (hP : P.Admissible U) {w₁ w₂ : E n → ℂ}
      (hw₁ : ContDiffOn ℝ ∞ w₁ U) (hw₂ : ContDiffOn ℝ ∞ w₂ U)
      (h₁ : EqOn (P.app w₁) 0 U) (h₂ : EqOn (P.app w₂) 0 U) (hw : EqOn w₁ w₂ V) :
      EqOn w₁ w₂ U := by
    have hEq : EqOn (P.app (fun x => w₁ x - w₂ x)) 0 U := by
      intro x hx
      change P.app (w₁ - w₂) x = _
      rw [n4_app_sub_of_smoothOn P hw₁ hw₂ hx, h₁ hx, h₂ hx, sub_self]
      rfl
    have hw0 : EqOn (fun x => w₁ x - w₂ x) 0 V := fun x hx => sub_eq_zero.mpr (hw hx)
    exact fun x hx => sub_eq_zero.mp (n6_local_smooth_ucp hU hP (hw₁.sub hw₂) hEq hV hVne hVU hw0 hx)
  exact ⟨extend hL hu₁ hu₂ he₁ he₂ hu, extend hL' hv₁ hv₂ he₁' he₂' hv⟩

end LocalContinuation


section DensityTransport

open MeasureTheory TopologicalSpace _root_.LocalCalderon.Thm21

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [BorelSpace M]

/-- The chartwise weak derivative associated with a given Dirichlet value is unique. -/
private theorem n6_H1Zero_form_unique {m : ℕ} [NeZero (m + 1)]
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    [MeasurableSpace X] [BorelSpace X] {g : Metric (m + 1) X} {μ : Measure X} (hμ : MetricVolume g μ)
    {u : X → ℂ} {D₁ D₂ : Form (m + 1) X}
    (h₁ : H1Zero u D₁) (h₂ : H1Zero u D₂) : ∀ᵐ x ∂μ, D₁ x = D₂ x := by
  let N (p : X) := (extChartAt (𝓡∂ (m + 1)) p).source
  have hN (p : X) : ∀ᵐ x ∂μ.restrict (N p), D₁ x = D₂ x := by
    apply (hμ.ae_iff_chart p (fun x => D₁ x = D₂ x)).2
    have hd := ae_all_iff.2 fun i =>
      T1Form.ae_target_of_interior p (((h₁ p).2.1 i).2.ae_eq (((h₂ p).2.1 i).2))
    filter_upwards [hd, ae_restrict_mem (measurableSet_extChartAt_target p)] with y hy hyT
    exact G7.form_eq_of_frame p hyT D₁ D₂ hy
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover N
    (fun p _ => (isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
  have hall := (ae_restrict_biUnion_finset_iff N t (fun x => D₁ x = D₂ x)).2 fun p _ => hN p
  rwa [eq_univ_of_univ_subset ht.2, Measure.restrict_univ] at hall


private theorem n6_smooth_test_solution {μ : Measure M} (hμ : MetricVolume g μ)
    (hA : SmoothForm A) (hq : MemLp q ⊤ μ)
    (c : CoordPatch n M) {ψ : E n → ℂ} (hψ : Cross.TestFn c.U ψ) :
    ∃ D, WeakDirichlet g μ A q (G11.patchExt c ψ) D (G11.Fsrc g c ((patchOp c g A q).app ψ)) := by
  have hNeg : SmoothForm (-A) := fun x i => (hA x i).neg
  obtain ⟨_, _, D, hD⟩ := G11.patch_smooth_test_lift hμ hNeg hq c hψ
  have he := funext (n4_patch_appT_neg_eq_app (g := g) (q := q) hA c hψ.1 hψ.2.2)
  rw [neg_neg, he] at hD
  exact ⟨D, hD⟩

private theorem n6_pair_source_readout {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) (a : E n → ℂ) {φ : E n → ℂ} (hφ : Cross.TestFn c.U φ) :
    (∫ x, G11.Fsrc g c a x * G11.patchExt c φ x ∂μ) = ∫ x, a x * φ x := by
  simp_rw [mul_comm (G11.Fsrc g c a _)]
  rw [G11.integral_Fsrc hμ c]
  calc
    _ = ∫ x in (c.U : Set (E n)), a x * φ x := by
      refine setIntegral_congr_fun c.U.isOpen.measurableSet fun x hx => ?_
      rw [G11.patchExt_apply c φ hx, mul_comm]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]

/-- The coordinate density pairing is unchanged by switching between charts
that extend the same compact smooth functions on the manifold. -/
theorem n6_chart_pair_invariant {μ : Measure M} (hμ : MetricVolume g μ)
    (hA : SmoothForm A) (hq : MemLp q ⊤ μ)
    (c d : CoordPatch n M) {u v u' v' : E n → ℂ}
    (hu : Cross.TestFn c.U u) (hv : Cross.TestFn c.U v)
    (hu' : Cross.TestFn d.U u') (hv' : Cross.TestFn d.U v')
    (heU : G11.patchExt c u = G11.patchExt d u') (heV : G11.patchExt c v = G11.patchExt d v') :
    (∫ x, (patchOp c g A q).app u x * v x) = ∫ x, (patchOp d g A q).app u' x * v' x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨D, hD⟩ := n6_smooth_test_solution hμ hA hq c hu
  obtain ⟨D', hD'⟩ := n6_smooth_test_solution hμ hA hq d hu'
  rw [← heU] at hD'
  let K : Compacts (E (m + 1)) := ⟨tsupport v, hv.2.1⟩
  have hsV : ContMDiff (𝓡∂ (m + 1)) Cc ∞ (G11.patchExt c v) :=
    smooth_patchExt c (K := K) hv.2.2 hv.1 Subset.rfl
  have hbV : EqOn (G11.patchExt c v) 0 ((𝓡∂ (m + 1)).boundary M) := by
    intro x hx
    rw [← (𝓡∂ (m + 1)).compl_interior] at hx
    have hout : x ∉ c.φ '' (c.U : Set (E (m + 1))) := fun h => hx (c.image_interior h)
    exact indicator_of_notMem hout _
  have hEq := n6_H1Zero_form_unique hμ hD.1 hD'.1
  have hePair : greenPair g μ A q (G11.patchExt c u) D (G11.patchExt c v) =
      greenPair g μ A q (G11.patchExt c u) D' (G11.patchExt c v) := by
    unfold greenPair
    apply integral_congr_ae
    exact hEq.mono fun x hx => by simp only [hx]
  have hWeak := (hD.2 _ hsV hbV).symm.trans (hePair.trans (hD'.2 _ hsV hbV))
  nth_rw 2 [heV] at hWeak
  exact (n6_pair_source_readout hμ c _ hv).symm.trans (hWeak.trans (n6_pair_source_readout hμ d _ hv'))



private theorem n6_patchExt_smooth (c : CoordPatch n M) {u : E n → ℂ}
    (hu : Cross.TestFn c.U u) : ContMDiff J Cc ∞ (G11.patchExt c u) :=
  smooth_patchExt c (K := ⟨tsupport u, hu.2.1⟩) hu.2.2 hu.1 Subset.rfl

private theorem n6_read_compact_test (c : CoordPatch n M) {u : M → ℂ}
    (hu : ContMDiff J Cc ∞ u) (hs : tsupport u ⊆ c.φ '' (c.U : Set (E n))) :
    ∃ v : E n → ℂ, Cross.TestFn c.U v ∧ G11.patchExt c v = u ∧
      EqOn v (u ∘ c.φ) c.U := by
  let K := c.ψ '' tsupport u
  have hK : IsCompact K := isClosed_tsupport u |>.isCompact.image_of_continuousOn (c.inv_smooth.continuousOn.mono hs)
  have hKU : K ⊆ c.U := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hs hx
    rwa [c.left_inv z hz]
  obtain ⟨χ, hχ, _, hχ₁, hχc, hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one c.U.isOpen hKU
  let χc : E n → ℂ := fun x => (χ x : ℂ)
  have hχcd : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ
  have hχs : tsupport χc = tsupport χ := by simp [χc, tsupport, Function.support]
  have hu' : ContDiffOn ℝ ∞ (u ∘ c.φ) c.U := (hu.comp_contMDiffOn c.smooth).contDiffOn
  obtain ⟨v, hv, hvc, hsv, he⟩ := n4_exists_smooth_test_of_mul hu' hχcd
    (by rw [HasCompactSupport, hχs]; exact hχc) (hχs.symm ▸ hχU)
  have hread : EqOn v (u ∘ c.φ) c.U := by
    intro y hy
    rw [he hy]
    by_cases h : c.φ y ∈ tsupport u
    · have hK' : y ∈ K := ⟨c.φ y, h, c.left_inv y hy⟩
      have hχy : χ y = 1 := Filter.EventuallyEq.eq_of_nhds (hχ₁ y hK')
      simp [χc, hχy]
    · change u (c.φ y) * χc y = u (c.φ y)
      rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  refine ⟨v, ⟨hv, hvc, hsv.trans (hχs.symm ▸ hχU)⟩, ?_, hread⟩
  funext x
  by_cases hx : x ∈ c.φ '' (c.U : Set (E n))
  · obtain ⟨y, hy, rfl⟩ := hx
    exact (G11.patchExt_apply c v hy).trans (hread hy)
  · unfold G11.patchExt
    rw [indicator_of_notMem hx]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))).symm

end DensityTransport

private noncomputable def n6_transportPatch {V : Set M} (hV : IsOpen V) {Θ : M → N}
    (hs : ContMDiffOn J J ∞ Θ V) (hO : IsOpen (Θ '' V))
    (hI : Θ '' V ⊆ (J).interior N)
    (hInv : ∃ ψ : N → M, ContMDiffOn J J ∞ ψ (Θ '' V) ∧ LeftInvOn ψ Θ V)
    (c : CoordPatch n M) (hc : c.φ '' c.U ⊆ V) : CoordPatch n N := by
  let Ψ := hInv.choose
  have hΨ : ContMDiffOn J J ∞ Ψ (Θ '' V) ∧ LeftInvOn Ψ Θ V := hInv.choose_spec
  let e : OpenPartialHomeomorph M N :=
    { toFun := Θ
      invFun := Ψ
      source := V
      target := Θ '' V
      map_source' := fun x hx => mem_image_of_mem _ hx
      map_target' := by rintro _ ⟨x, hx, rfl⟩; simpa only [hΨ.2 hx] using hx
      left_inv' := hΨ.2
      right_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [hΨ.2 hx]
      open_source := hV
      open_target := hO
      continuousOn_toFun := hs.continuousOn
      continuousOn_invFun := hΨ.1.continuousOn }
  refine ⟨c.U, c.zero_mem, Θ ∘ c.φ, c.ψ ∘ Ψ,
    hs.comp c.smooth (fun _ hz => hc (mem_image_of_mem _ hz)), ?_, ?_, ?_, ?_⟩
  · rw [image_comp]
    refine c.inv_smooth.comp (hΨ.1.mono (image_mono hc)) ?_
    rintro _ ⟨x, hx, rfl⟩
    rwa [mem_preimage, hΨ.2 (hc hx)]
  · intro z hz
    change c.ψ (Ψ (Θ (c.φ z))) = z
    rw [hΨ.2 (hc (mem_image_of_mem _ hz)), c.left_inv z hz]
  · rw [image_comp]
    exact e.isOpen_image_of_subset_source c.isOpen_image hc
  · rw [image_comp]
    exact (image_mono hc).trans hI


section ArbitraryPatches

open MeasureTheory TopologicalSpace _root_.LocalCalderon.Thm21

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [BorelSpace N]

private theorem n6_density_pair_in_every_chart
    {μ : Measure M} {ν : Measure N} (hμ : MetricVolume S.g₁ μ) (hν : MetricVolume S.g₂ ν)
    (hq₁ : MemLp S.q₁ ⊤ μ) (hq₂ : MemLp S.q₂ ⊤ ν)
    (c : CoordPatch n M) (d : CoordPatch n N) (hUD : c.U = d.U)
    {Θ : M → N} (hΘ : ContMDiffOn J J ∞ Θ (c.φ '' c.U)) (hinj : InjOn Θ (c.φ '' c.U))
    (hΘc : ∀ x ∈ (c.U : Set (E n)), Θ (c.φ x) = d.φ x)
    (hI : Θ '' (c.φ '' c.U) ⊆ (J).interior N)
    (hO : IsOpen (Θ '' (c.φ '' c.U)))
    (hInv : ∃ ψ : N → M, ContMDiffOn J J ∞ ψ (Θ '' (c.φ '' c.U)) ∧
      LeftInvOn ψ Θ (c.φ '' c.U))
    {a b : M → ℂ} (ha : ContMDiffOn J Cc ∞ a (c.φ '' c.U))
    (hb : ContMDiffOn J Cc ∞ b (c.φ '' c.U))
    (hGauge : ∀ u : E n → ℂ, ContDiff ℝ ∞ u → ∀ x ∈ (c.U : Set (E n)),
      (patchOp d S.g₂ S.A₂ S.q₂).app u x =
        b (c.φ x) * (patchOp c S.g₁ S.A₁ S.q₁).app (fun y => a (c.φ y) * u y) x)
    (e : CoordPatch n M) (he : e.φ '' e.U ⊆ c.φ '' c.U)
    {u v : E n → ℂ} (hu : Cross.TestFn e.U u) (hv : Cross.TestFn e.U v) :
    (∫ y, (magOp (pullMetric S.g₂ (Θ ∘ e.φ)) (pullForm S.A₂ (Θ ∘ e.φ))
          (S.q₂ ∘ Θ ∘ e.φ)).app u y * v y) =
      ∫ y, (patchOp e S.g₁ S.A₁ S.q₁).app (fun z => a (e.φ z) * u z) y *
        (b (e.φ y) * v y) := by
  let e' := n6_transportPatch c.isOpen_image hΘ hO hI hInv e he
  let A₁ := patchOp e S.g₁ S.A₁ S.q₁
  let A₂ := patchOp e' S.g₂ S.A₂ S.q₂
  let P₁ := patchOp c S.g₁ S.A₁ S.q₁
  let P₂ := patchOp d S.g₂ S.A₂ S.q₂
  have haE : ContDiffOn ℝ ∞ (fun y => a (e.φ y)) e.U :=
    (ha.comp e.smooth (fun y hy => he (mem_image_of_mem _ hy))).contDiffOn
  have hbE : ContDiffOn ℝ ∞ (fun y => b (e.φ y)) e.U :=
    (hb.comp e.smooth (fun y hy => he (mem_image_of_mem _ hy))).contDiffOn
  obtain ⟨u₁, hu₁, hu₁c, hu₁s, hU₁⟩ :=
    n4_exists_smooth_test_of_mul haE hu.1 hu.2.1 hu.2.2
  obtain ⟨v₁, hv₁, hv₁c, hv₁s, hV₁⟩ :=
    n4_exists_smooth_test_of_mul hbE hv.1 hv.2.1 hv.2.2
  have hu₁T : Cross.TestFn e.U u₁ := ⟨hu₁, hu₁c, hu₁s.trans hu.2.2⟩
  have hv₁T : Cross.TestFn e.U v₁ := ⟨hv₁, hv₁c, hv₁s.trans hv.2.2⟩
  have hu₂T : Cross.TestFn e'.U u := hu
  have hv₂T : Cross.TestFn e'.U v := hv
  have hE' : e'.φ '' e'.U ⊆ d.φ '' d.U := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := he (mem_image_of_mem e.φ hy)
    exact ⟨x, hUD ▸ hx, (hΘc x hx).symm.trans (congrArg Θ hxy)⟩
  obtain ⟨uc, huc, hucE, hucR⟩ := n6_read_compact_test c (n6_patchExt_smooth e hu₁T)
    ((tsupport_patchExt_subset e hu₁c hu₁T.2.2).trans ((image_mono hu₁T.2.2).trans he))
  obtain ⟨vc, hvc, hvcE, hvcR⟩ := n6_read_compact_test c (n6_patchExt_smooth e hv₁T)
    ((tsupport_patchExt_subset e hv₁c hv₁T.2.2).trans ((image_mono hv₁T.2.2).trans he))
  obtain ⟨ud, hud, hudE, hudR⟩ := n6_read_compact_test d (n6_patchExt_smooth e' hu₂T)
    ((tsupport_patchExt_subset e' hu₂T.2.1 hu₂T.2.2).trans ((image_mono hu₂T.2.2).trans hE'))
  obtain ⟨vd, hvd, hvdE, hvdR⟩ := n6_read_compact_test d (n6_patchExt_smooth e' hv₂T)
    ((tsupport_patchExt_subset e' hv₂T.2.1 hv₂T.2.2).trans ((image_mono hv₂T.2.2).trans hE'))
  have transfer {w₁ w₂ : E n → ℂ} {s : M → ℂ}
      (hw : EqOn w₁ (fun y => s (e.φ y) * w₂ y) e.U)
      (x : E n) (hx : x ∈ c.U) :
      G11.patchExt e w₁ (c.φ x) = s (c.φ x) * G11.patchExt e' w₂ (d.φ x) := by
    by_cases h : c.φ x ∈ e.φ '' (e.U : Set (E n))
    · obtain ⟨y, hy, heq⟩ := h
      rw [← heq, G11.patchExt_apply e w₁ hy, ← hΘc x hx, ← heq,
        show Θ (e.φ y) = e'.φ y from rfl, G11.patchExt_apply e' w₂ hy, hw hy]
    · have hno : d.φ x ∉ e'.φ '' (e'.U : Set (E n)) := by
        rintro ⟨y, hy, heq⟩
        have hΘe : Θ (e.φ y) = Θ (c.φ x) := heq.trans (hΘc x hx).symm
        have hex := hinj (he (mem_image_of_mem e.φ hy)) (mem_image_of_mem c.φ hx) hΘe
        exact h ⟨y, hy, hex⟩
      rw [G11.patchExt, indicator_of_notMem h, G11.patchExt, indicator_of_notMem hno, mul_zero]
  have hucd : EqOn uc (fun x => a (c.φ x) * ud x) c.U := by
    intro x hx
    exact (hucR hx).trans ((transfer hU₁ x hx).trans
      (congrArg (a (c.φ x) * ·) (hudR (hUD ▸ hx)).symm))
  have hvcd : EqOn vc (fun x => b (c.φ x) * vd x) c.U := by
    intro x hx
    exact (hvcR hx).trans ((transfer hV₁ x hx).trans
      (congrArg (b (c.φ x) * ·) (hvdR (hUD ▸ hx)).symm))
  have hPair₁ := n6_chart_pair_invariant hμ S.smooth.1 hq₁ e c hu₁T hv₁T huc hvc hucE.symm hvcE.symm
  have hPair₂ := n6_chart_pair_invariant hν S.smooth.2.1 hq₂ e' d hu₂T hv₂T hud hvd hudE.symm hvdE.symm
  change (∫ y, A₂.app u y * v y) =
    ∫ y, A₁.app (fun z => a (e.φ z) * u z) y * (b (e.φ y) * v y)
  calc
    _ = ∫ y, P₂.app ud y * vd y := hPair₂
    _ = ∫ y, P₁.app uc y * vc y := by
      apply integral_congr_ae
      exact .of_forall fun x => by
        change P₂.app ud x * vd x = P₁.app uc x * vc x
        by_cases hx : x ∈ c.U
        · have hloc : uc =ᶠ[𝓝 x] fun y => a (c.φ y) * ud y :=
            Filter.Eventually.mono (c.U.isOpen.mem_nhds hx) (fun _ h => hucd h)
          have happ : P₁.app uc x = P₁.app (fun y => a (c.φ y) * ud y) x :=
            n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl hloc
          rw [happ, hvcd hx, hGauge ud hud.1 x hx]
          ring
        · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hUD.symm ▸ hvd.2.2 h)),
            image_eq_zero_of_notMem_tsupport (fun h => hx (hvc.2.2 h)), mul_zero, mul_zero]
    _ = ∫ y, A₁.app u₁ y * v₁ y := hPair₁.symm
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun y => by
        change A₁.app u₁ y * v₁ y =
          A₁.app (fun y => a (e.φ y) * u y) y * (b (e.φ y) * v y)
        by_cases hy : y ∈ e.U
        · have hloc : u₁ =ᶠ[𝓝 y] fun z => a (e.φ z) * u z :=
            Filter.Eventually.mono (e.U.isOpen.mem_nhds hy) (fun _ h => hU₁ h)
          have hApp : A₁.app u₁ y = A₁.app (fun z => a (e.φ z) * u z) y :=
            n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl hloc
          rw [hApp, hV₁ hy]
        · have hvz := image_eq_zero_of_notMem_tsupport (f := v) (fun h => hy (hv.2.2 h))
          have hv₁z := image_eq_zero_of_notMem_tsupport (f := v₁) (fun h => hy (hv₁T.2.2 h))
          rw [hvz, hv₁z, mul_zero, mul_zero, mul_zero]



/-- A density identity in one common chart pair is intrinsic. It reads in
every pair of charts related by the local identification. -/
theorem n6_density_of_common_chart
    {μ : Measure M} {ν : Measure N} (hμ : MetricVolume S.g₁ μ) (hν : MetricVolume S.g₂ ν)
    (hq₁ : MemLp S.q₁ ⊤ μ) (hq₂ : MemLp S.q₂ ⊤ ν)
    (c : CoordPatch n M) (d : CoordPatch n N) (hUD : c.U = d.U)
    {Θ : M → N} (hΘ : ContMDiffOn J J ∞ Θ (c.φ '' c.U)) (hinj : InjOn Θ (c.φ '' c.U))
    (hΘc : ∀ x ∈ (c.U : Set (E n)), Θ (c.φ x) = d.φ x)
    (hI : Θ '' (c.φ '' c.U) ⊆ (J).interior N)
    (hO : IsOpen (Θ '' (c.φ '' c.U)))
    (hInv : ∃ ψ : N → M, ContMDiffOn J J ∞ ψ (Θ '' (c.φ '' c.U)) ∧
      LeftInvOn ψ Θ (c.φ '' c.U))
    {a b : M → ℂ} (ha : ContMDiffOn J Cc ∞ a (c.φ '' c.U))
    (hb : ContMDiffOn J Cc ∞ b (c.φ '' c.U))
    (hGauge : ∀ u : E n → ℂ, ContDiff ℝ ∞ u → ∀ x ∈ (c.U : Set (E n)),
      (patchOp d S.g₂ S.A₂ S.q₂).app u x =
        b (c.φ x) * (patchOp c S.g₁ S.A₁ S.q₁).app (fun y => a (c.φ y) * u y) x) :
    DensityGaugeOn S.g₁ S.A₁ S.q₁ S.g₂ S.A₂ S.q₂ (c.φ '' c.U) Θ a b := by
  intro e he u hu x hx
  let e' := n6_transportPatch c.isOpen_image hΘ hO hI hInv e he
  let A₁ := patchOp e S.g₁ S.A₁ S.q₁
  let A₂ := patchOp e' S.g₂ S.A₂ S.q₂
  let f := fun y => b (e.φ y) * A₁.app (fun z => a (e.φ z) * u z) y
  change A₂.app u x = f x
  have haE : ContDiffOn ℝ ∞ (fun y => a (e.φ y)) e.U :=
    (ha.comp e.smooth (fun y hy => he (mem_image_of_mem _ hy))).contDiffOn
  have hbE : ContDiffOn ℝ ∞ (fun y => b (e.φ y)) e.U :=
    (hb.comp e.smooth (fun y hy => he (mem_image_of_mem _ hy))).contDiffOn
  have hA₁ := G11.patchOp_admissible hμ e S.smooth.1 hq₁
  have hA₂ : A₂.Admissible e.U := G11.patchOp_admissible hν e' S.smooth.2.1 hq₂
  have hAc₁ := patchOp_contDiffOn_c e S.g₁ S.smooth.1 S.smooth.2.2.1
  have hAc₂ : ContDiffOn ℝ ∞ A₂.c e.U :=
    patchOp_contDiffOn_c e' S.g₂ S.smooth.2.1 S.smooth.2.2.2
  have hf : ContinuousOn f e.U :=
    hbE.continuousOn.mul (n4_app_continuousOn hA₁ hAc₁ (haE.mul hu.contDiffOn))
  apply n4_app_of_veryWeak hA₂ hAc₂ hu.contDiffOn hf _ hx
  refine ⟨n4_l2Loc_of_continuousOn hu.continuous.continuousOn, fun φ hφ hc hφU => ?_⟩
  rw [G11.ibp_jet_appT hA₂ (n4_smooth_h2Loc hu.contDiffOn) hφ hc hφU]
  obtain ⟨χ, hχ, -, hχ₁, hχc, hχU⟩ :=
    hc.exists_contDiff_cutoff_eventuallyEq_one e.U.isOpen hφU
  let w := fun y => (χ y : ℂ) * u y
  have hw : ContDiff ℝ ∞ w := (Complex.ofRealCLM.contDiff.comp hχ).mul hu
  have hχc' : HasCompactSupport (fun y : E n => (χ y : ℂ)) := by simpa [HasCompactSupport, tsupport, Function.support] using hχc
  have hχs' : tsupport (fun y : E n => (χ y : ℂ)) ⊆ (e.U : Set (E n)) := by
    simpa [tsupport, Function.support] using hχU
  have hwT : Cross.TestFn e.U w := ⟨hw, hχc'.mul_right, tsupport_mul_subset_left.trans hχs'⟩
  have hwEq (y : E n) (hy : y ∈ tsupport φ) : w =ᶠ[𝓝 y] u := by
    filter_upwards [hχ₁ y hy] with z hz
    change (χ z : ℂ) * u z = _
    rw [hz, Complex.ofReal_one, one_mul]
  have hP := n6_density_pair_in_every_chart hμ hν hq₁ hq₂ c d hUD hΘ hinj hΘc hI hO hInv
    ha hb hGauge e he hwT ⟨hφ, hc, hφU⟩
  calc
    _ = ∫ y, A₂.app w y * φ y := by
      change (∫ y, A₂.app u y * φ y) = _
      apply integral_congr_ae
      exact .of_forall fun y => by
        change A₂.app u y * φ y = A₂.app w y * φ y
        by_cases hy : y ∈ tsupport φ
        · rw [show A₂.app w y = A₂.app u y from
            n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl (hwEq y hy)]
        · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]
    _ = ∫ y, A₁.app (fun z => a (e.φ z) * w z) y * (b (e.φ y) * φ y) := hP
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun y => by
        change A₁.app (fun z => a (e.φ z) * w z) y * (b (e.φ y) * φ y) = f y * φ y
        by_cases hy : y ∈ tsupport φ
        · have hloc := (hwEq y hy).mono (fun z h => congrArg (a (e.φ z) * ·) h)
          rw [show A₁.app (fun z => a (e.φ z) * w z) y =
              A₁.app (fun z => a (e.φ z) * u z) y from
            n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl hloc]
          unfold f
          ring
        · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero, mul_zero]

end ArbitraryPatches

end LocalCalderon.Global
