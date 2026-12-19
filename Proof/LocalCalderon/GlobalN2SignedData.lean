module

public import Proof.LocalCalderon.GlobalN2CoefficientJets
public import Proof.LocalCalderon.GlobalN2SignedMetric
public import Proof.LocalCalderon.GlobalN2PrescribedPair
import Mathlib

/-! # N2: simultaneous signed extensions of the metric, one-form, and potential -/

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

structure SignedFields {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set (E n)) (f₁ f₂ : E n → V) where
  left : E n → V
  right : E n → V
  smooth_left : ContDiffOn ℝ ∞ left U
  smooth_right : ContDiffOn ℝ ∞ right U
  read_left : EqOn left f₁ (U ∩ range J)
  read_right : EqOn right f₂ (U ∩ range J)
  common_exterior : EqOn left right (U ∩ (range J)ᶜ)

def SignedFields.mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U W : Set (E n)} {f₁ f₂ : E n → V} (F : SignedFields U f₁ f₂) (hW : W ⊆ U) :
    SignedFields W f₁ f₂ :=
  ⟨F.left, F.right, F.smooth_left.mono hW, F.smooth_right.mono hW,
    F.read_left.mono (inter_subset_inter_left _ hW),
    F.read_right.mono (inter_subset_inter_left _ hW),
    F.common_exterior.mono (inter_subset_inter_left _ hW)⟩

structure SignedData (p : M) (Θ : M → N) (U : Set (E n))
    (g₁ : Metric n M) (g₂ : Metric n N) (A₁ : Form n M) (A₂ : Form n N)
    (q₁ : M → ℂ) (q₂ : N → ℂ) where
  metric : SignedFields U (fieldRep (bilinPull n) (fun z => g₁.inner z) p)
    (fieldRep (bilinPull n) (manifoldPull (bilinPull n) (fun z => g₂.inner z) Θ) p)
  symm_left : ∀ y ∈ U, ∀ v w, metric.left y v w = metric.left y w v
  symm_right : ∀ y ∈ U, ∀ v w, metric.right y v w = metric.right y w v
  pos_left : ∀ y ∈ U, ∀ v ≠ 0, 0 < metric.left y v v
  pos_right : ∀ y ∈ U, ∀ v ≠ 0, 0 < metric.right y v v
  magnetic : SignedFields U (fieldRep (formPull n) (fun z => A₁ z) p)
    (fieldRep (formPull n) (manifoldPull (formPull n) (fun z => A₂ z) Θ) p)
  electric : SignedFields U (q₁ ∘ (extChartAt J p).symm) ((q₂ ∘ Θ) ∘ (extChartAt J p).symm)

def SignedData.mono {p : M} {Θ : M → N} {U W : Set (E n)}
    {g₁ : Metric n M} {g₂ : Metric n N} {A₁ : Form n M} {A₂ : Form n N}
    {q₁ : M → ℂ} {q₂ : N → ℂ}
    (L : SignedData p Θ U g₁ g₂ A₁ A₂ q₁ q₂) (hW : W ⊆ U) :
    SignedData p Θ W g₁ g₂ A₁ A₂ q₁ q₂ :=
  ⟨L.metric.mono hW, fun y hy => L.symm_left y (hW hy), fun y hy => L.symm_right y (hW hy),
    fun y hy => L.pos_left y (hW hy), fun y hy => L.pos_right y (hW hy),
    L.magnetic.mono hW, L.electric.mono hW⟩

variable {Γ : Set M} {Δ : Set N} {p : M} {Θ : M → N} {O : Set M}
variable (D : CommonProductCharts (n := n) Γ Δ p Θ O)

theorem coeffDomain_open : IsOpen (coeffDomain D.D₁) :=
  D.D₁.open_ambient.preimage (splitL n).continuous

theorem coeffDomain_source {y : E n} (hy : y ∈ coeffDomain D.D₁ ∩ range J) :
    (extChartAt J p).symm y ∈ D.D₁.coord.source ∧ extChartAt J p ((extChartAt J p).symm y) = y := by
  let a := splitL n y
  have ha : a ∈ D.D₁.coord.target := by
    rw [D.D₁.target_eq]
    exact ⟨hy.1, mem_univ _, mem_range_iff.mp hy.2⟩
  let x := D.D₁.coord.symm a
  have hx : x ∈ D.D₁.coord.source := D.D₁.coord.map_target ha
  have hr : nativeRead D.D₁ x = y := by
    change (splitL n).symm (D.D₁.coord (D.D₁.coord.symm a)) = y
    rw [D.D₁.coord.right_inv ha, (splitL n).symm_apply_apply]
  have hxp : extChartAt J p x = y := nativeRead_preferred D ▸ hr
  have hxread : (extChartAt J p).symm y = x := by
    rw [← hxp, (extChartAt J p).left_inv (D.native_source hx)]
  exact ⟨hxread.symm ▸ hx, hxread.symm ▸ hxp⟩

theorem coeffDomain_target {y : E n} (hy : y ∈ coeffDomain D.D₁ ∩ range J) :
    y ∈ (extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O := by
  have h := coeffDomain_source D hy
  exact ⟨h.2 ▸ (extChartAt J p).map_source (D.native_source h.1), D.source_sub h.1⟩

theorem coeffDomain_face {y : E n} (hy : y ∈ coeffDomain D.D₁) (hy₀ : y 0 = 0) :
    (extChartAt J p).symm y ∈ Γ := by
  have h := coeffDomain_source D ⟨hy, mem_range_iff.2 (by rw [hy₀])⟩
  apply D.footprint₁ _ h.1
  have he := congrArg (splitL n) h.2
  change (splitL n) ((extChartAt J p) ((extChartAt J p).symm y)) = (splitL n) y at he
  rw [D.native_coords]
  change (splitL n ((extChartAt J p) ((extChartAt J p).symm y))).2 = 0
  rw [he, splitL_apply_snd, hy₀]

private theorem read_pos_of_pos {R : E n →L[ℝ] E n} (hR : Function.Injective R)
    {F B : BilinE n} (hEq : (bilinPull n).P R F = B) (hB : ∀ v ≠ 0, 0 < B v v) :
    ∀ v ≠ 0, 0 < F v v := by
  have hs : Function.Surjective R := LinearMap.surjective_of_injective (f := R.toLinearMap) hR
  intro v hv
  obtain ⟨w, rfl⟩ := hs v
  have hw : w ≠ 0 := fun he => hv (by simp [he])
  exact (congrArg (fun b : BilinE n => b w w) hEq).symm ▸ hB w hw

set_option maxHeartbeats 1000000 in
theorem exists_signed_data
    (hO : IsOpen O) (hΘ : ContMDiffOn J J ∞ Θ O)
    (g₁ : Metric n M) (g₂ : Metric n N) {A₁ : Form n M} {A₂ : Form n N}
    (hA₁ : SmoothForm A₁) (hA₂ : SmoothForm A₂)
    {q₁ : M → ℂ} {q₂ : N → ℂ} (hq₁ : ContMDiff J Cc ∞ q₁) (hq₂ : ContMDiff J Cc ∞ q₂)
    (hjets : ∀ x ∈ Γ,
      (∀ i j, FlatAgree (fun y => coeff g₁ x y i j)
        (fun y => g₂.inner (Θ ((extChartAt J x).symm y))
          (mfderiv J J Θ ((extChartAt J x).symm y) (frame x y i))
          (mfderiv J J Θ ((extChartAt J x).symm y) (frame x y j))) (extChartAt J x x)) ∧
      (∀ i, FlatAgree (fun y => A₁ ((extChartAt J x).symm y) (frame x y i))
        (fun y => A₂ (Θ ((extChartAt J x).symm y))
          (mfderiv J J Θ ((extChartAt J x).symm y) (frame x y i))) (extChartAt J x x)) ∧
      FlatAgree (fun y => q₁ ((extChartAt J x).symm y))
        (fun y => q₂ (Θ ((extChartAt J x).symm y))) (extChartAt J x x)) :
    ∃ r > (0 : ℝ), Metric.ball (extChartAt J p p) r ⊆ coeffDomain D.D₁ ∧
      Nonempty (SignedData p Θ (Metric.ball (extChartAt J p p) r) g₁ g₂ A₁ A₂ q₁ q₂) := by
  let U := coeffDomain D.D₁
  let a := extChartAt J p p
  let G₁ := fieldRep (bilinPull n) (fun z => g₁.inner z) p
  let G₂ := fieldRep (bilinPull n) (manifoldPull (bilinPull n) (fun z => g₂.inner z) Θ) p
  let B₁ := fieldRep (formPull n) (fun z => A₁ z) p
  let B₂ := fieldRep (formPull n) (manifoldPull (formPull n) (fun z => A₂ z) Θ) p
  let Q₁ := q₁ ∘ (extChartAt J p).symm
  let Q₂ := (q₂ ∘ Θ) ∘ (extChartAt J p).symm
  have hU := coeffDomain_open D
  have ha : a ∈ U ∩ range J := by
    have hm := nativeRead_mem D.D₁ D.center_source
    rwa [nativeRead_preferred D] at hm
  have hdom : U ∩ range J ⊆ (extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O :=
    fun _ hy => coeffDomain_target D hy
  have hG₁ : ContDiffOn ℝ ∞ G₁ (U ∩ range J) :=
    ((smoothOn_of_metric g₁).mono (subset_univ O) p).mono hdom
  have hG₂ : ContDiffOn ℝ ∞ G₂ (U ∩ range J) :=
    (smoothOn_manifoldPull (bilinPull n) (smoothOn_of_metric g₂) hO hΘ p).mono hdom
  have hB₁ : ContDiffOn ℝ ∞ B₁ (U ∩ range J) :=
    ((smoothOn_of_smoothForm hA₁).mono (subset_univ O) p).mono hdom
  have hB₂ : ContDiffOn ℝ ∞ B₂ (U ∩ range J) :=
    (smoothOn_manifoldPull (formPull n) (smoothOn_of_smoothForm hA₂) hO hΘ p).mono hdom
  have hQ₁ : ContDiffOn ℝ ∞ Q₁ (U ∩ range J) :=
    ((smoothOn_of_contMDiff hq₁).mono (subset_univ O) p).mono hdom
  have hQ₂ : ContDiffOn ℝ ∞ Q₂ (U ∩ range J) :=
    (smoothOn_manifoldPull (scalarPull n) (smoothOn_of_contMDiff hq₂) hO hΘ p).mono hdom
  have hsym₁ (y : E n) (_ : y ∈ U ∩ range J) (v w : E n) : G₁ y v w = G₁ y w v :=
    g₁.symm _ _ _
  have hsym₂ (y : E n) (_ : y ∈ U ∩ range J) (v w : E n) : G₂ y v w = G₂ y w v :=
    g₂.symm _ _ _
  have he₁ := read_native_left D (bilinPull n) (fun z => g₁.inner z) D.center_source
  have he₂ := read_native_right D (bilinPull n) (fun z => g₂.inner z) hO hΘ
    ((capMap_eq D D.center_source) ▸ capMap_mem D D.center_source)
  have hχ₂ : nativeRead D.D₂ (Θ p) = a := by
    rw [← capMap_eq D D.center_source, nativeRead_comp_capMap D D.center_source, nativeRead_preferred D]
  rw [nativeRead_preferred D] at he₁
  rw [hχ₂] at he₂
  have hpos₁ : ∀ v ≠ 0, 0 < G₁ a v v := by
    refine read_pos_of_pos (nativeRead_deriv_injective D.D₁ D.center_source) ?_ (g₁.pos p)
    rw [nativeRead_preferred D]
    exact he₁
  have hpos₂ : ∀ v ≠ 0, 0 < G₂ a v v := read_pos_of_pos
    (nativeRead_deriv_injective D.D₂ ((capMap_eq D D.center_source) ▸ capMap_mem D D.center_source))
    he₂ (g₂.pos (Θ p))
  have hj (y : E n) (hy : y ∈ U) (hy₀ : y 0 = 0) :
      SameJetWithin (range J) G₁ G₂ y ∧ SameJetWithin (range J) B₁ B₂ y ∧
      SameJetWithin (range J) Q₁ Q₂ y := by
    let x := (extChartAt J p).symm y
    have hxΓ := coeffDomain_face D hy hy₀
    have h := coeffDomain_source D ⟨hy, mem_range_iff.2 (by rw [hy₀])⟩
    have hx := D.source_sub h.1
    have hp' := D.native_source h.1
    rw [← h.2]
    exact ⟨metric_jet_transfer hO hΘ hx (hjets x hxΓ).1 hp',
      form_jet_transfer hA₁ hA₂ hO hΘ hx (hjets x hxΓ).2.1 hp',
      potential_jet_transfer hq₁ hq₂ hO hΘ hx (hjets x hxΓ).2.2 hp'⟩
  obtain ⟨r₁, g, g', hr₁, hr₁U, hg, hg', hgs, hgs', hgp, hgp', hre₁, hre₂, hre⟩ :=
    exists_common_signed_metrics hU ha hG₁ hG₂ hsym₁ hsym₂ hpos₁ hpos₂ (fun y hy h₀ => (hj y hy h₀).1)
  obtain ⟨r₂, b, b', hr₂, _, hb, hb', heB₁, heB₂, heB⟩ :=
    exists_common_signed_extension hU ha.1 hB₁ hB₂ (fun y hy h₀ => (hj y hy h₀).2.1)
  obtain ⟨r₃, q, q', hr₃, _, hq, hq', heQ₁, heQ₂, heQ⟩ :=
    exists_common_signed_extension hU ha.1 hQ₁ hQ₂ (fun y hy h₀ => (hj y hy h₀).2.2)
  let r := min r₁ (min r₂ r₃)
  have hh₁ : Metric.ball a r ⊆ Metric.ball a r₁ := Metric.ball_subset_ball (min_le_left ..)
  have hh₂ : Metric.ball a r ⊆ Metric.ball a r₂ :=
    Metric.ball_subset_ball ((min_le_right ..).trans (min_le_left ..))
  have hh₃ : Metric.ball a r ⊆ Metric.ball a r₃ :=
    Metric.ball_subset_ball ((min_le_right ..).trans (min_le_right ..))
  let F : SignedData p Θ (Metric.ball a r) g₁ g₂ A₁ A₂ q₁ q₂ :=
    ⟨(SignedFields.mk g g' hg hg' hre₁ hre₂ hre).mono hh₁, fun y hy => hgs y (hh₁ hy),
      fun y hy => hgs' y (hh₁ hy), fun y hy => hgp y (hh₁ hy), fun y hy => hgp' y (hh₁ hy),
      (SignedFields.mk b b' hb hb' heB₁ heB₂ heB).mono hh₂,
      (SignedFields.mk q q' hq hq' heQ₁ heQ₂ heQ).mono hh₃⟩
  exact ⟨r, lt_min hr₁ (lt_min hr₂ hr₃), hh₁.trans hr₁U, ⟨F⟩⟩

end LocalCalderon.Global.N2
