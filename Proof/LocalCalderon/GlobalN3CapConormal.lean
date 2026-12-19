module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalN3CapGlue
import Proof.LocalCalderon.GlobalPatchG5Patch
import Proof.LocalCalderon.GlobalPatchMetric
public import Proof.LocalCalderon.GlobalPatchG3Green
import Proof.LocalCalderon.GaugeSufficiencyAlg
import Proof.LocalCalderon.H10Form
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalT13ExhaustiveCap
import Proof.LocalCalderon.GlobalCapVolume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry

public section

noncomputable section
namespace LocalCalderon.Global.N3
open Set MeasureTheory Bundle Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

local notation "J" => 𝓡∂ n

/-- An isometry on an open subdomain transports metric volume restricted to that
subdomain, even if its extension off of the subdomain has no regularity. -/
theorem volume_map_of_isometricOn {g : Metric n M} {g' : Metric n N}
    {μ : Measure M} {ν : Measure N} (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    {E : Set M} (hE : IsOpen E) {θ : M → N} (hθ : ContMDiffOn J J ∞ θ E)
    (hi : InjOn θ E)
    (hg : ∀ x ∈ E, ∀ v w : TangentSpace J x,
      g'.inner (θ x) (mfderiv J J θ x v) (mfderiv J J θ x w) = g.inner x v w) :
    (μ.restrict E).map θ = ν.restrict (θ '' E) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let I := 𝓡∂ (m + 1)
  let Φ : TauCeti.WithMetric g → TauCeti.WithMetric g' :=
    fun x => TauCeti.WithMetric.toWithMetric g' (θ x.ofWithMetric)
  let o : TauCeti.WithMetric g → M := TauCeti.WithMetric.ofWithMetric
  let o' : TauCeti.WithMetric g' → N := TauCeti.WithMetric.ofWithMetric
  have hmd (x : TauCeti.WithMetric g) (hx : o x ∈ E) (v : TangentSpace I x) :
      mfderiv I I Φ x v = mfderiv I I θ (o x) v := by
    have hA := TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (g := g) x
    have hB := ((hθ (o x) hx).mdifferentiableWithinAt (by simp)).mdifferentiableAt (hE.mem_nhds hx)
    have hC := TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := g') (θ (o x))
    have h1 := (HasMFDerivAt.comp x hC (HasMFDerivAt.comp x hB.hasMFDerivAt hA)).mfderiv
    change mfderiv I I Φ x v = _
    have he : mfderiv I I Φ x = _ := h1
    rw [he]
    rfl
  have hImage (T : Set M) (hT : MeasurableSet T) (hTE : T ⊆ E) :
      ν (θ '' T) = μ T := by
    have hInner (x : TauCeti.WithMetric g) (hx : x ∈ o ⁻¹' T)
        (v w : TangentSpace I x) :
        inner ℝ (mfderiv I I Φ x v) (mfderiv I I Φ x w) = inner ℝ v w := by
      rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.inner_def,
        hmd x (hTE hx), hmd x (hTE hx)]
      have he (u : TangentSpace I (Φ x).ofWithMetric) :
          mfderiv I I (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g' → N) (Φ x) u = u :=
        TauCeti.WithMetric.mfderiv_ofWithMetric_apply (Φ x) u
      have ho_at (u : TangentSpace I x) :
          mfderiv I I (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → M) x u = u :=
        TauCeti.WithMetric.mfderiv_ofWithMetric_apply x u
      erw [he, he, ho_at, ho_at]
      exact hg (o x) (hTE hx) v w
    have hInj : InjOn Φ (o ⁻¹' T) := by
      intro x hx y hy hxy
      apply TauCeti.WithMetric.ofWithMetric_injective
      exact hi (hTE hx) (hTE hy) (TauCeti.WithMetric.toWithMetric_injective _ hxy)
    have ho := TauCeti.WithMetric.measurableEmbedding_ofWithMetric (g := g)
    have ho' := TauCeti.WithMetric.measurableEmbedding_ofWithMetric (g := g')
    have hp : o' ⁻¹' (θ '' T) = Φ '' (o ⁻¹' T) := by
      ext y
      constructor
      · rintro ⟨x, hx, he⟩
        exact ⟨TauCeti.WithMetric.toWithMetric g x, hx,
          TauCeti.WithMetric.ofWithMetric_injective he⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨o x, hx, rfl⟩
    rw [hν.eq_tauCetiVolume, hμ.eq_tauCetiVolume, Cap.tauCetiVolume_eq_map,
      Cap.tauCetiVolume_eq_map, ho'.map_apply, ho.map_apply]
    change TauCeti.riemannianVolume I (TauCeti.WithMetric g') (o' ⁻¹' (θ '' T)) =
      TauCeti.riemannianVolume I (TauCeti.WithMetric g) (o ⁻¹' T)
    rw [hp]
    exact TauCeti.riemannianVolume_image_of_inner_mfderiv (I := I) (I' := I)
      (hT.preimage ho.measurable) hInj hInner rfl
  have ha := hθ.continuousOn.aemeasurable (μ := μ) hE.measurableSet
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply_of_aemeasurable ha hB, Measure.restrict_apply hB]
  have hpre : MeasurableSet (θ ⁻¹' B ∩ E) := by
    have he : Continuous (fun x : E => θ x) :=
      continuousOn_iff_continuous_domRestrict.mp hθ.continuousOn
    have hs := (MeasurableEmbedding.subtypeVal hE.measurableSet).measurableSet_image.mpr
      (hB.preimage he.measurable)
    convert hs using 1
    aesop
  rw [Measure.restrict_apply₀ (show NullMeasurableSet (θ ⁻¹' B) (μ.restrict E) from
    ha.nullMeasurable hB), ← hImage _ hpre inter_subset_right]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxB, hxE⟩, rfl⟩
    exact ⟨hxB, x, hxE, rfl⟩
  · rintro ⟨hyB, x, hxE, rfl⟩
    exact ⟨x, ⟨hyB, hxE⟩, rfl⟩

private theorem eq_at_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {K B : Set X} {x : X} (hx : x ∈ closure K) (hB : IsOpen B) (hxB : x ∈ B)
    {f g : X → Y} (hf : ContinuousOn f B) (hg : ContinuousOn g B)
    (he : EqOn f g (B ∩ K)) : f x = g x := by
  have : (𝓝[B ∩ K] x).NeBot := by
    rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hB.mem_nhds hxB))]
    exact mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique_of_eventuallyEq ((hf x hxB).mono_left (nhdsWithin_mono _ inter_subset_left))
    ((hg x hxB).mono_left (nhdsWithin_mono _ inter_subset_left))
    (he.eventuallyEq_of_mem self_mem_nhdsWithin)

/-- Coefficients agree at all interior points of the cap closure. The calculation
uses ordinary interior coordinate patches transported by the cap diffeomorphism. -/
theorem coefficients_on_interior_closure
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (S : PreEnlarged n g g' Γ Δ ι A A' q q') {x : M}
    (hx : x ∈ closure S.c₁.E) (hxi : x ∈ (J).interior M) :
    (∀ v w : TangentSpace J x,
      S.g₂.inner (S.θ x) (mfderiv J J S.θ x v) (mfderiv J J S.θ x w) = S.g₁.inner x v w) ∧
    (∀ v : TangentSpace J x, S.A₂ (S.θ x) (mfderiv J J S.θ x v) = S.A₁ x v) ∧
    S.q₂ (S.θ x) = S.q₁ x := by
  let Ie := 𝓘(ℝ, E n)
  obtain ⟨Ω, hΩ, hE, hθ, _, hΩ', hψ, hInv, _, _⟩ := S.θ_nbhd
  obtain ⟨c, hc₀, _, hcΩ⟩ := GP.exists_patch hxi hΩ (hE hx)
  let e := nbhdDiffeomorph hΩ hθ hΩ' hψ hInv
  let c' := transportPatch e c hcΩ
  let B := c.φ '' c.U
  have hxB : x ∈ B := ⟨0, c.zero_mem, hc₀⟩
  have hchain (z : E n) (hz : z ∈ c.U) (v : E n) :
      mfderiv Ie J c'.φ z v = mfderiv J J S.θ (c.φ z) (mfderiv Ie J c.φ z v) := by
    change mfderiv Ie J (S.θ ∘ c.φ) z v = _
    have hzΩ := hcΩ (mem_image_of_mem _ hz)
    have hθz := ((hθ (c.φ z) hzΩ).contMDiffAt (hΩ.mem_nhds hzΩ)).mdifferentiableAt (by simp)
    have hcz := ((c.smooth z hz).contMDiffAt (c.U.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
    rw [mfderiv_comp z hθz hcz]
    rfl
  have hψB : MapsTo c.ψ B c.U := by
    rintro _ ⟨z, hz, rfl⟩
    simpa only [c.left_inv z hz] using hz
  have hmet (i j : Fin n) : pullMetric S.g₂ c'.φ 0 i j = pullMetric S.g₁ c.φ 0 i j := by
    have h₁ := (GP.pullMetric_contDiffOn S.g₁ c i j).continuousOn.comp c.inv_smooth.continuousOn hψB
    have h₂ := (GP.pullMetric_contDiffOn S.g₂ c' i j).continuousOn.comp c.inv_smooth.continuousOn hψB
    have he := eq_at_closure hx c.isOpen_image hxB h₂ h₁ (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hy.1
      have hy' := hy.2
      simp only [Function.comp_apply, c.left_inv z hz]
      unfold pullMetric
      rw [hchain z hz, hchain z hz]
      exact S.cap_metric (c.φ z) hy' _ _)
    simpa only [Function.comp_apply, ← hc₀, c.left_inv 0 c.zero_mem] using he
  have hform (i : Fin n) : pullForm S.A₂ c'.φ 0 i = pullForm S.A₁ c.φ 0 i := by
    have h₁ := (GP.pullForm_contDiffOn c S.smooth.1 i).continuousOn.comp c.inv_smooth.continuousOn hψB
    have h₂ := (GP.pullForm_contDiffOn c' S.smooth.2.1 i).continuousOn.comp c.inv_smooth.continuousOn hψB
    have he := eq_at_closure hx c.isOpen_image hxB h₂ h₁ (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hy.1
      have hy' := hy.2
      simp only [Function.comp_apply, c.left_inv z hz]
      unfold pullForm
      rw [hchain z hz]
      exact S.cap_form (c.φ z) hy' _)
    simpa only [Function.comp_apply, ← hc₀, c.left_inv 0 c.zero_mem] using he
  have hs : Function.Surjective (mfderiv Ie J c.φ 0) :=
    LinearMap.surjective_of_injective (f := (mfderiv Ie J c.φ 0).toLinearMap)
      (GP.mfderiv_injective c c.zero_mem)
  have hpot : S.q₂ (S.θ x) = S.q₁ x :=
    eq_at_closure hx hΩ (hE hx) (S.smooth.2.2.2.continuous.comp_continuousOn hθ.continuousOn)
      S.smooth.2.2.1.continuous.continuousOn (fun y hy => S.cap_pot y hy.2)
  have haxis (v : E n) : (∑ i : Fin n, v i • axis i) = v := by
    ext k
    simp [axis, Pi.single_apply]
  let D := mfderiv Ie J c.φ 0
  let L := mfderiv J J S.θ (c.φ 0)
  have hD (v : E n) : D v = ∑ i : Fin n, v i • D (axis i) := by
    conv_lhs => rw [← haxis v]
    refine (map_sum D (fun i : Fin n => v i • (axis i : TangentSpace Ie (0 : E n))) Finset.univ).trans ?_
    exact Finset.sum_congr rfl fun i _ => D.map_smul (v i) (axis i)
  refine ⟨?_, ?_, hpot⟩
  · rw [← hc₀]
    intro v w
    obtain ⟨v, rfl⟩ := hs v
    obtain ⟨w, rfl⟩ := hs w
    -- Expand both bilinear forms in the Euclidean coordinate basis.
    have he (i j : Fin n) :
        S.g₂.inner (S.θ (c.φ 0))
          (mfderiv J J S.θ (c.φ 0) (mfderiv Ie J c.φ 0 (axis i)))
          (mfderiv J J S.θ (c.φ 0) (mfderiv Ie J c.φ 0 (axis j))) =
        S.g₁.inner (c.φ 0) (mfderiv Ie J c.φ 0 (axis i)) (mfderiv Ie J c.φ 0 (axis j)) := by
      have h := hmet i j
      unfold pullMetric at h
      rwa [hchain 0 c.zero_mem, hchain 0 c.zero_mem] at h
    change S.g₂.inner (S.θ (c.φ 0)) (L (D v)) (L (D w)) =
      S.g₁.inner (c.φ 0) (D v) (D w)
    rw [hD v, hD w]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, L, D, he]
  · rw [← hc₀]
    intro v
    obtain ⟨v, rfl⟩ := hs v
    have he (i : Fin n) :
        S.A₂ (S.θ (c.φ 0)) (mfderiv J J S.θ (c.φ 0) (mfderiv Ie J c.φ 0 (axis i))) =
        S.A₁ (c.φ 0) (mfderiv Ie J c.φ 0 (axis i)) := by
      have h := hform i
      unfold pullForm at h
      rwa [hchain 0 c.zero_mem] at h
    change S.A₂ (S.θ (c.φ 0)) (L (D v)) = S.A₁ (c.φ 0) (D v)
    rw [hD v]
    simp only [map_sum, map_smul, L, D, he]

local notation "Cc" => 𝓘(ℝ, ℂ)

private theorem integrand_covariant
    (g : Metric n M) (g' : Metric n N) (A : Form n M) (A' : Form n N)
    (q u v : M → ℂ) (q' u' v' : N → ℂ) (Du : Form n M) (Du' : Form n N)
    (x : M) (y : N) (L : TangentSpace J x →L[ℝ] TangentSpace J y)
    (hg : ∀ z w, g'.inner y (L z) (L w) = g.inner x z w)
    (hA : ∀ z, A' y (L z) = A x z) (hq : q' y = q x)
    (hu : u' y = u x) (hv : v' y = v x)
    (hDu : ∀ z, Du' y (L z) = Du x z)
    (hDv : ∀ z, mfderiv J Cc v' y (L z) = mfderiv J Cc v x z) :
    GP.greenIntegrand g' A' q' u' Du' v' y = GP.greenIntegrand g A q u Du v x := by
  let α := Du' y + (Complex.I * u' y) • A' y
  let β := (show TangentSpace J y →L[ℝ] ℂ from mfderiv J Cc v' y) - (Complex.I * v' y) • A' y
  have hα (z : TangentSpace J y) : α z = Du' y z + Complex.I * A' y z * u' y := by
    simp only [α, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hβ (z : TangentSpace J y) : β z = (show ℂ from mfderiv J Cc v' y z) - Complex.I * A' y z * v' y := by
    let Dv' : TangentSpace J y →L[ℝ] ℂ := mfderiv J Cc v' y
    change (Dv' - (Complex.I * v' y) • A' y) z = Dv' z - _
    rw [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hc := contraction_conformal g g' x y L 1 one_pos
    (fun z w => by simpa only [one_mul] using hg z w) α β
  unfold GP.greenIntegrand
  simp only [hq, hu, hv]
  congr 1
  simpa only [Complex.ofReal_one, inv_one, one_mul, ContinuousLinearMap.comp_apply,
    hα, hβ, hA, hDu, hDv, hu, hv] using hc

private theorem integrand_eq_atlas {m : ℕ}
    {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace (m + 1)) P]
    [IsManifold (𝓡∂ (m + 1)) ∞ P] [MeasurableSpace P] [BorelSpace P] [T2Space P] [CompactSpace P] (𝒜 : FinAtlas (m + 1) P)
    (g : Metric (m + 1) P) (A : Form (m + 1) P) (q u v : P → ℂ)
    (Du : Form (m + 1) P) (x : P) :
    GP.greenIntegrand g A q u Du v x =
      𝒜.Epw g A q x (𝒜.jet u Du x) (𝒜.jet v (dform v) x) := by
  have h := 𝒜.contraction_sel g x (Du x + (Complex.I * u x) • A x)
    (dform v x - (Complex.I * v x) • A x)
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul] at h
  unfold GP.greenIntegrand FinAtlas.Epw FinAtlas.Ac FinAtlas.jet
  simp only [jetAt_none, jetAt_some]
  congr 1
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change _ * (_ + _ * _ * _) * (dform v x (basisAt x j) - _) = _
    ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

private theorem integrable_smooth_greenIntegrand
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q u v : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hu : ContMDiff J Cc ∞ u) (hv : ContMDiff J Cc ∞ v) :
    Integrable (GP.greenIntegrand g A q u (dform u) v) μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := M)
  have hq' : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨Λ, hc⟩ := 𝒜.exists_coeffs g hA hq'
  have h1 := 𝒜.memLp_jet (μ := μ) hu
  have h2 := 𝒜.memLp_jet (μ := μ) hv
  refine (hc.integrable_Epw (h1.toLp _) (h2.toLp _)).congr ?_
  filter_upwards [MemLp.coeFn_toLp h1, MemLp.coeFn_toLp h2] with x hx hy
  rw [hx, hy]
  exact (integrand_eq_atlas 𝒜 g A q u v (dform u) x).symm

variable [ConnectedSpace M] [ConnectedSpace N]

/-- Split the enlarged pairing into its old-domain contribution and the entire
exterior contribution. The remaining enlarged boundary has zero volume. -/
theorem pairing_split {Γ : Set M} (c : Cap n Γ) {g g' : Metric n M}
    {μ μ' : Measure M} (hμ : MetricVolume g μ) (hμ' : MetricVolume g' μ')
    (hg : CapMetric c g g') {A A' : Form n M} (hA' : SmoothForm A') (hA : CapForm c A A')
    {q q' : M → ℂ} (hq' : ContMDiff J Cc ∞ q') (hq : ∀ x, q' (c.emb x) = q x)
    {u v : M → ℂ} (hu : ContMDiff J Cc ∞ u) (hv : ContMDiff J Cc ∞ v) :
    greenPair g' μ' A' q' u (dform u) v =
      greenPair g μ A q (u ∘ c.emb)
        (fun x => (dform u (c.emb x)).comp (mfderiv J J c.emb x)) (v ∘ c.emb) +
      ∫ x in (J).interior M \ range c.emb, GP.greenIntegrand g' A' q' u (dform u) v x ∂μ' := by
  let K := GP.greenIntegrand g' A' q' u (dform u) v
  have hme := (c.smooth.continuous.isClosedEmbedding c.left_inv.injective).measurableEmbedding
  have hmap := capVolume n M c hμ hμ' hg
  have hm : MeasurableSet (range c.emb) := hme.measurableSet_range
  have hsplit := integral_add_compl hm (integrable_smooth_greenIntegrand hμ' hA' hq' hu hv)
  have hInterior : ∀ᵐ x ∂μ', x ∈ (J).interior M := by
    rw [ae_iff, show {x | x ∉ (J).interior M} = (J).boundary M from
      ModelWithCorners.compl_interior]
    exact G2.boundary_null hμ'
  have hrestrict : μ'.restrict (range c.emb)ᶜ = μ'.restrict ((J).interior M \ range c.emb) := by
    apply Measure.restrict_congr_set
    filter_upwards [hInterior] with x hx
    simp [hx]
  have hold : ∫ x in range c.emb, K x ∂μ' =
      greenPair g μ A q (u ∘ c.emb)
        (fun x => (dform u (c.emb x)).comp (mfderiv J J c.emb x)) (v ∘ c.emb) := by
    rw [hmap, hme.integral_map, GP.greenPair_eq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact integrand_covariant g g' A A' q (u ∘ c.emb) (v ∘ c.emb) q' u v
      (fun z => (dform u (c.emb z)).comp (mfderiv J J c.emb z)) (dform u)
      x (c.emb x) (mfderiv J J c.emb x) (hg x) (hA x) (hq x) rfl rfl (fun _ => rfl)
      (fun z => by
        rw [mfderiv_comp x (hv.mdifferentiableAt (by simp)) (c.smooth.mdifferentiableAt (by simp))]
        rfl)
  rw [GP.greenPair_eq]
  exact (hsplit.symm.trans (by rw [hrestrict, hold]))

/-- The pointwise magnetic contraction is symmetric when the two arguments and
the signs of the magnetic potential are exchanged. -/
theorem smooth_integrand_swap (g : Metric n M) (A : Form n M) (q u v : M → ℂ) (x : M) :
    GP.greenIntegrand g (-A) q v (dform v) u x =
      GP.greenIntegrand g A q u (dform u) v x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := M)
  rw [integrand_eq_atlas 𝒜, integrand_eq_atlas 𝒜]
  exact FinAtlas.Epw_neg_swap 𝒜 g A q x _ _

/-- The two cutoff transports yield the same exterior contribution to the
forward and transposed pairings. -/
theorem exterior_pairing_eq
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (S : PreEnlarged n g g' Γ Δ ι A A' q q')
    {u a : M → ℂ} {v b : N → ℂ}
    (hu : ContMDiff J Cc ∞ u) (ha : ContMDiff J Cc ∞ a)
    (hv : ContMDiff J Cc ∞ v) (hb : ContMDiff J Cc ∞ b)
    (haθ : a =ᶠ[𝓝ˢ (closure S.c₁.E)] v ∘ S.θ)
    (hbθ : b =ᶠ[𝓝ˢ (closure S.c₂.E)] u ∘ S.θinv) :
    (∫ x in (J).interior M \ range S.c₁.emb,
      GP.greenIntegrand S.g₁ S.A₁ S.q₁ u (dform u) a x ∂S.μ₁) =
    (∫ y in (J).interior N \ range S.c₂.emb,
      GP.greenIntegrand S.g₂ (-S.A₂) S.q₂ v (dform v) b y ∂S.μ₂) := by
  let D := (J).interior M \ range S.c₁.emb
  let D' := (J).interior N \ range S.c₂.emb
  have hDi : D ⊆ (J).interior M := sdiff_subset
  have hDcl : D ⊆ closure S.c₁.E := Cap.exterior_subset_closure S.c₁
  have hD : IsOpen D := ((J).isOpen_interior (n := ∞) (by simp)).sdiff
    (isCompact_range S.c₁.smooth.continuous).isClosed
  obtain ⟨Ω, hΩ, hE, hθ, hi, hΩ', hψ, hInv, _, hCap⟩ := S.θ_nbhd
  have hDΩ := hDcl.trans hE
  have hcl := image_closure_cap hΩ hE hθ.continuousOn
  rw [hCap] at hcl
  have hD' : S.θ '' D = D' := image_fullExterior S
  have hmap := volume_map_of_isometricOn S.vol₁ S.vol₂ hD (hθ.mono hDΩ)
    (hi.mono hDΩ) (fun x hx => (coefficients_on_interior_closure S (hDcl hx) (hDi hx)).1)
  rw [hD'] at hmap
  let K := GP.greenIntegrand S.g₂ S.A₂ S.q₂ b (dform b) v
  have hK : Integrable K S.μ₂ := integrable_smooth_greenIntegrand S.vol₂ S.smooth.2.1
    S.smooth.2.2.2 hb hv
  calc
    _ = ∫ x in D, K (S.θ x) ∂S.μ₁ := by
      refine setIntegral_congr_fun hD.measurableSet fun x hx => ?_
      have hxΩ := hDΩ hx
      have hxC := hDcl hx
      have hyC : S.θ x ∈ closure S.c₂.E := hcl ▸ mem_image_of_mem _ hxC
      have haLoc := haθ.filter_mono (nhds_le_nhdsSet hxC)
      have hbLoc := hbθ.filter_mono (nhds_le_nhdsSet hyC)
      have hθx := ((hθ x hxΩ).contMDiffAt (hΩ.mem_nhds hxΩ)).mdifferentiableAt (by simp)
      have haD := haLoc.mfderiv_eq (I := J) (I' := Cc)
      rw [mfderiv_comp x (hv.mdifferentiableAt (by simp)) hθx] at haD
      have hbComp : b ∘ S.θ =ᶠ[𝓝 x] u := by
        filter_upwards [hθx.continuousAt.preimage_mem_nhds hbLoc, hΩ.mem_nhds hxΩ] with z hz hzΩ
        change b (S.θ z) = u (S.θinv (S.θ z)) at hz
        exact hz.trans (congrArg u (hInv hzΩ))
      have hbD := hbComp.mfderiv_eq (I := J) (I' := Cc)
      rw [mfderiv_comp x (hb.mdifferentiableAt (by simp)) hθx] at hbD
      obtain ⟨hgi, hAi, hqi⟩ := coefficients_on_interior_closure S hxC (hDi hx)
      exact (integrand_covariant S.g₁ S.g₂ S.A₁ S.A₂ S.q₁ u a S.q₂ b v (dform u) (dform b)
        x (S.θ x) (mfderiv J J S.θ x) hgi hAi hqi hbComp.eq_of_nhds
        haLoc.eq_of_nhds.symm (DFunLike.congr_fun hbD)
        (fun z => (DFunLike.congr_fun haD z).symm)).symm
    _ = ∫ y in D', K y ∂S.μ₂ := by
      rw [← hmap, integral_map ((hθ.mono hDΩ).continuousOn.aemeasurable hD.measurableSet)]
      exact hmap.symm ▸ hK.restrict.aestronglyMeasurable
    _ = _ := integral_congr_ae (Eventually.of_forall fun y =>
      (smooth_integrand_swap S.g₂ S.A₂ S.q₂ b v y).symm)

end LocalCalderon.Global.N3
