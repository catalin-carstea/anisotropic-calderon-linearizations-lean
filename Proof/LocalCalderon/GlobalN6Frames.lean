module

public import Proof.LocalCalderon.GlobalN7MatchBoundary
import Proof.LocalCalderon.GlobalL1Interior
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalN7ClosedGraph
import Proof.LocalCalderon.GlobalT9FieldCoordinates
import Proof.LocalCalderon.GlobalN6ContactGeometry
import Proof.LocalCalderon.GlobalN7BoundaryJets

public section

namespace LocalCalderon.Global

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- Match the precise first jets of the actual responses, using the
representation formula to identify the smooth Dirichlet solution. -/
theorem n6_response_jets (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ}
    (hq : ContMDiff J Cc ∞ q) (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    (K : M × M → ℂ)
    (hK : ∀ F : M → ℂ, MemLp F 2 μ → ∀ u Du, WeakDirichlet g μ A q u Du F →
      u =ᵐ[μ] fun x => ∫ y, K (x, y) * F y ∂μ)
    {V : Set M} (hV : IsOpen V) (hVne : V.Nonempty) (hVi : closure V ⊆ (J).interior M)
    {p : M} (hp : p ∈ (J).interior M) (v : ℂ) (dv : Fin n → ℂ) :
    ∃ F : supportedSmoothScalars n M V, (R F : M → ℂ) p = v ∧
      ∀ i, pd p (R F) i (extChartAt J p p) = dv i := by
  classical
  obtain ⟨f, w, hf, hfV, hw, hW, heval⟩ :=
    interior_jet_evaluation hn hμ hA hq hinj hV hVne hVi {p}
      (by simpa using hp) (fun _ => v) (fun _ => dv)
  let F : smoothScalars n M := ⟨f, hf⟩
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : μ.IsOpenPosMeasure := ⟨fun U hU hUne => (hμ.pos_of_isOpen hU hUne).ne'⟩
  have hfLp : MemLp f 2 μ := hf.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hEq : (R F : M → ℂ) = w := ((R F).2.continuous.ae_eq_iff_eq μ hw.continuous).1
    ((hK f hfLp _ _ (hR F)).trans (hK f hfLp _ _ hW).symm)
  refine ⟨⟨F, hfV⟩, ?_⟩
  change (R F : M → ℂ) p = v ∧ ∀ i, pd p (R F) i (extChartAt J p p) = dv i
  rw [hEq]
  exact heval p (Finset.mem_singleton_self p)

variable {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
  {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
  {S : PreEnlarged n g g' Γ Δ ι A A' q q'} {C : N4Candidate S}

/-- Prescribed forward and transpose jets at a touching point are attained by
paired sources carried by a common relatively compact source set. -/
theorem n6_paired_jets (D : N7MatchedResponses C) (hn : 2 ≤ n)
    {G : M × M → ℂ} (hG : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G)
    {V : Set M} (hV : IsOpen V) (hVne : V.Nonempty) (hVcap : closure V ⊆ S.c₁.E)
    {p : M} (hp : p ∈ (J).interior M) (v : ℂ) (dv : Fin n → ℂ) :
    let u (f : N7MatchedTest S) (x : M) := (D.t₁ x : ℂ) * (D.u₁ f : M → ℂ) x
    let w (f : N7MatchedTest S) (x : M) := (D.t₁ x : ℂ) * (D.v₁ f : M → ℂ) x
    (∃ f : N7MatchedTest S, tsupport (f.F₁ : M → ℂ) ⊆ V ∧ u f p = v ∧
      ∀ i, pd p (u f) i (extChartAt J p p) = dv i) ∧
    (∃ f : N7MatchedTest S, tsupport (f.F₁ : M → ℂ) ⊆ V ∧ w f p = v ∧
      ∀ i, pd p (w f) i (extChartAt J p p) = dv i) := by
  dsimp only
  have hVi := hVcap.trans S.c₁.E_interior
  have hVC := subset_closure.trans hVcap
  have hA : SmoothForm (-S.A₁) := fun p i => (S.smooth.1 p i).neg
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  have hqLp : MemLp S.q₁ ⊤ S.μ₁ := S.smooth.2.2.1.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hinj := (dirichlet_solvable n M S.vol₁ S.smooth.1 hqLp S.inj₁).1
  constructor
  · obtain ⟨R, hR, hmatch⟩ := D.forward₁
    obtain ⟨F, he, hjet⟩ := n6_response_jets hn S.vol₁ S.smooth.1 S.smooth.2.2.1 S.inj₁
      R hR G hG.forward hV hVne hVi hp v dv
    obtain ⟨f, hf⟩ := n4_source_pair_left S ⟨F.1, F.2.trans hVC⟩
    have hu := funext (hmatch f)
    rw [hf] at hu
    exact ⟨f, by rw [hf]; exact F.2, (congrFun hu p).symm.trans he,
      fun i => by rw [← hu]; exact hjet i⟩
  · obtain ⟨R, hR, hmatch⟩ := D.transpose₁
    obtain ⟨F, he, hjet⟩ := n6_response_jets hn S.vol₁ hA S.smooth.2.2.1 hinj
      R hR (fun z => G (z.2, z.1)) hG.transpose hV hVne hVi hp v dv
    obtain ⟨f, hf⟩ := n4_source_pair_left S ⟨F.1, F.2.trans hVC⟩
    have hu := funext (hmatch f)
    rw [hf] at hu
    exact ⟨f, by rw [hf]; exact F.2, (congrFun hu p).symm.trans he,
      fun i => by rw [← hu]; exact hjet i⟩


omit [NeZero n] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [MeasurableSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] [MeasurableSpace N] in
/-- Only nonzero evaluations at the two interior limit points are needed to
carry exact proportionality to the limit. -/
theorem n6_limit_scaled {T : Type*} {W : Set M} {Φ : M → N} {a : M → ℂ}
    {u₁ : T → M → ℂ} {u₂ : T → N → ℂ} (hu₁ : ∀ f, Continuous (u₁ f))
    (hu₂ : ∀ f, Continuous (u₂ f)) (he : ∀ x ∈ W, ∀ f, u₁ f x = a x * u₂ f (Φ x))
    {p : M} {q : N} (hcl : p ∈ closure W) (hlim : Tendsto Φ (𝓝[W] p) (𝓝 q))
    (h₁ : ∃ f, u₁ f p ≠ 0) (h₂ : ∃ f, u₂ f q ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f, u₁ f p = c * u₂ f q := by
  have : NeBot (𝓝[W] p) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  obtain ⟨g, hg⟩ := h₂
  have hDet (f : T) : u₁ f p * u₂ g q = u₁ g p * u₂ f q := by
    have h₂f : Tendsto (u₂ f) (𝓝 q) (𝓝 (u₂ f q)) := (hu₂ f).continuousAt
    have h₂g : Tendsto (u₂ g) (𝓝 q) (𝓝 (u₂ g q)) := (hu₂ g).continuousAt
    have h₁f : Tendsto (u₁ f) (𝓝[W] p) (𝓝 (u₁ f p)) := (hu₁ f).continuousAt.continuousWithinAt
    have h₁g : Tendsto (u₁ g) (𝓝[W] p) (𝓝 (u₁ g p)) := (hu₁ g).continuousAt.continuousWithinAt
    have heq : (fun x => u₁ f x * u₂ g (Φ x)) =ᶠ[𝓝[W] p] fun x => u₁ g x * u₂ f (Φ x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [he x hx f, he x hx g]
      ring
    exact tendsto_nhds_unique (h₁f.mul (h₂g.comp hlim))
      ((h₁g.mul (h₂f.comp hlim)).congr' heq.symm)
  let c := u₁ g p / u₂ g q
  have hc (f : T) : u₁ f p = c * u₂ f q := by
    dsimp [c]
    rw [div_mul_eq_mul_div, eq_div_iff hg]
    exact hDet f
  obtain ⟨f, hf⟩ := h₁
  exact ⟨c, fun h => hf (by rw [hc f, h, zero_mul]), hc⟩


local notation "Rr" => 𝓘(ℝ, ℝ)

/-- The conformal relation for a matched ratio extends to the limit through
continuous metric lengths and the limiting gauge product. Raising the squared
length to the dimension-dependent power avoids choosing a root at the limit. -/
theorem n6_ratio_noncritical_at_limit
    (hn : 3 ≤ n) {p : M} {qstar : N} (hp : p ∈ closure C.W)
    (hlim : Tendsto C.map (𝓝[C.W] p) (𝓝 qstar))
    {s : M → ℝ} {t : ℝ} (ht : Tendsto s (𝓝[C.W] p) (𝓝 t))
    (hs : ∀ᶠ x in 𝓝[C.W] p, s x = (C.a x * C.b x).re)
    {r₁ : M → ℝ} {r₂ : N → ℝ} (hr₁ : ContMDiff J Rr ∞ r₁)
    (hr₂ : ContMDiff J Rr ∞ r₂)
    (he : ∀ᶠ x in 𝓝[C.W] p, r₁ =ᶠ[𝓝 x] r₂ ∘ C.map)
    (hnc : mfderiv J Rr r₁ p ≠ 0) :
    mfderiv J Rr r₂ qstar ≠ 0 := by
  have h₂ : 2 ≤ n := by omega
  have : NeBot (𝓝[C.W] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hpow : ∀ᶠ x in 𝓝[C.W] p, n7GradSq S.g₁ r₁ x ^ (n - 2) =
      s x ^ 2 * n7GradSq S.g₂ r₂ (C.map x) ^ (n - 2) := by
    filter_upwards [self_mem_nhdsWithin, hs, he] with x hx hxS hxR
    obtain ⟨c, _, hc, hxc⟩ :=
      n7_gradSq_scale_of_match h₂ C hx hr₁.contMDiffAt hr₂.contMDiffAt hxR
    rw [hxc, mul_pow, hc, hxS]
  have ha : Tendsto (n7GradSq S.g₁ r₁) (𝓝[C.W] p) (𝓝 (n7GradSq S.g₁ r₁ p)) :=
    (n7_gradSq_smooth S.g₁ hr₁).continuous.continuousAt.continuousWithinAt
  have hb : Tendsto (n7GradSq S.g₂ r₂) (𝓝 qstar) (𝓝 (n7GradSq S.g₂ r₂ qstar)) :=
    (n7_gradSq_smooth S.g₂ hr₂).continuous.continuousAt
  have eq : n7GradSq S.g₁ r₁ p ^ (n - 2) = t ^ 2 * n7GradSq S.g₂ r₂ qstar ^ (n - 2) :=
    tendsto_nhds_unique (ha.pow _) (((ht.pow _).mul ((hb.comp hlim).pow _)).congr' (hpow.mono fun _ h => h.symm))
  intro hzero
  have hgrad : n7GradSq S.g₂ r₂ qstar = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    change S.g₂.inner qstar (grad S.g₂ r₂ qstar) (grad S.g₂ r₂ qstar) = 0
    rw [inner_grad_left, hzero, zero_apply]
    rfl
  have hpne : n - 2 ≠ 0 := by omega
  rw [hgrad, zero_pow hpne, mul_zero] at eq
  exact (pow_pos (n7_gradSq_pos S.g₁ hnc) _).ne' eq


omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N]
  [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N] in
/-- Once the matching observables are coordinates at both limit points, the
closed-graph limit makes the identification the identity in a common ball. -/
theorem n6_align_ratio_charts (c : CoordPatch n M) (d : CoordPatch n N)
    {W : Set M} {Φ : M → N} (hlim : Tendsto Φ (𝓝[W] (c.φ 0)) (𝓝 (d.φ 0)))
    {r₁ : Fin n → M → ℝ} {r₂ : Fin n → N → ℝ}
    (hr₁ : ∀ y ∈ (c.U : Set (E n)), ∀ i, r₁ i (c.φ y) = y i)
    (hr₂ : ∀ y ∈ (d.U : Set (E n)), ∀ i, r₂ i (d.φ y) = y i)
    (hr : ∀ᶠ x in 𝓝[W] (c.φ 0), ∀ i, r₁ i x = r₂ i (Φ x)) :
    ∃ δ > (0 : ℝ), _root_.Metric.closedBall (0 : E n) δ ⊆ (c.U : Set (E n)) ∩ d.U ∧
      ∀ y ∈ _root_.Metric.closedBall (0 : E n) δ, c.φ y ∈ W → Φ (c.φ y) = d.φ y := by
  have htarget : d.φ '' (d.U : Set (E n)) ∈ 𝓝 (d.φ 0) :=
    d.isOpen_image.mem_nhds (mem_image_of_mem d.φ d.zero_mem)
  have hT : ∀ᶠ x in 𝓝[W] (c.φ 0), Φ x ∈ d.φ '' (d.U : Set (E n)) := hlim htarget
  have hE : ∀ᶠ x in 𝓝[W] (c.φ 0), Φ x ∈ d.φ '' (d.U : Set (E n)) ∧
      ∀ i, r₁ i x = r₂ i (Φ x) := hT.and hr
  rw [eventually_nhdsWithin_iff] at hE
  have hφ := c.smooth.continuousOn.continuousAt (c.U.isOpen.mem_nhds c.zero_mem)
  have hCD : ∀ᶠ y : E n in 𝓝 0, y ∈ (c.U : Set (E n)) ∩ d.U :=
    (c.U.isOpen.inter d.U.isOpen).mem_nhds ⟨c.zero_mem, d.zero_mem⟩
  have hDomain : ∀ᶠ y : E n in 𝓝 (0 : E n), y ∈ (c.U : Set (E n)) ∩ d.U ∧
      (c.φ y ∈ W → Φ (c.φ y) ∈ d.φ '' (d.U : Set (E n)) ∧
        ∀ i, r₁ i (c.φ y) = r₂ i (Φ (c.φ y))) :=
    hCD.and (hφ.tendsto hE)
  obtain ⟨r, hrpos, hrball⟩ := _root_.Metric.mem_nhds_iff.mp hDomain
  have hball := (_root_.Metric.closedBall_subset_ball (half_lt_self hrpos)).trans hrball
  refine ⟨r / 2, half_pos hrpos, fun y hy => (hball hy).1, fun y hy hyW => ?_⟩
  obtain ⟨⟨z, hz, he⟩, hratio⟩ := (hball hy).2 hyW
  have etc (i : Fin n) : y i = z i := by
    rw [← hr₁ y (hball hy).1.1 i, hratio i, ← he, hr₂ z hz i]
  have hyz : y = z := by ext i; exact etc i
  exact he.symm.trans (congrArg d.φ hyz.symm)


local notation "Ie" => 𝓘(ℝ, E n)

private theorem n6_mfderiv_observable_comp {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]
    {r : X → E n} (hr : ContMDiff J Ie ∞ r) (ℓ : E n →L[ℝ] ℝ) (x : X) :
    mfderiv J Rr (ℓ ∘ r) x = ℓ.comp (mfderiv J Ie r x) := by
  have hℓ : ContMDiff Ie Rr ∞ ℓ := ℓ.contDiff.contMDiff
  rw [mfderiv_comp x (hℓ.mdifferentiableAt (by simp))
    (hr.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ℓ.fderiv]
  rfl

/-- Independence of the first ratio frame forces independence of the second
one by applying noncriticality transport to every real linear combination. -/
theorem n6_ratio_rank_at_limit
    (hn : 3 ≤ n) {p : M} {qstar : N} (hp : p ∈ closure C.W)
    (hlim : Tendsto C.map (𝓝[C.W] p) (𝓝 qstar))
    {s : M → ℝ} {t : ℝ} (ht : Tendsto s (𝓝[C.W] p) (𝓝 t))
    (hs : ∀ᶠ x in 𝓝[C.W] p, s x = (C.a x * C.b x).re)
    {r₁ : M → E n} {r₂ : N → E n} (hr₁ : ContMDiff J Ie ∞ r₁)
    (hr₂ : ContMDiff J Ie ∞ r₂)
    (he : ∀ᶠ x in 𝓝[C.W] p, r₁ =ᶠ[𝓝 x] r₂ ∘ C.map)
    (h₁ : Function.Injective (mfderiv J Ie r₁ p)) :
    Function.Injective (mfderiv J Ie r₂ qstar) := by
  let D₁ : E n →L[ℝ] E n := mfderiv J Ie r₁ p
  let D₂ : E n →L[ℝ] E n := mfderiv J Ie r₂ qstar
  have hs₁ : Function.Surjective D₁ := LinearMap.surjective_of_injective (f := D₁.toLinearMap) h₁
  have hTransport (ℓ : E n →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) : ℓ.comp D₂ ≠ 0 := by
    have hD₁ : ℓ.comp D₁ ≠ 0 := by
      intro hzero
      apply hℓ
      ext y
      obtain ⟨x, rfl⟩ := hs₁ y
      exact DFunLike.congr_fun hzero x
    have heℓ := he.mono fun x hx => hx.fun_comp ℓ
    have htℓ := n6_ratio_noncritical_at_limit hn hp hlim ht hs
      (ℓ.contDiff.contMDiff.comp hr₁) (ℓ.contDiff.contMDiff.comp hr₂) heℓ
      ((n6_mfderiv_observable_comp hr₁ ℓ p).symm ▸ hD₁)
    exact (n6_mfderiv_observable_comp hr₂ ℓ qstar) ▸ htℓ
  change Function.Injective D₂.toLinearMap
  apply LinearMap.injective_iff_surjective.mpr
  apply LinearMap.dualMap_injective_iff.mp
  intro u v huv
  by_contra hne
  let ℓ : E n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (u - v)
  have hℓ : ℓ ≠ 0 := by
    intro hz
    have heq : (LinearMap.toContinuousLinearMap (u - v) : E n →L[ℝ] ℝ) =
        LinearMap.toContinuousLinearMap 0 := hz.trans (map_zero _).symm
    exact (sub_ne_zero.mpr hne) (LinearMap.toContinuousLinearMap.injective heq)
  apply hTransport ℓ hℓ
  ext x
  change ℓ (D₂ x) = 0
  change (u - v) (D₂ x) = 0
  change u (D₂ x) - v (D₂ x) = 0
  exact sub_eq_zero.mpr (DFunLike.congr_fun huv x)


/-- Coordinate primitives from a nonsingular vector of smooth observables. -/
theorem n6_ratioChart_of_rank {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]
    {p : X} {O : Set X} (hO : IsOpen O) (hpO : p ∈ O) (hp : p ∈ (J).interior X)
    {r : X → E n} (hr : ContMDiff J Ie ∞ r) (h0 : r p = 0)
    (hRank : Function.Injective (mfderiv J Ie r p)) :
    ∃ c : CoordPatch n X, c.φ 0 = p ∧ c.φ '' (c.U : Set (E n)) ⊆ O ∧
      ∀ y ∈ (c.U : Set (E n)), r (c.φ y) = y := by
  let u (i : Fin n) : X → ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ r
  have hu (i : Fin n) : ContMDiff J Rr ∞ (u i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff).comp hr
  have hinj : Function.Injective (fun v : TangentSpace J p => fun i => mfderiv J Rr (u i) p v) := by
    intro v w h
    let D : E n →L[ℝ] E n := mfderiv J Ie r p
    apply (show Function.Injective D from hRank)
    apply PiLp.ext
    intro i
    have hE := congrFun h i
    simp only [u, n6_mfderiv_observable_comp hr, ContinuousLinearMap.comp_apply,
      ] at hE
    exact hE
  obtain ⟨c, hc, hsub, he⟩ := exists_coordPatch_of_differentials hO hpO hp u hu hinj
  refine ⟨c, hc, hsub, fun y hy => ?_⟩
  ext i
  have h := he y hy i
  change r (c.φ y) i = y i + r p i at h
  simpa only [h0, PiLp.zero_apply, add_zero] using h

/-- The prescribed coordinate columns of the preferred-chart jet give full
rank of the differential of the observable vector. -/
theorem n6_ratio_rank_of_jet {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]
    {p : X} {r : X → E n} (hr : ContMDiff J Ie ∞ r)
    (hjet : ∀ i j, fderivWithin ℝ ((fun x => r x i) ∘ (extChartAt J p).symm)
      (range J) (extChartAt J p p) (axis j) = if i = j then 1 else 0) :
    Function.Injective (mfderiv J Ie r p) := by
  let e := extChartAt J p
  let z := e p
  have hp := mem_extChartAt_source (I := J) p
  have hz := e.map_source hp
  have hzJ := extChartAt_target_subset_range p hz
  let D : E n →L[ℝ] E n := mfderiv J Ie r p
  let T : E n →L[ℝ] E n := mfderivWithin Ie J e.symm (range J) z
  have hT (i j : Fin n) : D (T (axis j)) i = if i = j then 1 else 0 := by
    let ℓ := EuclideanSpace.proj (𝕜 := ℝ) i
    let u := ℓ ∘ r
    have hu : ContMDiff J Rr ∞ u := ℓ.contDiff.contMDiff.comp hr
    have hu' : MDifferentiableAt J Rr u (e.symm z) := by
      rw [e.left_inv hp]
      exact hu.mdifferentiableAt (by simp)
    have he := mfderiv_comp_mfderivWithin z hu' (mdifferentiableWithinAt_extChartAt_symm hz)
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr ((J).uniqueDiffOn z hzJ))
    rw [mfderivWithin_eq_fderivWithin] at he
    have hh := DFunLike.congr_fun he (axis j)
    change fderivWithin ℝ (u ∘ e.symm) (range J) z (axis j) =
      mfderiv J Rr u (e.symm z) (T (axis j)) at hh
    rw [e.left_inv hp, n6_mfderiv_observable_comp hr ℓ p] at hh
    exact hh.symm.trans (hjet i j)
  change Function.Injective D.toLinearMap
  apply LinearMap.injective_iff_surjective.mpr
  intro y
  refine ⟨∑ i : Fin n, y i • T (axis i), ?_⟩
  change D (∑ i : Fin n, y i • T (axis i)) = y
  rw [map_sum]
  ext j
  simp [map_smul, hT]


/-- The other limit point is also outside the cap. This only needs the
continuous inverse of the cap identification and injectivity on the match. -/
theorem n6_target_limit_outside_cap {p : M} {qstar : N}
    (hp : p ∈ closure C.W) (hout : p ∉ C.W)
    (hlim : Tendsto C.map (𝓝[C.W] p) (𝓝 qstar)) : qstar ∉ S.c₂.E := by
  intro hq
  have : NeBot (𝓝[C.W] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
  obtain ⟨O, hO, hEO, _, _, hIm, hCont, hInv, _, hCap⟩ := S.θ_nbhd
  obtain ⟨x₀, hx₀, hx₀q⟩ := show qstar ∈ S.θ '' S.c₁.E by rwa [hCap]
  have hqO : qstar ∈ S.θ '' O :=
    ⟨x₀, hEO (subset_closure hx₀), hx₀q⟩
  have htθ : Tendsto S.θinv (𝓝 qstar) (𝓝 (S.θinv qstar)) :=
    (hCont.continuousOn.continuousAt (hIm.mem_nhds hqO)).tendsto
  have hcap : ∀ᶠ x in 𝓝[C.W] p, C.map x ∈ S.c₂.E :=
    hlim (S.c₂.isOpen_E.mem_nhds hq)
  have he : S.θinv ∘ C.map =ᶠ[𝓝[C.W] p] id := by
    filter_upwards [self_mem_nhdsWithin, hcap] with x hx hxC
    obtain ⟨y, hy, hyx⟩ := show C.map x ∈ S.θ '' S.c₁.E by rwa [hCap]
    have hΦ := (C.matchOn.on_cap y hy).1
    have hyEq : y = x := C.matchOn.injOn (C.matchOn.cap_sub hy) hx (hΦ.trans hyx)
    change S.θinv (C.map x) = x
    rw [← hyx, hInv (hEO (subset_closure hy)), hyEq]
  have hpT : Tendsto id (𝓝[C.W] p) (𝓝 p) := nhdsWithin_le_nhds
  have hpq : S.θinv qstar = p :=
    tendsto_nhds_unique (htθ.comp hlim) (hpT.congr' he.symm)
  have hp₀ : p = x₀ := by rw [← hpq, ← hx₀q, hInv (hEO (subset_closure hx₀))]
  exact hout (hp₀.symm ▸ C.matchOn.cap_sub hx₀)


/-- Nonzero references recover the limiting gauge product as a strictly
positive real number. -/
theorem n6_reference_product_limit {p : M} {qstar : N} (hp : p ∈ closure C.W)
    (hlim : Tendsto C.map (𝓝[C.W] p) (𝓝 qstar))
    {k₁ l₁ : M → ℂ} {k₂ l₂ : N → ℂ}
    (hk₁ : Continuous k₁) (hl₁ : Continuous l₁) (hk₂ : Continuous k₂) (hl₂ : Continuous l₂)
    (hk₁p : k₁ p = 1) (hl₁p : l₁ p = 1) (hk₂q : k₂ qstar ≠ 0) (hl₂q : l₂ qstar ≠ 0)
    (hk : ∀ x ∈ C.W, k₁ x = C.a x * k₂ (C.map x))
    (hl : ∀ x ∈ C.W, l₁ x = C.b x * l₂ (C.map x)) :
    let z := (k₂ qstar * l₂ qstar)⁻¹
    0 < z.re ∧ z.im = 0 ∧ Tendsto (fun x => (C.a x * C.b x).re) (𝓝[C.W] p) (𝓝 z.re) ∧
      k₂ qstar * l₂ qstar / (‖k₂ qstar * l₂ qstar‖ : ℂ) = 1 := by
  dsimp only
  let z := (k₂ qstar * l₂ qstar)⁻¹
  have := mem_closure_iff_nhdsWithin_neBot.mp hp
  have h₁ : Tendsto (fun x => k₁ x * l₁ x) (𝓝[C.W] p) (𝓝 (k₁ p * l₁ p)) :=
    (hk₁.mul hl₁).continuousAt.continuousWithinAt
  have h₂ : Tendsto (fun y => k₂ y * l₂ y) (𝓝 qstar) (𝓝 (k₂ qstar * l₂ qstar)) :=
    (hk₂.mul hl₂).continuousAt
  have hden : ∀ᶠ x in 𝓝[C.W] p, k₂ (C.map x) * l₂ (C.map x) ≠ 0 :=
    (h₂.comp hlim) (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds (mul_ne_zero hk₂q hl₂q))
  have ht := h₁.div (h₂.comp hlim) (mul_ne_zero hk₂q hl₂q)
  rw [hk₁p, hl₁p, one_mul, one_div] at ht
  have he : ∀ᶠ x in 𝓝[C.W] p, k₁ x * l₁ x / (k₂ (C.map x) * l₂ (C.map x)) = C.a x * C.b x := by
    filter_upwards [self_mem_nhdsWithin, hden] with x hx hdn
    rw [hk x hx, hl x hx]
    apply (div_eq_iff hdn).mpr
    ring
  have hab : Tendsto (fun x => C.a x * C.b x) (𝓝[C.W] p) (𝓝 z) := ht.congr' he
  have hRe : Tendsto (fun x => (C.a x * C.b x).re) (𝓝[C.W] p) (𝓝 z.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hab
  have hIm : Tendsto (fun x => (C.a x * C.b x).im) (𝓝[C.W] p) (𝓝 z.im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hab
  have hzIm : z.im = 0 := by
    refine tendsto_nhds_unique hIm (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (C.matchOn.pos x hx).2.2.2.symm
  have hzNonneg : 0 ≤ z.re := by
    apply isClosed_Ici.mem_of_tendsto hRe
    filter_upwards [self_mem_nhdsWithin (s := C.W) (a := p)] with x hx
    exact (C.matchOn.pos x hx).2.2.1.le
  have hzne : z ≠ 0 := inv_ne_zero (mul_ne_zero hk₂q hl₂q)
  have hzRe : 0 < z.re := lt_of_le_of_ne hzNonneg (fun he => hzne (Complex.ext he.symm hzIm))
  have hzR : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hzIm)
  have hz₃ : k₂ qstar * l₂ qstar = ((z.re)⁻¹ : ℝ) := by
    rw [Complex.ofReal_inv, ← hzR]
    exact (inv_inv _).symm
  refine ⟨hzRe, hzIm, hRe, ?_⟩
  rw [hz₃, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hzRe.le),
    div_self (Complex.ofReal_ne_zero.mpr (inv_ne_zero hzRe.ne'))]


/-- A real vector of source ratios gives common coordinate systems on both
sides of an interior graph limit. -/
theorem n6_ratio_charts {p : M} {qstar : N} (hn : 3 ≤ n)
    (hp : p ∈ closure C.W) (hpI : p ∈ (J).interior M) (hqI : qstar ∈ (J).interior N)
    (hlim : Tendsto C.map (𝓝[C.W] p) (𝓝 qstar))
    {O : Set M} {O' : Set N} (hO : IsOpen O) (hO' : IsOpen O') (hpO : p ∈ O) (hqO : qstar ∈ O')
    {k₁ l₁ : M → ℂ} {k₂ l₂ : N → ℂ}
    {u₁ : Fin n → M → ℂ} {u₂ : Fin n → N → ℂ}
    (hk₁ : ContMDiff J Cc ∞ k₁) (hl₁ : ContMDiff J Cc ∞ l₁)
    (hk₂ : ContMDiff J Cc ∞ k₂) (hl₂ : ContMDiff J Cc ∞ l₂)
    (hu₁ : ∀ i, ContMDiff J Cc ∞ (u₁ i)) (hu₂ : ∀ i, ContMDiff J Cc ∞ (u₂ i))
    (hk₁p : k₁ p = 1) (hl₁p : l₁ p = 1) (hk₂q : k₂ qstar ≠ 0) (hl₂q : l₂ qstar ≠ 0)
    (hu₁p : ∀ i, u₁ i p = 0) (hu₂q : ∀ i, u₂ i qstar = 0)
    (hjet : ∀ i j, pd p (u₁ i) j (extChartAt J p p) = if i = j then 1 else 0)
    (hk : ∀ x ∈ C.W, k₁ x = C.a x * k₂ (C.map x))
    (hl : ∀ x ∈ C.W, l₁ x = C.b x * l₂ (C.map x))
    (hu : ∀ x ∈ C.W, ∀ i, u₁ i x = C.a x * u₂ i (C.map x)) :
    ∃ (c : CoordPatch n M) (d : CoordPatch n N) (δ : ℝ), 0 < δ ∧
      c.φ 0 = p ∧ d.φ 0 = qstar ∧
      c.φ '' (c.U : Set (E n)) ⊆ O ∧ d.φ '' (d.U : Set (E n)) ⊆ O' ∧
      ∀ y ∈ _root_.Metric.closedBall (0 : E n) δ, y ∈ c.U ∧ y ∈ d.U ∧
      (∀ i, (u₁ i (c.φ y) / k₁ (c.φ y)).re = y i ∧ (u₂ i (d.φ y) / k₂ (d.φ y)).re = y i) ∧
      (c.φ y ∈ C.W → C.map (c.φ y) = d.φ y) := by
  have hk₁p₀ : k₁ p ≠ 0 := hk₁p.trans_ne one_ne_zero
  choose r₁ hr₁ he₁ using fun i => n7_smooth_real_ratio_germ (hu₁ i) hk₁ hk₁p₀
  choose r₂ hr₂ he₂ using fun i => n7_smooth_real_ratio_germ (hu₂ i) hk₂ hk₂q
  let R₁ (x : M) : E n := WithLp.toLp 2 (fun i => r₁ i x)
  let R₂ (x : N) : E n := WithLp.toLp 2 (fun i => r₂ i x)
  have hR₁ : ContMDiff J Ie ∞ R₁ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.mpr hr₁)
  have hR₂ : ContMDiff J Ie ∞ R₂ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.mpr hr₂)
  have hR₁0 : R₁ p = 0 := by
    apply PiLp.ext
    intro i
    change r₁ i p = 0
    rw [(he₁ i).eq_of_nhds]
    simp [n7RealRatio, hu₁p i]
  have hR₂0 : R₂ qstar = 0 := by
    apply PiLp.ext
    intro i
    change r₂ i qstar = 0
    rw [(he₂ i).eq_of_nhds]
    simp [n7RealRatio, hu₂q i]
  let e := extChartAt J p
  have hsymm : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    have ht := (continuousAt_extChartAt_symm (I := J) p).tendsto
    change Tendsto e.symm (𝓝 (e p)) (𝓝 (e.symm (e p))) at ht
    rwa [e.left_inv (mem_extChartAt_source p)] at ht
  have hR₁jet (i j : Fin n) : fderivWithin ℝ ((fun x => R₁ x i) ∘ e.symm)
      (range J) (e p) (axis j) = if i = j then 1 else 0 := by
    change fderivWithin ℝ (r₁ i ∘ e.symm) (range J) (e p) (axis j) = _
    rw [((he₁ i).comp_tendsto hsymm).fderivWithin_eq_of_nhds,
      n7_realRatio_chart_deriv_of_zero (hu₁ i) hk₁ (hu₁p i) hk₁p₀, hk₁p]
    change ((1 : ℂ)⁻¹ * pd p (u₁ i) j (extChartAt J p p)).re = _
    rw [hjet]
    split_ifs <;> simp
  have hRank₁ := n6_ratio_rank_of_jet hR₁ hR₁jet
  have hGerm₁ : ∀ᶠ x in 𝓝 p, ∀ i, r₁ i x = n7RealRatio (u₁ i) k₁ x := eventually_all.mpr he₁
  have hGerm₂ : ∀ᶠ x in 𝓝 qstar, ∀ i, r₂ i x = n7RealRatio (u₂ i) k₂ x := eventually_all.mpr he₂
  have hk₁ne : ∀ᶠ x in 𝓝 p, k₁ x ≠ 0 := hk₁.continuous.continuousAt.eventually_ne hk₁p₀
  have hk₂ne : ∀ᶠ x in 𝓝 qstar, k₂ x ≠ 0 := hk₂.continuous.continuousAt.eventually_ne hk₂q
  have hEq : R₁ =ᶠ[𝓝[C.W] p] R₂ ∘ C.map := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hGerm₁, hlim hGerm₂, hlim hk₂ne] with x hx h₁ h₂ hk₂x
    apply PiLp.ext
    intro i
    change r₁ i x = r₂ i (C.map x)
    rw [h₁ i, h₂ i]
    unfold n7RealRatio
    rw [hu x hx i, hk x hx, mul_div_mul_left _ _ (C.matchOn.pos x hx).1]
  have hEq' : ∀ᶠ x in 𝓝[C.W] p, R₁ =ᶠ[𝓝 x] R₂ ∘ C.map := by
    have hN := eventually_nhdsWithin_iff.mp hEq
    obtain ⟨V, hV, ho, hpV⟩ := mem_nhds_iff.mp hN
    filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds hpV), self_mem_nhdsWithin] with x hx hxW
    filter_upwards [ho.mem_nhds hx, C.matchOn.isOpen.mem_nhds hxW] with y hy hyW
    exact hV hy hyW
  obtain ⟨-, -, hprod, -⟩ := n6_reference_product_limit hp hlim hk₁.continuous hl₁.continuous
    hk₂.continuous hl₂.continuous hk₁p hl₁p hk₂q hl₂q hk hl
  have hRank₂ := n6_ratio_rank_at_limit hn hp hlim hprod (Eventually.of_forall fun _ => rfl)
    hR₁ hR₂ hEq' hRank₁
  obtain ⟨V, hVR, hV, hpV⟩ := mem_nhds_iff.mp hGerm₁
  obtain ⟨V', hVR', hV', hqV⟩ := mem_nhds_iff.mp hGerm₂
  obtain ⟨c, hc, hcO, hcR⟩ := n6_ratioChart_of_rank (hO.inter hV) ⟨hpO, hpV⟩ hpI hR₁ hR₁0 hRank₁
  obtain ⟨d, hd, hdO, hdR⟩ := n6_ratioChart_of_rank (hO'.inter hV') ⟨hqO, hqV⟩ hqI hR₂ hR₂0 hRank₂
  have hlim' : Tendsto C.map (𝓝[C.W] (c.φ 0)) (𝓝 (d.φ 0)) := by rwa [hc, hd]
  have hR : ∀ᶠ x in 𝓝[C.W] (c.φ 0), ∀ i, r₁ i x = r₂ i (C.map x) := by
    rw [hc]
    exact hEq.mono (fun x hx i => congrArg (fun z : E n => z i) hx)
  obtain ⟨δ, hδ, hδU, hδEq⟩ := n6_align_ratio_charts c d hlim'
    (fun y hy i => congrArg (fun z : E n => z i) (hcR y hy))
    (fun y hy i => congrArg (fun z : E n => z i) (hdR y hy)) hR
  refine ⟨c, d, δ, hδ, hc, hd, hcO.trans inter_subset_left, hdO.trans inter_subset_left,
    fun y hy => ⟨(hδU hy).1, (hδU hy).2, fun i => ?_, hδEq y hy⟩⟩
  have hc₁ := (hcO (mem_image_of_mem c.φ (hδU hy).1)).2
  have hd₁ := (hdO (mem_image_of_mem d.φ (hδU hy).2)).2
  exact ⟨(hVR hc₁ i).symm.trans (congrArg (fun z : E n => z i) (hcR y (hδU hy).1)),
      (hVR' hd₁ i).symm.trans (congrArg (fun z : E n => z i) (hdR y (hδU hy).2))⟩


/-- The undivided responses used for reference normalization at an interior point. -/
@[expose] noncomputable def n6u₁ (D : N7MatchedResponses C) (f : N7MatchedTest S) (x : M) : ℂ :=
  (D.t₁ x : ℂ) * (D.u₁ f : M → ℂ) x

@[expose] noncomputable def n6u₂ (D : N7MatchedResponses C) (f : N7MatchedTest S) (x : N) : ℂ :=
  (D.t₂ x : ℂ) * (D.u₂ f : N → ℂ) x

@[expose] noncomputable def n6v₁ (D : N7MatchedResponses C) (f : N7MatchedTest S) (x : M) : ℂ :=
  (D.t₁ x : ℂ) * (D.v₁ f : M → ℂ) x

@[expose] noncomputable def n6v₂ (D : N7MatchedResponses C) (f : N7MatchedTest S) (x : N) : ℂ :=
  (D.t₂ x : ℂ) * (D.v₂ f : N → ℂ) x

theorem n6u₁_smooth (D : N7MatchedResponses C) (f : N7MatchedTest S) :
    ContMDiff J Cc ∞ (n6u₁ D f) :=
  (contDiff_mul (𝕜 := ℝ) (n := ∞) (𝔸 := ℂ)).contMDiff.comp
    ((Complex.ofRealCLM.contDiff.contMDiff.comp D.t₁_smooth).prodMk_space (D.u₁ f).2)

theorem n6u₂_smooth (D : N7MatchedResponses C) (f : N7MatchedTest S) :
    ContMDiff J Cc ∞ (n6u₂ D f) :=
  (contDiff_mul (𝕜 := ℝ) (n := ∞) (𝔸 := ℂ)).contMDiff.comp
    ((Complex.ofRealCLM.contDiff.contMDiff.comp D.t₂_smooth).prodMk_space (D.u₂ f).2)

theorem n6v₁_smooth (D : N7MatchedResponses C) (f : N7MatchedTest S) :
    ContMDiff J Cc ∞ (n6v₁ D f) :=
  (contDiff_mul (𝕜 := ℝ) (n := ∞) (𝔸 := ℂ)).contMDiff.comp
    ((Complex.ofRealCLM.contDiff.contMDiff.comp D.t₁_smooth).prodMk_space (D.v₁ f).2)

theorem n6v₂_smooth (D : N7MatchedResponses C) (f : N7MatchedTest S) :
    ContMDiff J Cc ∞ (n6v₂ D f) :=
  (contDiff_mul (𝕜 := ℝ) (n := ∞) (𝔸 := ℂ)).contMDiff.comp
    ((Complex.ofRealCLM.contDiff.contMDiff.comp D.t₂_smooth).prodMk_space (D.v₂ f).2)

/-- Interior nonvanishing on the second manifold for each actual paired
response family. -/
theorem n6_target_nonzero (D : N7MatchedResponses C) (hn : 2 ≤ n)
    {G : N × N → ℂ} (hG : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G)
    {p : N} (hp : p ∈ (J).interior N) :
    (∃ f, n6u₂ D f p ≠ 0) ∧ (∃ f, n6v₂ D f p ≠ 0) := by
  obtain ⟨x, hx⟩ := S.c₂.isConnected_E.nonempty
  obtain ⟨V, hV, hxV, hVE, _⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) S.c₂.isOpen_E (singleton_subset_iff.mpr hx)
  have hVne : V.Nonempty := ⟨x, hxV (mem_singleton x)⟩
  have hVi := hVE.trans S.c₂.E_interior
  have hVC := subset_closure.trans hVE
  have : IsFiniteMeasure S.μ₂ := S.vol₂.isFiniteMeasure
  have hA : SmoothForm (-S.A₂) := fun x i => (S.smooth.2.1 x i).neg
  have hqLp : MemLp S.q₂ ⊤ S.μ₂ := S.smooth.2.2.2.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hinj := (dirichlet_solvable n N S.vol₂ S.smooth.2.1 hqLp S.inj₂).1
  constructor
  · obtain ⟨R, hR, hmatch⟩ := D.forward₂
    obtain ⟨F, he, _⟩ := n6_response_jets hn S.vol₂ S.smooth.2.1 S.smooth.2.2.2 S.inj₂
      R hR G hG.forward hV hVne hVi hp 1 0
    obtain ⟨f, hf⟩ := n4_source_pair_right S ⟨F.1, F.2.trans hVC⟩
    have hu : (R f.F₂ : N → ℂ) = n6u₂ D f := funext (hmatch f)
    rw [hf] at hu
    exact ⟨f, ((congrFun hu p).symm.trans he).trans_ne one_ne_zero⟩
  · obtain ⟨R, hR, hmatch⟩ := D.transpose₂
    obtain ⟨F, he, _⟩ := n6_response_jets hn S.vol₂ hA S.smooth.2.2.2 hinj
      R hR (fun z => G (z.2, z.1)) hG.transpose hV hVne hVi hp 1 0
    obtain ⟨f, hf⟩ := n4_source_pair_right S ⟨F.1, F.2.trans hVC⟩
    have hu : (R f.F₂ : N → ℂ) = n6v₂ D f := funext (hmatch f)
    rw [hf] at hu
    exact ⟨f, ((congrFun hu p).symm.trans he).trans_ne one_ne_zero⟩

/-- The actual paired reference sources and coordinate sources have exactly
the prescribed jets on the source side and compatible values on the target. -/
theorem n6_actual_frame_sources (D : N7MatchedResponses C) (hn : 2 ≤ n)
    {G₁ : M × M → ℂ} {G₂ : N × N → ℂ}
    (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁) (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂)
    {V : Set M} (hV : IsOpen V) (hVne : V.Nonempty) (hVE : closure V ⊆ S.c₁.E)
    {p : M} {qstar : N} (hp : p ∈ closure C.W)
    (hpI : p ∈ (J).interior M) (hqI : qstar ∈ (J).interior N)
    (hlim : Tendsto C.map (𝓝[C.W] p) (𝓝 qstar)) :
    ∃ (f₀ h₀ : N7MatchedTest S) (f h : Fin n → N7MatchedTest S),
      tsupport (f₀.F₁ : M → ℂ) ⊆ V ∧ tsupport (h₀.F₁ : M → ℂ) ⊆ V ∧
      (∀ i, tsupport ((f i).F₁ : M → ℂ) ⊆ V ∧ tsupport ((h i).F₁ : M → ℂ) ⊆ V) ∧
      n6u₁ D f₀ p = 1 ∧ n6v₁ D h₀ p = 1 ∧ n6u₂ D f₀ qstar ≠ 0 ∧ n6v₂ D h₀ qstar ≠ 0 ∧
      ∀ i, n6u₁ D (f i) p = 0 ∧ n6v₁ D (h i) p = 0 ∧
        n6u₂ D (f i) qstar = 0 ∧ n6v₂ D (h i) qstar = 0 ∧
        ∀ j, pd p (n6u₁ D (f i)) j (extChartAt J p p) = (if i = j then 1 else 0) ∧
          pd p (n6v₁ D (h i)) j (extChartAt J p p) = (if i = j then 1 else 0) := by
  classical
  obtain ⟨⟨f₀, hfV, hf₀, _⟩, ⟨h₀, hhV, hh₀, _⟩⟩ :=
    n6_paired_jets D hn h₁ hV hVne hVE hpI 1 0
  have hFamily (i : Fin n) := n6_paired_jets D hn h₁ hV hVne hVE hpI 0
    (fun j => if i = j then 1 else 0)
  choose f hfV' hfz hfj using fun i => (hFamily i).1
  choose h hhV' hhz hhj using fun i => (hFamily i).2
  obtain ⟨hu₂, hv₂⟩ := n6_target_nonzero D hn h₂ hqI
  obtain ⟨a₀, ha₀, ha⟩ := n6_limit_scaled
    (fun i => (n6u₁_smooth D i).continuous) (fun i => (n6u₂_smooth D i).continuous)
    (fun x hx i => D.forward i x hx) hp hlim ⟨f₀, hf₀.trans_ne one_ne_zero⟩ hu₂
  obtain ⟨b₀, hb₀, hb⟩ := n6_limit_scaled
    (fun i => (n6v₁_smooth D i).continuous) (fun i => (n6v₂_smooth D i).continuous)
    (fun x hx i => D.transpose i x hx) hp hlim ⟨h₀, hh₀.trans_ne one_ne_zero⟩ hv₂
  have hfq : n6u₂ D f₀ qstar ≠ 0 := fun hz =>
    one_ne_zero (hf₀.symm.trans ((ha f₀).trans (by rw [hz, mul_zero])))
  have hhq : n6v₂ D h₀ qstar ≠ 0 := fun hz =>
    one_ne_zero (hh₀.symm.trans ((hb h₀).trans (by rw [hz, mul_zero])))
  refine ⟨f₀, h₀, f, h, hfV, hhV, fun i => ⟨hfV' i, hhV' i⟩, hf₀, hh₀, hfq, hhq, ?_⟩
  intro i
  refine ⟨hfz i, hhz i, ?_, ?_, fun j => ⟨hfj i j, hhj i j⟩⟩
  · exact (mul_eq_zero.mp ((ha (f i)).symm.trans (hfz i))).resolve_left ha₀
  · exact (mul_eq_zero.mp ((hb (h i)).symm.trans (hhz i))).resolve_left hb₀


/-- Paired data supported in one source window have target support inside the
image of that window's closure. -/
theorem n6_source_support₂ (f : N7MatchedTest S) {V : Set M}
    (hV : closure V ⊆ S.c₁.E) (hf : tsupport (f.F₁ : M → ℂ) ⊆ V) :
    tsupport (f.F₂ : N → ℂ) ⊆ S.θ '' closure V := by
  obtain ⟨O, _, hO, hs, _, _, _, _, _, hθ⟩ := S.θ_nbhd
  have hVC : IsCompact (closure V) := isClosed_closure.isCompact
  have hKC := hVC.image_of_continuousOn (hs.continuousOn.mono (hV.trans (subset_closure.trans hO)))
  apply closure_minimal _ hKC.isClosed
  intro y hy
  have hyE := f.supp₂ (subset_tsupport _ hy)
  obtain ⟨x, hx, rfl⟩ := hθ.symm ▸ hyE
  have hF := f.agree hx
  change (f.F₂ : N → ℂ) (S.θ x) = (f.F₁ : M → ℂ) x at hF
  exact mem_image_of_mem S.θ (subset_closure (hf (subset_tsupport _ (by simpa only
    [Function.mem_support, ← hF] using hy))))

/-- Actual source ratios provide contact charts with the same domain, source
windows avoided on both sides, and the touching side in the original match. -/
theorem n6_actual_contact_charts (D : N7MatchedResponses C) (hn : 3 ≤ n)
    {G₁ : M × M → ℂ} {G₂ : N × N → ℂ}
    (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁) (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂)
    (d₀ : CoordPatch n M) {center z : E n} {r : ℝ} (hr : 0 < r) (hz : z ∈ d₀.U)
    (hzd : dist z center = r) (hzW : d₀.φ z ∉ C.W)
    (hside : d₀.φ '' _root_.Metric.ball center r ⊆ C.W)
    {qstar : N} (hq : qstar ∈ (J).interior N)
    (hp : d₀.φ z ∈ closure C.W)
    (hlim : Tendsto C.map (𝓝[C.W] (d₀.φ z)) (𝓝 qstar)) :
    ∃ (V : Set M) (c : CoordPatch n M) (d : CoordPatch n N) (I : Thm21.Interface n)
      (f₀ h₀ : N7MatchedTest S) (f h : Fin n → N7MatchedTest S),
      IsOpen V ∧ V.Nonempty ∧ closure V ⊆ S.c₁.E ∧
      c.φ 0 = d₀.φ z ∧ d.φ 0 = qstar ∧ c.U = I.U ∧ d.U = I.U ∧
      c.φ '' (c.U : Set (E n)) ⊆ (closure V)ᶜ ∧
      d.φ '' (d.U : Set (E n)) ⊆ (S.θ '' closure V)ᶜ ∧
      I.W ⊆ c.φ ⁻¹' C.W ∧
      (∀ y ∈ (I.U : Set (E n)), c.φ y ∈ C.W → C.map (c.φ y) = d.φ y) ∧
      tsupport (f₀.F₁ : M → ℂ) ⊆ V ∧ tsupport (h₀.F₁ : M → ℂ) ⊆ V ∧
      (∀ i, tsupport ((f i).F₁ : M → ℂ) ⊆ V ∧ tsupport ((h i).F₁ : M → ℂ) ⊆ V) ∧
      n6u₁ D f₀ (d₀.φ z) = 1 ∧ n6v₁ D h₀ (d₀.φ z) = 1 ∧
      n6u₂ D f₀ qstar ≠ 0 ∧ n6v₂ D h₀ qstar ≠ 0 ∧
      (∀ i, n6u₁ D (f i) (d₀.φ z) = 0 ∧ n6v₁ D (h i) (d₀.φ z) = 0 ∧
        n6u₂ D (f i) qstar = 0 ∧ n6v₂ D (h i) qstar = 0 ∧
        ∀ j, pd (d₀.φ z) (n6u₁ D (f i)) j (extChartAt J (d₀.φ z) (d₀.φ z)) =
          (if i = j then 1 else 0) ∧
          pd (d₀.φ z) (n6v₁ D (h i)) j (extChartAt J (d₀.φ z) (d₀.φ z)) =
            (if i = j then 1 else 0)) ∧
      ∀ y ∈ (I.U : Set (E n)), ∀ i, (n6u₁ D (f i) (c.φ y) / n6u₁ D f₀ (c.φ y)).re = y i ∧
        (n6u₂ D (f i) (d.φ y) / n6u₂ D f₀ (d.φ y)).re = y i := by
  obtain ⟨x, hx⟩ := S.c₁.isConnected_E.nonempty
  obtain ⟨V, hV, hxV, hVE, hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) S.c₁.isOpen_E (singleton_subset_iff.mpr hx)
  have hVne : V.Nonempty := ⟨x, hxV (mem_singleton x)⟩
  have hpI := d₀.image_interior (mem_image_of_mem d₀.φ hz)
  obtain ⟨f₀, h₀, f, h, hfV, hhV, hfs, hf₀p, hh₀p, hf₀q, hh₀q, hjets⟩ :=
    n6_actual_frame_sources D (by omega : 2 ≤ n) h₁ h₂ hV hVne hVE hp hpI hq hlim
  obtain ⟨O, _, hO, hs, _, _, _, _, _, hcap⟩ := S.θ_nbhd
  have hMc := (isClosed_closure : IsClosed (closure V)).isCompact
  have hNc := hMc.image_of_continuousOn (hs.continuousOn.mono (hVE.trans (subset_closure.trans hO)))
  have hpO : d₀.φ z ∈ (closure V)ᶜ := fun hz => hzW (C.matchOn.cap_sub (hVE hz))
  have hqO : qstar ∈ (S.θ '' closure V)ᶜ := by
    intro hz
    exact n6_target_limit_outside_cap hp hzW hlim (hcap ▸ image_mono hVE hz)
  obtain ⟨c₀, d₁, δ, hδ, hc, hd, hcO, hdO, hchart⟩ := n6_ratio_charts hn hp hpI hq hlim
    isClosed_closure.isOpen_compl hNc.isClosed.isOpen_compl hpO hqO
    (n6u₁_smooth D f₀) (n6v₁_smooth D h₀) (n6u₂_smooth D f₀) (n6v₂_smooth D h₀)
    (fun i => n6u₁_smooth D (f i)) (fun i => n6u₂_smooth D (f i))
    hf₀p hh₀p hf₀q hh₀q (fun i => (hjets i).1) (fun i => (hjets i).2.2.1)
    (fun i j => ((hjets i).2.2.2.2 j).1)
    (fun x hx => D.forward f₀ x hx) (fun x hx => D.transpose h₀ x hx)
    (fun x hx i => D.forward (f i) x hx)
  let U : TopologicalSpace.Opens (E n) := ⟨_root_.Metric.ball 0 δ, _root_.Metric.isOpen_ball⟩
  have hU0 : (0 : E n) ∈ U := _root_.Metric.mem_ball_self hδ
  have hUcl : (U : Set (E n)) ⊆ _root_.Metric.closedBall 0 δ := _root_.Metric.ball_subset_closedBall
  let c₁ := n6_restrictPatch c₀ U (fun y hy => (hchart y (hUcl hy)).1) hU0
  obtain ⟨I, hIU, hIW⟩ := n6_touching_interface d₀ hr hz hzd hside c₁ hc
  have hIcl : (I.U : Set (E n)) ⊆ _root_.Metric.closedBall 0 δ := fun y hy => hUcl (hIU hy)
  let c := n6_restrictPatch c₀ I.U (fun y hy => (hchart y (hIcl hy)).1) I.zero_mem
  let d := n6_restrictPatch d₁ I.U (fun y hy => (hchart y (hIcl hy)).2.1) I.zero_mem
  exact ⟨V, c, d, I, f₀, h₀, f, h, hV, hVne, hVE, hc, hd, rfl, rfl,
    (image_mono (fun y hy => (hchart y (hIcl hy)).1)).trans hcO,
    (image_mono (fun y hy => (hchart y (hIcl hy)).2.1)).trans hdO, hIW,
    fun y hy => (hchart y (hIcl hy)).2.2.2, hfV, hhV, hfs, hf₀p, hh₀p, hf₀q, hh₀q, hjets,
    fun y hy => (hchart y (hIcl hy)).2.2.1⟩

end LocalCalderon.Global
