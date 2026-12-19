module

public import Proof.LocalCalderon.GlobalT12DefiningAnalytic
import Proof.LocalCalderon.GlobalPatchTopology
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalG10aGlobal
import Proof.LocalCalderon.GlobalT1FormLocal
import Mathlib
import TauCeti.Topology.Connected.Basic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set MeasureTheory Filter Metric
open scoped ContDiff Manifold Topology

namespace LocalCalderon.Global.T12

section
variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Rr" => 𝓘(ℝ, ℝ)

private theorem chart_interior (p : M) {y : E (m + 1)}
    (hy : y ∈ interior (extChartAt J p).target) :
    (extChartAt J p).symm y ∈ (J).interior M := by
  let e := extChartAt J p
  have hx := e.map_target (interior_subset hy)
  have hxs : e.symm y ∈ (chartAt (EuclideanHalfSpace (m + 1)) p).source := by
    simpa only [e, extChartAt_source] using hx
  apply ((J).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p) hxs).2
  change e (e.symm y) ∈ interior e.target
  rwa [e.right_inv (interior_subset hy)]

private theorem neg_solution {g : Metric (m + 1) M} {μ : Measure M} {α t : M → ℝ}
    (ht : LaplaceSol g μ α t) : LaplaceSol g μ (-α) (-t) := by
  refine ⟨ht.1.neg, fun x hx => by simp [ht.2.1 hx], fun v hv hvb => ?_⟩
  have hneg (x : M) : g.inner x (grad g (-t) x) (grad g v x) =
      -g.inner x (grad g t x) (grad g v x) := by
    rw [inner_grad_left, inner_grad_left]
    have h := mfderiv_neg (I := J) (f := t) (x := x)
    exact DFunLike.congr_fun h (grad g v x)
  simp_rw [hneg, Pi.neg_apply, neg_mul, integral_neg, ht.2.2 v hv hvb]

private theorem locally_constant_of_max {g : Metric (m + 1) M} {u : M → ℝ}
    (hu : ContMDiff J Rr ∞ u)
    (hΔ : ∀ x ∈ (J).interior M, 0 ≤ T6.lap g u x)
    {p : M} (hp : p ∈ (J).interior M) (hmax : IsMaxOn u ((J).interior M) p) :
    u =ᶠ[𝓝 p] Function.const M (u p) := by
  let e := extChartAt J p
  let q := e p
  have hps : p ∈ e.source := mem_extChartAt_source p
  have hps' : p ∈ (chartAt (EuclideanHalfSpace (m + 1)) p).source := by
    simpa only [e, extChartAt_source] using hps
  have hq : q ∈ interior e.target :=
    ((J).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p) hps').1 hp
  obtain ⟨R, hR, hRT⟩ := isOpen_iff.mp isOpen_interior q hq
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrT : closedBall q r ⊆ interior e.target :=
    (closedBall_subset_ball (half_lt_self hR)).trans hRT
  obtain ⟨lam, hl, Λ, β, ha, htr, hb⟩ := chart_uniform_coefficients g p
    (isCompact_closedBall q r) (hrT.trans interior_subset)
  let v := u ∘ e.symm
  have hvs : ∀ y ∈ ball q r, ContDiffAt ℝ 2 v y := fun y hy =>
    (((T1Form.contDiffOn_read hu p).mono interior_subset).contDiffAt
      (isOpen_interior.mem_nhds (hrT (ball_subset_closedBall hy)))).of_le (by simp)
  have hc := TauCeti.PDE.eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn
    (a := principal g p) (b := drift g p) (u := v) isOpen_ball (mem_ball_self hr)
    (convex_ball q r).isPreconnected hvs
    (fun y hy => ⟨lam, hl, Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => ha z (ball_subset_closedBall hz)⟩)
    (fun y hy => isBoundedUnder_of_eventually_le
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => htr z (ball_subset_closedBall hz)))
    (fun y hy => isBoundedUnder_of_eventually_le
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz =>
        hb z ⟨ball_subset_closedBall hz, hrT (ball_subset_closedBall hz)⟩))
    (fun y hy => by
      have hyt := hrT (ball_subset_closedBall hy)
      change 0 ≤ (∑ i, ∑ j, principal g p y i j *
        fderiv ℝ (fderiv ℝ v) y (axis i) (axis j)) + fderiv ℝ v y (drift g p y)
      rw [chart_laplace g p hu hyt]
      exact mul_nonneg (Real.sqrt_nonneg _) (hΔ _ (chart_interior p hyt)))
    (fun y hy => by
      change u (e.symm y) ≤ u (e.symm q)
      rw [e.left_inv hps]
      exact hmax (chart_interior p (hrT (ball_subset_closedBall hy))))
  have he := (continuousOn_extChartAt (I := J) p).continuousAt
    ((isOpen_extChartAt_source (I := J) p).mem_nhds hps)
  filter_upwards [(isOpen_extChartAt_source (I := J) p).mem_nhds hps,
    he (isOpen_ball.mem_nhds (mem_ball_self hr))] with x hxs hx
  have h := hc hx
  change u (e.symm (e x)) = u (e.symm (e p)) at h
  simpa only [Function.const_apply, e.left_inv hxs, e.left_inv hps] using h


variable [ConnectedSpace M]

private theorem positive_solution {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) (hb : ((J).boundary M).Nonempty) {α t : M → ℝ}
    (hα : ContMDiff J Rr ∞ α) (hnn : ∀ x, 0 ≤ α x)
    (hnz : α ≠ 0) (hαi : tsupport α ⊆ (J).interior M) (ht : LaplaceSol g μ α t) :
    (∀ x ∈ (J).interior M, 0 < t x) :=
  by
    let := g.rb
    have := g.isContMDiffRiemannianBundle_one
    let u := -t
    have hu := ht.1.neg
    have hEq (x : M) (hx : x ∈ (J).interior M) : T6.lap g u x = α x := by
      simpa only [u, Pi.neg_apply, neg_neg] using T6.lap_eq_neg g hμ hα.neg (neg_solution ht) hx
    have hΔ (x : M) (hx : x ∈ (J).interior M) : 0 ≤ T6.lap g u x :=
      (hEq x hx).symm ▸ hnn x
    have noMax (p : M) (hp : p ∈ (J).interior M)
        (hmax : IsMaxOn u univ p) : False := by
      have heq := (isConnected_interior (m + 1) M).2.eqOn_const_of_eventually_eq hp
        (fun x _ => hu.continuous.continuousAt) (fun x hx heq => by
          have hmax' : IsMaxOn u ((J).interior M) x := fun y _ => by
            change u y ≤ u x
            change u x = u p at heq
            rw [heq]
            exact hmax (mem_univ y)
          filter_upwards [locally_constant_of_max hu hΔ hx hmax'] with y hy
          exact hy.trans heq)
      have hconst : u = Function.const M (u p) := by
        funext x
        have hx := heq.closure hu.continuous continuous_const
        rw [(J).dense_interior_of_finiteDimensional.closure_eq] at hx
        exact hx (mem_univ x)
      apply hnz
      funext x
      by_cases hx : x ∈ tsupport α
      · rw [← hEq x (hαi hx), hconst, T6.lap]
        exact TauCeti.Manifold.laplaceBeltrami_const J _ _
      · exact image_eq_zero_of_notMem_tsupport hx
    have : Nonempty M := ⟨hb.some⟩
    obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hu.continuous.continuousOn
    have hpb : p ∈ (J).boundary M := by
      by_contra h
      exact noMax p (((J).isInteriorPoint_iff_not_isBoundaryPoint p).2 h) hp
    have hpz : u p = 0 := by simp [u, ht.2.1 hpb]
    intro x hx
    have hle : u x ≤ 0 := hpz ▸ hp (mem_univ x)
    have hne : u x ≠ 0 := fun hz => noMax x hx (fun y _ => by
      rw [hz, ← hpz]
      exact hp (mem_univ y))
    have hlt : u x < 0 := lt_of_le_of_ne hle hne
    exact neg_lt_zero.mp hlt

omit [ConnectedSpace M] in
private theorem chart_hasFDerivWithinAt_zero {u : M → ℝ} (hu : ContMDiff J Rr ∞ u)
    {p : M} (hz : mfderiv J Rr u p = 0) :
    HasFDerivWithinAt (u ∘ (extChartAt J p).symm) (0 : E (m + 1) →L[ℝ] ℝ) (extChartAt J p).target
      (extChartAt J p p) := by
  let e := extChartAt J p
  let z := e p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hzT : z ∈ e.target := e.map_source hp
  have hr : UniqueDiffWithinAt ℝ (range J) z :=
    (J).uniqueDiffOn z (extChartAt_target_subset_range p hzT)
  have hdz := ((T1Form.contDiffOn_read hu p).differentiableOn (by simp)) z hzT
  have hfd :
      mfderivWithin (𝓘(ℝ, E (m + 1))) Rr (u ∘ e.symm) (range J) z =
        fderivWithin ℝ (u ∘ e.symm) e.target z := by
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin_of_mem hzT) hr hdz]
    ext v
    rfl
  have hchain := mfderiv_comp_mfderivWithin z
    (hu.mdifferentiableAt (x := e.symm z) (by simp))
    (mdifferentiableWithinAt_extChartAt_symm hzT)
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hr)
  have hz' : mfderiv J Rr u (e.symm z) = 0 := by rw [e.left_inv hp]; exact hz
  rw [hfd, hz', ContinuousLinearMap.zero_comp] at hchain
  change fderivWithin ℝ (u ∘ e.symm) e.target z = (0 : E (m + 1) →L[ℝ] ℝ) at hchain
  change HasFDerivWithinAt (u ∘ e.symm) 0 e.target z
  rw [← hchain]
  exact hdz.hasFDerivWithinAt


omit [ConnectedSpace M] in
private theorem boundary_derivative_ne_zero {g : Metric (m + 1) M} {u : M → ℝ}
    (hu : ContMDiff J Rr ∞ u)
    (hsub : ∀ x ∈ (J).interior M, 0 ≤ T6.lap g u x)
    (hneg : ∀ x ∈ (J).interior M, u x < 0) (hzero : EqOn u 0 ((J).boundary M))
    {p : M} (hp : p ∈ (J).boundary M) : mfderiv J Rr u p ≠ 0 := by
  intro hdu
  let e := extChartAt J p
  let z := e p
  let v := u ∘ e.symm
  have hps : p ∈ e.source := mem_extChartAt_source p
  have hzT : z ∈ e.target := e.map_source hps
  have hz0 : z 0 = 0 := G10a.frontier_range_zero (G2.extChart_boundary_mem_frontier p hps hp)
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  change e.target = O ∩ range J at hOT
  have hzO : z ∈ O := (hOT ▸ hzT).1
  obtain ⟨R, hR, hRO⟩ := isOpen_iff.mp hO z hzO
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let d : E (m + 1) := axis 0
  have hd0 : d 0 = 1 := by simp [d, axis]
  have hdN : ‖d‖ = 1 := by simp [d, axis, EuclideanSpace.single, PiLp.norm_single]
  let c := z + r • d
  have hcz : dist c z = r := by
    simp [c, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hdN]
  have hzs : z ∈ sphere c r := by rw [mem_sphere, dist_comm, hcz]
  have hci (x : E (m + 1)) (hx : x ∈ ball c r) : x ∈ interior e.target := by
    have hxz : dist x z < R := by
      have h := dist_triangle x c z
      rw [hcz] at h
      have hx' := mem_ball.mp hx
      dsimp [r] at *
      linarith
    have hc0 : c 0 = r := by
      change z 0 + r * d 0 = r
      rw [hz0, hd0, mul_one, zero_add]
    have hx0 : 0 < x 0 := by
      have hn := PiLp.norm_apply_le (x - c) 0
      change ‖x 0 - c 0‖ ≤ ‖x - c‖ at hn
      have hx' := mem_ball.mp hx
      rw [dist_eq_norm] at hx'
      rw [Real.norm_eq_abs, hc0, abs_sub_comm] at hn
      linarith [le_abs_self (r - x 0)]
    rw [hOT, interior_inter_range hO]
    exact ⟨hRO hxz, hx0⟩
  let K := closedBall z (R / 2) ∩ range J
  have hK : K ⊆ e.target := by
    rw [hOT]
    exact inter_subset_inter_left _ ((closedBall_subset_ball (half_lt_self hR)).trans hRO)
  have hKB (x : E (m + 1)) (hx : x ∈ ball c r) : x ∈ K := by
    refine ⟨?_, extChartAt_target_subset_range p (interior_subset (hci x hx))⟩
    have h := dist_triangle x c z
    rw [hcz] at h
    have hx' := mem_ball.mp hx
    change dist x z ≤ R / 2
    dsimp [r] at *
    linarith
  obtain ⟨lam, hl, Λ, β, ha, htr, hb⟩ := chart_uniform_coefficients g p
    ((isCompact_closedBall z (R / 2)).inter_right (J).isClosed_range) hK
  have hdk : r⁻¹ • (z - c) = -d := by
    have hzc : z - c = -(r • d) := by simp [c]
    rw [hzc, smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  let P : ℝ → E (m + 1) := fun s => z + s • (-d)
  have hP0 : P 0 = z := by simp [P]
  have hP' : HasDerivAt P (-d) 0 := by
    simpa [P] using (((hasDerivAt_id (0 : ℝ)).smul_const (-d)).const_add z)
  let S : Set ℝ := Iic 0 ∩ Ioi (-r)
  have hPS : MapsTo P S e.target := by
    intro s hs
    have hs' : s ≤ 0 ∧ -r < s := hs
    have hsR : dist (P s) z < R := by
      have heq : dist (P s) z = |s| := by
        simp [P, dist_eq_norm, norm_smul, hdN, Real.norm_eq_abs]
      rw [heq, abs_of_nonpos hs'.1]
      dsimp [r] at hs'
      linarith
    rw [hOT]
    refine ⟨hRO hsR, mem_range_iff.2 ?_⟩
    change 0 ≤ z 0 + s * (-d 0)
    rw [hz0, hd0]
    linarith
  have hderiv := (chart_hasFDerivWithinAt_zero hu hdu).comp_hasDerivWithinAt_of_eq
    0 hP'.hasDerivWithinAt hPS hP0.symm
  have hS : S ∈ 𝓝[Iic (0 : ℝ)] 0 :=
    inter_mem_nhdsWithin _ (Ioi_mem_nhds (neg_neg_of_pos hr))
  have hderiv' : HasDerivWithinAt (fun s : ℝ => v (z + s • (r⁻¹ • (z - c)))) 0 (Iic 0) 0 := by
    rw [hdk]
    exact hderiv.mono_of_mem_nhdsWithin hS
  have htop : v z = 0 := by
    change u (e.symm (e p)) = 0
    rw [e.left_inv hps]
    exact hzero hp
  have hHopf := TauCeti.PDE.pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
    (a := principal g p) (b := drift g p) (c := 0) (γ := 0) (u := v) hr hzs hl
    (fun x hx => ha x (hKB x hx)) (fun x hx => htr x (hKB x hx))
    (fun x hx => hb x ⟨hKB x hx, hci x hx⟩) (fun _ _ => le_rfl)
    (fun x hx => (((T1Form.contDiffOn_read hu p).mono interior_subset).contDiffAt
      (isOpen_interior.mem_nhds (hci x hx))).of_le (by simp))
    (((T1Form.contDiffOn_read hu p).continuousOn z hzT).mono
      (fun x hx => interior_subset (hci x hx)))
    (fun x hx => by
      simp only [Pi.zero_apply, zero_mul]
      change 0 ≤ (∑ i, ∑ j, principal g p x i j *
        fderiv ℝ (fderiv ℝ v) x (axis i) (axis j)) + fderiv ℝ v x (drift g p x)
      rw [chart_laplace g p hu (hci x hx)]
      exact mul_nonneg (Real.sqrt_nonneg _) (hsub _ (chart_interior p (hci x hx))))
    (fun x hx => by rw [htop]; exact hneg _ (chart_interior p (hci x hx)))
    (Or.inl (fun _ _ => rfl)) hderiv'
  exact (lt_irrefl (0 : ℝ)) hHopf

end

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

/-- A nonnegative source supported in the cap produces a smooth Dirichlet
solution that is positive in the interior and has nonzero boundary differential. -/
theorem exists_harmonic_defining_function {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) (hb : ((𝓡∂ n).boundary M).Nonempty)
    {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty)
    (hE₀i : closure E₀ ⊆ (𝓡∂ n).interior M) :
    ∃ α t : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ α ∧ HasCompactSupport α ∧
      tsupport α ⊆ E₀ ∧ (∀ x, 0 ≤ α x) ∧ α ≠ 0 ∧ LaplaceSol g μ α t ∧
      (∀ x ∈ (𝓡∂ n).interior M, 0 < t x) ∧
      (∀ x ∈ (𝓡∂ n).boundary M, mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) t x ≠ 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  obtain ⟨α, t, hα, hc, hE, hnn, hnz, ht⟩ := exists_definition_solution hμ hb hE₀ hne
  have hp := positive_solution hμ hb hα hnn hnz
    (hE.trans (subset_closure.trans hE₀i)) ht
  have hΔ (x : M) (hx : x ∈ (𝓡∂ (m + 1)).interior M) : 0 ≤ T6.lap g (-t) x := by
    have h := T6.lap_eq_neg g hμ hα.neg (neg_solution ht) hx
    simpa only [h, Pi.neg_apply, neg_neg] using hnn x
  have hb' : EqOn (-t) 0 ((𝓡∂ (m + 1)).boundary M) := fun x hx => by simp [ht.2.1 hx]
  refine ⟨α, t, hα, hc, hE, hnn, hnz, ht, hp, fun p hpB hz => ?_⟩
  apply boundary_derivative_ne_zero ht.1.neg hΔ (fun x hx => neg_lt_zero.mpr (hp x hx)) hb' hpB
  change mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (-t) p = 0
  rw [mfderiv_neg, hz, neg_zero]

end LocalCalderon.Global.T12
