module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Connected.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs

import Mathlib
@[expose] public section

/-! Adapted from calderon-theorem-1-1 work/Proof/CalderonPatch/CapGeometry.lean,
VerticalCap.lean and SmallVerticalCap.lean (earlier project), renamed into
`LocalCalderon.Global.Cap`. -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology

namespace LocalCalderon.Global.Cap

-- Adapted from calderon-theorem-1-1 work/Proof/CalderonPatch/CapGeometry.lean
section CG
variable {Z : Type*}
/-- The open added part between the original and moved boundaries. -/
def exteriorCap (b : Z → ℝ) : Set (Z × ℝ) :=
  {p | -b p.1 < p.2 ∧ p.2 < 0}

/-- The moved boundary is the graph of the negative bump. -/
def shiftedHalfSpace (b : Z → ℝ) : Set (Z × ℝ) :=
  {p | -b p.1 ≤ p.2}

theorem isOpen_exteriorCap [TopologicalSpace Z] {b : Z → ℝ} (hb : Continuous b) :
    IsOpen (exteriorCap b) :=
  (isOpen_lt ((hb.comp continuous_fst).neg) continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)

/-- The cap is the continuous image of the bump positivity set times
the open unit interval. No regularity of its narrowing edge is needed. -/
theorem isConnected_exteriorCap [TopologicalSpace Z] {b : Z → ℝ} (hb : Continuous b)
    (hP : IsConnected {x | 0 < b x}) : IsConnected (exteriorCap b) := by
  let P := {x | 0 < b x}
  let k : Z × ℝ → Z × ℝ := fun p => (p.1, -b p.1 * p.2)
  have hk : Continuous k := continuous_fst.prodMk ((hb.comp continuous_fst).neg.mul continuous_snd)
  have hK : IsConnected (P ×ˢ Ioo (0 : ℝ) 1) := hP.prod (isConnected_Ioo zero_lt_one)
  have hEq : k '' (P ×ˢ Ioo (0 : ℝ) 1) = exteriorCap b := by
    ext p
    constructor
    · rintro ⟨⟨z,t⟩, ⟨hz, ht⟩, rfl⟩
      have h : -b z < 0 := neg_lt_zero.mpr hz
      change -b z < -b z * t ∧ -b z * t < 0
      exact ⟨by simpa only [mul_one] using mul_lt_mul_of_neg_left ht.2 h,
        mul_neg_of_neg_of_pos h ht.1⟩
    · rintro ⟨hlo, hhi⟩
      have h : -b p.1 < 0 := hlo.trans hhi
      have hP : p.1 ∈ P := neg_lt_zero.mp h
      let t := p.2 / (-b p.1)
      have ht : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos_of_neg_of_neg hhi h, ?_⟩
        exact (div_lt_iff_of_neg h).mpr (by simpa only [one_mul] using hlo)
      refine ⟨(p.1,t), ⟨hP, ht⟩, Prod.ext rfl ?_⟩
      change (-b p.1) * (p.2 / (-b p.1)) = p.2
      rw [mul_comm, div_mul_cancel₀ _ h.ne]
  rw [← hEq]
  exact hK.image k hk.continuousOn


end CG

-- Adapted from calderon-theorem-1-1 work/Proof/CalderonPatch/VerticalCap.lean
section VC
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- In the pushed-in realization of a cap, the original seam is the
graph of the nonnegative bump. -/
@[expose] def pushedCap (b : Z → ℝ) : Set (Z × ℝ) := {p | 0 < p.2 ∧ p.2 < b p.1}

theorem isOpen_pushedCap {b : Z → ℝ} (hb : Continuous b) : IsOpen (pushedCap b) :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd (hb.comp continuous_fst))

theorem isConnected_pushedCap {b : Z → ℝ} (hb : Continuous b) (h : IsConnected {x | 0 < b x}) :
    IsConnected (pushedCap b) := by
  let r : Z × ℝ → Z × ℝ := fun p => (p.1, -p.2)
  have hR : Continuous r := continuous_fst.prodMk continuous_snd.neg
  have heq : r '' exteriorCap b = pushedCap b := by
    ext p
    constructor
    · rintro ⟨⟨z,t⟩, ⟨hlo, hhi⟩, rfl⟩
      exact ⟨neg_pos.mpr hhi, neg_lt.mp hlo⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨(p.1,-p.2), ⟨neg_lt_neg hhi, neg_lt_zero.mpr hlo⟩, ?_⟩
      exact Prod.ext rfl (neg_neg p.2)
  rw [← heq]
  exact (isConnected_exteriorCap hb h).image r hR.continuousOn

/-- Removing the closed cap from the extended interior leaves precisely
the interior on the original side of the shifted seam. The equality
holds even at the flat edge of the bump. -/
theorem positiveHalfSpace_sdiff_closure_pushedCap {b : Z → ℝ} (hb : Continuous b)
    (hB : ∀ z, 0 ≤ b z) :
    (univ ×ˢ Ioi (0 : ℝ)) \ closure (pushedCap b) = {p | b p.1 < p.2} := by
  have hcl : closure (pushedCap b) ⊆ {p | p.2 ≤ b p.1} :=
    closure_minimal (fun _ hx => hx.2.le) (isClosed_le continuous_snd (hb.comp continuous_fst))
  ext p
  constructor
  · rintro ⟨hp, hn⟩
    change b p.1 < p.2
    apply lt_of_not_ge
    intro h
    apply hn
    have hpos : 0 < p.2 := hp.2
    have hbp : 0 < b p.1 := hpos.trans_le h
    have hI : p.2 ∈ closure (Ioo 0 (b p.1)) := by rw [closure_Ioo hbp.ne]; exact ⟨hpos.le, h⟩
    have hc : Continuous (fun t : ℝ => (p.1, t)) := continuous_const.prodMk continuous_id
    have hsub : (fun t : ℝ => (p.1, t)) '' Ioo 0 (b p.1) ⊆ pushedCap b := by
      rintro _ ⟨t, ht, rfl⟩
      exact ht
    exact closure_mono hsub (image_closure_subset_closure_image hc (mem_image_of_mem _ hI))
  · intro h
    change b p.1 < p.2 at h
    exact ⟨⟨mem_univ _, (hB p.1).trans_lt h⟩, fun hp => (not_le_of_gt h) (show p.2 ≤ b p.1 from hcl hp)⟩

private theorem verticalFiber_surjective {b : Z → ℝ} {η : ℝ → ℝ} (hη : Continuous η)
    {R : ℝ} (hR : 0 < R) (hOutside : ∀ t, R ≤ |t| → η t = 0) (z : Z) :
    Function.Surjective (fun t : ℝ => t + b z * η t) := by
  intro y
  let d := R + |y| + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hRd : R ≤ d := by dsimp [d]; linarith [abs_nonneg y]
  have hηm : η (-d) = 0 := hOutside (-d) (by simpa [abs_of_pos hd] using hRd)
  have hηp : η d = 0 := hOutside d (by rwa [abs_of_pos hd])
  let f : ℝ → ℝ := fun t => t + b z * η t
  have hf : Continuous f := continuous_id.add (continuous_const.mul hη)
  have hy : y ∈ Icc (f (-d)) (f d) := by
    change -d + b z * η (-d) ≤ y ∧ y ≤ d + b z * η d
    rw [hηm, hηp, mul_zero, add_zero, add_zero]
    exact ⟨by dsimp [d]; linarith [neg_abs_le y], by dsimp [d]; linarith [le_abs_self y]⟩
  obtain ⟨t, _, hey⟩ := intermediate_value_Icc (by linarith : -d ≤ d) hf.continuousOn hy
  exact ⟨t, hey⟩

/-- A smooth vertical change of coordinates pushes the original half
space inward where the bump is positive. Its inverse is smooth and the
map is the identity where the bump or vertical cutoff vanishes. -/
theorem exists_vertical_cap_diffeomorph [FiniteDimensional ℝ Z] {b : Z → ℝ} {η : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hη : ContDiff ℝ ∞ η) (hη0 : η 0 = 1)
    {R : ℝ} (hR : 0 < R) (hOutside : ∀ t, R ≤ |t| → η t = 0)
    (hPos : ∀ z t, 0 < 1 + b z * deriv η t) :
    ∃ e : (Z × ℝ) ≃ (Z × ℝ),
      (∀ p, e p = (p.1, p.2 + b p.1 * η p.2)) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      e '' (univ ×ˢ Ici (0 : ℝ)) = {p | b p.1 ≤ p.2} ∧
      e '' (univ ×ˢ Ioi (0 : ℝ)) = {p | b p.1 < p.2} := by
  let ψ : Z × ℝ → ℝ := fun p => p.2 + b p.1 * η p.2
  let f : Z × ℝ → Z × ℝ := fun p => (p.1, ψ p)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_snd.add ((hb.comp contDiff_fst).mul (hη.comp contDiff_snd))
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk hψ
  have hMass (z : Z) (t : ℝ) : HasDerivAt (fun s : ℝ => ψ (z, s)) (1 + b z * deriv η t) t :=
    (hasDerivAt_id t).add ((hη.differentiable (by simp) t).hasDerivAt.const_mul (b z))
  have hStrict (z : Z) : StrictMono (fun t : ℝ => ψ (z, t)) := strictMono_of_deriv_pos fun t => by
    rw [(hMass z t).deriv]
    exact hPos z t
  have hBij : Function.Bijective f := by
    constructor
    · rintro ⟨x, a⟩ ⟨y, b⟩ h
      have hxy := congrArg Prod.fst h
      change x = y at hxy
      subst y
      exact Prod.ext rfl ((hStrict x).injective (congrArg Prod.snd h))
    · rintro ⟨z, t⟩
      obtain ⟨v, hv⟩ := verticalFiber_surjective (b := b) hη.continuous hR hOutside z t
      exact ⟨(z,v), Prod.ext rfl hv⟩
  let e : (Z × ℝ) ≃ (Z × ℝ) := Equiv.ofBijective f hBij
  have hSmoothInv : ContDiff ℝ ∞ e.symm := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    let p := e.symm y
    let D := fderiv ℝ ψ p
    let A := (ContinuousLinearMap.fst ℝ Z ℝ).prod D
    have hFD : HasFDerivAt f A p := (ContinuousLinearMap.fst ℝ Z ℝ).hasFDerivAt.prodMk
      ((hψ.differentiable (by simp) p).hasFDerivAt)
    have hV : D (0,1) = 1 + b p.1 * deriv η p.2 := by
      have ht : HasDerivAt (fun t : ℝ => (p.1,t)) (0,1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      have hD : HasFDerivAt ψ D (p.1, p.2) := (hψ.differentiable (by simp) p).hasFDerivAt
      exact (hD.comp_hasDerivAt _ ht).unique (hMass p.1 p.2)
    have hinj : Function.Injective A := (injective_iff_map_eq_zero A).mpr (fun v hv => by
      have hv₁ := congrArg Prod.fst hv
      have hv₂ := congrArg Prod.snd hv
      change v.1 = 0 at hv₁
      change D v = 0 at hv₂
      have hvl : v = v.2 • ((0,1) : Z × ℝ) := Prod.ext (by simpa using hv₁) (by simp)
      have hh : D v = v.2 * D (0,1) := by conv_lhs => rw [hvl, map_smul, smul_eq_mul]
      have hV₂ := (mul_eq_zero.mp (hh.symm.trans hv₂)).resolve_right (hV ▸ (hPos p.1 p.2).ne')
      exact Prod.ext hv₁ hV₂)
    have hsurj : Function.Surjective A := LinearMap.injective_iff_surjective.mp hinj
    let B := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
    have hFD' : HasFDerivAt f (B : Z × ℝ →L[ℝ] Z × ℝ) p := hFD
    let k := hf.contDiffAt.toOpenPartialHomeomorph f hFD' (by simp)
    have hk : (k : Z × ℝ → Z × ℝ) = f := rfl
    have hfy : f p = y := e.apply_symm_apply y
    have hy : y ∈ k.target := hfy ▸ hf.contDiffAt.image_mem_toOpenPartialHomeomorph_target hFD' (by simp)
    have hp' : k.symm y = p := hBij.1 ((show f (k.symm y) = y by rw [← hk]; exact k.right_inv hy).trans hfy.symm)
    have hInv := k.contDiffAt_symm hy (by rw [hk, hp']; exact hFD') (by rw [hk]; exact hf.contDiffAt)
    apply hInv.congr_of_eventuallyEq
    filter_upwards [k.open_target.mem_nhds hy] with x hx
    exact hBij.1 ((show f (e.symm x) = x from e.apply_symm_apply x).trans
      (show f (k.symm x) = x by rw [← hk]; exact k.right_inv hx).symm)
  refine ⟨e, fun _ => rfl, hf, hSmoothInv, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨⟨z,t⟩, ht, rfl⟩
      simpa [e, f, ψ, hη0] using (hStrict z).monotone ht.2
    · intro hp
      let a := e.symm p
      have heq : f a = p := e.apply_symm_apply p
      have hfirst : a.1 = p.1 := show (f a).1 = p.1 from congrArg (fun q : Z × ℝ => q.1) heq
      have hsnd : ψ a = p.2 := show (f a).2 = p.2 from congrArg (fun q : Z × ℝ => q.2) heq
      have hh : ψ (a.1,0) ≤ ψ (a.1,a.2) := by
        change (0 : ℝ) + b a.1 * η 0 ≤ ψ a
        rw [hsnd, hfirst, hη0, mul_one, zero_add]
        exact hp
      exact ⟨a, ⟨mem_univ _, (hStrict a.1).le_iff_le.mp hh⟩, e.apply_symm_apply p⟩
  · ext p
    constructor
    · rintro ⟨⟨z,t⟩, ht, rfl⟩
      simpa [e, f, ψ, hη0] using hStrict z ht.2
    · intro hp
      let a := e.symm p
      have heq : f a = p := e.apply_symm_apply p
      have hfirst : a.1 = p.1 := show (f a).1 = p.1 from congrArg (fun q : Z × ℝ => q.1) heq
      have hsnd : ψ a = p.2 := show (f a).2 = p.2 from congrArg (fun q : Z × ℝ => q.2) heq
      have hh : ψ (a.1,0) < ψ (a.1,a.2) := by
        change (0 : ℝ) + b a.1 * η 0 < ψ a
        rw [hsnd, hfirst, hη0, mul_one, zero_add]
        exact hp
      exact ⟨a, ⟨mem_univ _, (hStrict a.1).lt_iff_lt.mp hh⟩, e.apply_symm_apply p⟩


end VC

-- Adapted from calderon-theorem-1-1 work/Proof/CalderonPatch/SmallVerticalCap.lean
/-- The pushed cap can be confined to any given tangential radius and
vertical thickness. Its touching patch is exactly the tangential ball. -/
theorem exists_small_vertical_cap_with_graph {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] (z₀ : Z) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∃ (b : Z → ℝ) (e : (Z × ℝ) ≃ (Z × ℝ)),
      ContDiff ℝ ∞ b ∧ (∀ z, 0 ≤ b z ∧ b z < R) ∧ {z | 0 < b z} = ball z₀ a ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      EqOn e id (ball z₀ a ×ˢ Ioo (-R) R)ᶜ ∧
      (∀ z, e (z,0) = (z,b z)) ∧
      e '' (univ ×ˢ Ici (0 : ℝ)) = {p | b p.1 ≤ p.2} ∧
      e '' (univ ×ˢ Ioi (0 : ℝ)) = {p | b p.1 < p.2} ∧
      (∀ p, (e p).1 = p.1) ∧ (∀ z, e (z,-b z) = (z,0)) ∧
      ∀ z, StrictMono (fun t => (e (z,t)).2) := by
  let η : ContDiffBump (0 : ℝ) := ⟨R / 2, R, by positivity, by linarith⟩
  let β : ContDiffBump z₀ := ⟨a / 2, a, by positivity, by linarith⟩
  have hη : ContDiff ℝ ∞ (η : ℝ → ℝ) := η.contDiff
  have hηD : Continuous (deriv (η : ℝ → ℝ)) := hη.continuous_deriv (by simp)
  have hηc : HasCompactSupport (deriv (η : ℝ → ℝ)) := by
    change HasCompactSupport (fun t => fderiv ℝ (η : ℝ → ℝ) t 1)
    exact HasCompactSupport.fderiv_apply ℝ η.hasCompactSupport (1 : ℝ)
  obtain ⟨C, hC⟩ := hηD.norm.bddAbove_range_of_hasCompactSupport hηc.norm
  let c := min (R / 2) (1 / (2 * (|C| + 1)))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcC : c * |C| < 1 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (R / 2) (1 / (2 * (|C| + 1)))) (abs_nonneg C)
    change c * |C| ≤ _ at h
    apply h.trans_lt
    rw [← mul_div_right_comm, one_mul, div_lt_iff₀ (by positivity : 0 < 2 * (|C| + 1))]
    linarith [abs_nonneg C]
  let b : Z → ℝ := fun z => c * β z
  have hb : ContDiff ℝ ∞ b := contDiff_const.mul β.contDiff
  have hbBound (z : Z) : 0 ≤ b z ∧ b z ≤ c := by
    exact ⟨mul_nonneg hc.le β.nonneg, (mul_le_mul_of_nonneg_left β.le_one hc.le).trans_eq (mul_one c)⟩
  have hBpos : {z | 0 < b z} = ball z₀ a := by
    ext z
    constructor
    · intro hz
      change 0 < c * β z at hz
      have hβ : β z ≠ 0 := fun h => (ne_of_gt hz) (by rw [h, mul_zero])
      exact (show Function.support β = ball z₀ a from β.support_eq) ▸ hβ
    · intro hz
      exact mul_pos hc (β.pos_of_mem_ball hz)
  have hη0 : η 0 = 1 := η.one_of_mem_closedBall (mem_closedBall_self η.rIn_pos.le)
  have hηout (t : ℝ) (ht : R ≤ |t|) : η t = 0 :=
    η.zero_of_le_dist (by simpa [Real.dist_eq] using ht)
  have hDpos (z : Z) (t : ℝ) : 0 < 1 + b z * deriv (η : ℝ → ℝ) t := by
    have hd : |deriv (η : ℝ → ℝ) t| ≤ |C| :=
      (show ‖deriv (η : ℝ → ℝ) t‖ ≤ C from hC (mem_range_self t)).trans (le_abs_self _)
    have hAbs : |b z * deriv (η : ℝ → ℝ) t| < 1 := by
      rw [abs_mul, abs_of_nonneg (hbBound z).1]
      exact (mul_le_mul (hbBound z).2 hd (abs_nonneg _) hc.le).trans_lt hcC
    linarith [neg_abs_le (b z * deriv (η : ℝ → ℝ) t)]
  obtain ⟨e, he, hes, hesi, hHalf, hInt⟩ :=
    exists_vertical_cap_diffeomorph hb η.contDiff hη0 hR hηout hDpos
  refine ⟨b, e, hb, fun z => ⟨(hbBound z).1, (hbBound z).2.trans_lt
    ((min_le_left _ _).trans_lt (by linarith))⟩, hBpos, hes, hesi, ?_, ?_, hHalf, hInt, ?_, ?_, ?_⟩
  · rintro ⟨z,t⟩ hp
    rw [he]
    have hzero : b z * η t = 0 := by
      by_cases hz : z ∈ ball z₀ a
      · have ht : t ∉ Ioo (-R) R := fun ht => hp ⟨hz,ht⟩
        apply mul_eq_zero.mpr
        exact Or.inr (hηout t (not_lt.mp fun habs => ht (abs_lt.mp habs)))
      · apply mul_eq_zero.mpr
        apply Or.inl
        apply le_antisymm _ (hbBound z).1
        exact le_of_not_gt fun hbz => hz (hBpos ▸ hbz)
    simp [hzero]
  · intro z
    rw [he, hη0, mul_one, zero_add]
  · intro p
    rw [he]
  · intro z
    have hMem : -b z ∈ closedBall (0 : ℝ) η.rIn := by
      rw [mem_closedBall,Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg (hbBound z).1]
      exact (hbBound z).2.trans (min_le_left _ _)
    rw [he,η.one_of_mem_closedBall hMem,mul_one,neg_add_cancel]
  · intro z
    apply strictMono_of_deriv_pos
    intro t
    have hDiff : HasDerivAt (fun v => (e (z,v)).2) (1 + b z * deriv (η : ℝ → ℝ) t) t := by
      simp only [he]
      exact (hasDerivAt_id t).add ((hη.differentiable (by simp) t).hasDerivAt.const_mul (b z))
    rw [hDiff.deriv]
    exact hDpos z t

theorem exists_small_vertical_cap {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] (z₀ : Z) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∃ (b : Z → ℝ) (e : (Z × ℝ) ≃ (Z × ℝ)),
      ContDiff ℝ ∞ b ∧ (∀ z, 0 ≤ b z ∧ b z < R) ∧ {z | 0 < b z} = ball z₀ a ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      EqOn e id (ball z₀ a ×ˢ Ioo (-R) R)ᶜ ∧
      (∀ z, e (z,0) = (z,b z)) ∧
      e '' (univ ×ˢ Ici (0 : ℝ)) = {p | b p.1 ≤ p.2} ∧
      e '' (univ ×ˢ Ioi (0 : ℝ)) = {p | b p.1 < p.2} := by
  obtain ⟨b,e,hb,hBound,hPos,he,hei,hOff,hSeam,hHalf,hInt,_,_,_⟩ :=
    exists_small_vertical_cap_with_graph z₀ ha hR
  exact ⟨b,e,hb,hBound,hPos,he,hei,hOff,hSeam,hHalf,hInt⟩


end LocalCalderon.Global.Cap
