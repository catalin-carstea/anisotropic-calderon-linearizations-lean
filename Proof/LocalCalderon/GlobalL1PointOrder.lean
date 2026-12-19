module

public import Proof.LocalCalderon.GlobalL1InteriorDual
import Proof.LocalCalderon.GlobalPatchTopology
import Proof.LocalCalderon.GlobalPatchG5Patch
import Mathlib
import TauCeti.Analysis.Distribution.ContDiffMapSupportedIn
public import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.TemperedDistribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff
import TauCeti.Analysis.Distribution.Support
import Proof.LocalCalderon.GlobalG11Adm
import Proof.LocalCalderon.GlobalPatchG5Adm
import Proof.LocalCalderon.GlobalPatchMetric
import Proof.LocalCalderon.GlobalPatchG3Ibp

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open Set Filter TopologicalSpace MeasureTheory
open scoped ContDiff Distributions Manifold SchwartzMap Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Ie" => 𝓘(ℝ, E n)

/-- A cutoff affine chart function prescribes a first jet in any neighborhood of its base. -/
theorem exists_supported_firstJet {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (a : ℂ) (d : Fin n → ℂ) :
    ∃ f : smoothScalars n M, tsupport (f : M → ℂ) ⊆ U ∧ (f : M → ℂ) p = a ∧
      ∀ i, dform (n := n) (f : M → ℂ) p (basisAt p i) = d i := by
  let e := extChartAt J p
  have hpS : p ∈ e.source := mem_extChartAt_source p
  have hS : IsOpen e.source := isOpen_extChartAt_source p
  obtain ⟨ρ, -, hρ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := J) p).mem_iff.1
      ((hU.inter hS).mem_nhds ⟨hp, hpS⟩)
  let L : E n →L[ℝ] ℂ :=
    ∑ i, d i • Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  let l : E n → ℂ := fun y => a + L (y - e p)
  have hl : ContDiff ℝ ∞ l := contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  let f : M → ℂ := fun x => (ρ x : ℂ) * l (e x)
  have hfs : ContMDiff J Cc ∞ f := by
    intro x
    by_cases hx : x ∈ e.source
    · have hloc : ContMDiffAt J Ie ∞ e x :=
        (contMDiffOn_extChartAt (I := J) (x := p) x (by simpa [e] using hx)).contMDiffAt (by rw [← extChartAt_source (I := J)]; exact hS.mem_nhds hx)
      have hρc : ContMDiff J Cc ∞ (fun x => (ρ x : ℂ)) :=
        Complex.ofRealCLM.contDiff.contMDiff.comp ρ.contMDiff
      have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) :=
        contDiff_fst.mul contDiff_snd
      exact hm.contMDiff.contMDiffAt.comp x
        (hρc.contMDiffAt.prodMk_space (hl.contMDiff.contMDiffAt.comp x hloc))
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 (fun hxρ => hx (hρ hxρ).2))] with y hy
      simp [f, hy]
  have hevent : f =ᶠ[𝓝 p] l ∘ e := by
    filter_upwards [ρ.eventuallyEq_one] with x hx
    simp [f, hx]
  have hD : HasMFDerivAt J Cc (l ∘ e) p L := by
    have hL' : HasFDerivAt l L (e p) :=
      (L.hasFDerivAt.comp (e p) ((hasFDerivAt_id (e p)).sub_const (e p))).const_add a
    have he : HasMFDerivAt J Ie e p (ContinuousLinearMap.id ℝ (E n)) := by
      have he' := (mdifferentiableAt_extChartAt (I := J) (x := p) (y := p) (mem_chart_source _ p)).hasMFDerivAt
      rw [mfderiv_extChartAt_self] at he'
      exact he'
    have hc := hL'.hasMFDerivAt.comp p he
    have hh : L.comp (ContinuousLinearMap.id ℝ (E n)) = L := ContinuousLinearMap.comp_id L
    exact hh ▸ hc
  refine ⟨⟨f, hfs⟩, ?_, ?_, fun i => ?_⟩
  · have hsub : Function.support (fun x => (ρ x : ℂ)) ⊆ Function.support (ρ : M → ℝ) := by
      intro x hx hzero
      exact hx (by simp [hzero])
    exact (tsupport_mul_subset_left.trans (closure_mono hsub)).trans (hρ.trans inter_subset_left)
  · simpa [l] using hevent.eq_of_nhds
  · rw [dform, (hD.congr_of_eventuallyEq hevent).mfderiv]
    change L (axis i) = d i
    classical
    simp [L, axis, apply_ite ((↑) : ℝ → ℂ), mul_ite]


/-- Arbitrary finite first jets can be realized by smooth tests supported in the given open
neighborhood of the points. Used to recover a jet functional from its action on tests. -/
theorem interiorJetMap_surjective_supported {U : Set M} (hU : IsOpen U) (s : Finset M)
    (hs : (s : Set M) ⊆ U) :
    Function.Surjective
      ((interiorJetMap (n := n) s).comp (supportedSmoothScalars n M U).subtype) := by
  classical
  intro j
  let W (p : {p // p ∈ s}) := U \ ((s : Set M) \ {p.val})
  have hW (p : {p // p ∈ s}) : IsOpen (W p) :=
    hU.sdiff ((s.finite_toSet.sdiff).isClosed)
  have hpW (p : {p // p ∈ s}) : p.val ∈ W p :=
    ⟨hs p.property, fun h => h.2 (mem_singleton p.val)⟩
  choose f hf hF hD using fun p => exists_supported_firstJet (hW p) (hpW p) (j p).1 (j p).2
  let F (p : {p // p ∈ s}) : supportedSmoothScalars n M U := ⟨f p, (hf p).trans sdiff_subset⟩
  refine ⟨∑ p, F p, ?_⟩
  let L := (interiorJetMap (n := n) s).comp (supportedSmoothScalars n M U).subtype
  change L (∑ p, F p) = j
  rw [map_sum]
  funext p
  rw [Finset.sum_apply, Finset.sum_eq_single p]
  · exact Prod.ext (hF p) (funext (hD p))
  · intro q _ hqp
    have hne : p.val ≠ q.val := fun h => hqp (Subtype.ext h.symm)
    have hz : p.val ∉ tsupport (f q : M → ℂ) := fun h =>
      (hf q h).2 ⟨p.property, hne⟩
    have he : (f q : M → ℂ) =ᶠ[𝓝 p.val] (fun _ => (0 : ℂ)) :=
      notMem_tsupport_iff_eventuallyEq.1 hz
    refine Prod.ext he.eq_of_nhds (funext fun i => ?_)
    change dform (n := n) (f q : M → ℂ) p.val (basisAt p.val i) = 0
    rw [dform, he.mfderiv_eq]
    simp; rfl
  · simp


section Symbol

/- The directional derivative and pure-power argument is adapted from
   CalderonPatch.HomogeneousTests in the local anisotropic-calderon-lean-n-package.
   The functions and coefficients here are complex, differentiated over ℝ. -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Ordered differentiation in constant directions, in an open Euclidean chart. -/
def directionalWord (W : List X) (f : X → ℂ) : X → ℂ :=
  W.foldr (fun v g x => fderiv ℝ g x v) f

private theorem directionalWord_append (W V : List X) (f : X → ℂ) :
    directionalWord (W ++ V) f = directionalWord W (directionalWord V f) :=
  List.foldr_append

private theorem directionalWord_smooth (W : List X) {f : X → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (directionalWord W f) := by
  induction W with
  | nil => exact hf
  | cons v W ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem directionalWord_congr_germ (W : List X) {f g : X → ℂ} {x : X}
    (h : f =ᶠ[𝓝 x] g) : directionalWord W f =ᶠ[𝓝 x] directionalWord W g := by
  induction W with
  | nil => exact h
  | cons v W ih => exact ih.fderiv.mono fun x e => DFunLike.congr_fun e v

private theorem directionalWord_add (W : List X) {f g : X → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    directionalWord W (f + g) = directionalWord W f + directionalWord W g := by
  induction W with
  | nil => rfl
  | cons v W ih =>
    funext x
    change fderiv ℝ (directionalWord W (f + g)) x v =
      fderiv ℝ (directionalWord W f) x v + fderiv ℝ (directionalWord W g) x v
    rw [ih, fderiv_add ((directionalWord_smooth W hf).differentiable (by simp) x)
      ((directionalWord_smooth W hg).differentiable (by simp) x)]
    rfl

private theorem directionalWord_mul_of_lower_zero (W : List X) {x : X}
    {a f : X → ℂ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ V : List X, V.length < W.length → directionalWord V f x = 0) :
    directionalWord W (a * f) x = a x * directionalWord W f x := by
  induction W using List.reverseRecOn generalizing a f with
  | nil => rfl
  | append_singleton W v ih =>
    have hmul : directionalWord [v] (a * f) =
        directionalWord [v] a * f + a * directionalWord [v] f := by
      funext y
      change fderiv ℝ (a * f) y v = fderiv ℝ a y v * f y + a y * fderiv ℝ f y v
      rw [fderiv_mul (ha.differentiable (by simp) y) (hf.differentiable (by simp) y)]
      change a y * fderiv ℝ f y v + f y * fderiv ℝ a y v = _
      ring
    simp only [directionalWord_append, hmul]
    rw [directionalWord_add W (f := directionalWord [v] a * f) (g := a * directionalWord [v] f)
      ((directionalWord_smooth [v] ha).mul hf) (ha.mul (directionalWord_smooth [v] hf)), Pi.add_apply,
      ih (directionalWord_smooth [v] ha) hf (fun V hV => hz V (by simp; omega)),
      ih ha (directionalWord_smooth [v] hf) (fun V hV => by
        rw [← directionalWord_append]
        exact hz (V ++ [v]) (by simp; omega)),
      hz W (by simp), mul_zero, zero_add]

/-- Repeated derivatives of homogeneous powers of a linear function. -/
theorem directionalWord_linear_pow (W : List X) (N : ℕ) (l : X →L[ℝ] ℂ) :
    directionalWord W (fun x => (l x) ^ N) = fun x =>
      ((N.descFactorial W.length : ℕ) : ℂ) * (l x) ^ (N - W.length) * (W.map l).prod := by
  induction W with
  | nil => simp [directionalWord]
  | cons v W ih =>
    funext x
    change fderiv ℝ (directionalWord W (fun x => (l x) ^ N)) x v = _
    rw [ih, fderiv_mul_const (by fun_prop), fderiv_const_mul (by fun_prop),
      fderiv_fun_pow _ l.differentiableAt, l.fderiv]
    simp only [nsmul_eq_mul, List.length_cons,
      List.map_cons, List.prod_cons, Nat.descFactorial_succ, Nat.cast_mul]
    have hpow : N - W.length - 1 = N - (W.length + 1) := by omega
    rw [hpow]
    change (W.map l).prod * ((N.descFactorial W.length : ℂ) *
      ((↑(N - W.length) * l x ^ (N - (W.length + 1))) * l v)) = _
    ring

theorem directionalWord_linear_pow_at_zero (W : List X) (N : ℕ) (l : X →L[ℝ] ℂ) :
    directionalWord W (fun x => (l x) ^ N) 0 =
      if W.length = N then (N.factorial : ℂ) * (W.map l).prod else 0 := by
  rw [directionalWord_linear_pow]
  simp only [map_zero]
  rcases lt_trichotomy W.length N with h | h | h
  · simp [h.ne, zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp [h, Nat.descFactorial_self]
  · simp [h.ne', Nat.descFactorial_eq_zero_iff_lt.mpr h]

/-- Testing one term of a differential operator on a homogeneous germ leaves exactly the
principal term at the matching order. Lower coefficient derivatives all vanish. -/
theorem directionalWord_coefficient_principal_term (W V : List X) {a f : X → ℂ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) {N : ℕ} (hN : W.length + V.length ≤ N)
    (l : X →L[ℝ] ℂ) (hg : f =ᶠ[𝓝 0] fun x => (l x) ^ N) :
    directionalWord W (a * directionalWord V f) 0 =
      if W.length + V.length = N then
        a 0 * ((N.factorial : ℂ) * ((W ++ V).map l).prod) else 0 := by
  rw [directionalWord_mul_of_lower_zero W ha (directionalWord_smooth V hf),
    ← directionalWord_append, (directionalWord_congr_germ (W ++ V) hg).eq_of_nhds,
    directionalWord_linear_pow_at_zero, List.length_append, mul_ite, mul_zero]
  intro Z hZ
  rw [← directionalWord_append, (directionalWord_congr_germ (Z ++ V) hg).eq_of_nhds,
    directionalWord_linear_pow_at_zero, List.length_append,
    ite_eq_right (show Z.length + V.length ≠ N by omega)]

private theorem directionalWord_sum {ι : Type*} (s : Finset ι) (W : List X)
    (f : ι → X → ℂ) (h : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    directionalWord W (∑ i ∈ s, f i) = ∑ i ∈ s, directionalWord W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    clear h
    induction W with
    | nil => rfl
    | cons v W ih =>
      funext x
      change fderiv ℝ (directionalWord W 0) x v = 0
      rw [ih]
      rw [show fderiv ℝ (0 : X → ℂ) x = 0 by exact congrFun (fderiv_const (𝕜 := ℝ) (E := X) (0 : ℂ)) x]
      rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      directionalWord_add W (h i (Finset.mem_insert_self _ _)), ih]
    · exact fun j hj => h j (Finset.mem_insert_of_mem hj)
    · change ContDiff ℝ ∞ (fun x => (∑ j ∈ s, f j) x)
      simpa only [Finset.sum_apply] using
        ContDiff.sum (fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem directionalWord_const_smul (W : List X) (c : ℂ) {f : X → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    directionalWord W (c • f) = c • directionalWord W f := by
  induction W with
  | nil => rfl
  | cons v W ih =>
    funext x
    change fderiv ℝ (directionalWord W (c • f)) x v = c * fderiv ℝ (directionalWord W f) x v
    rw [ih]
    change fderiv ℝ (fun y => c * directionalWord W f y) x v = _
    rw [fderiv_const_mul ((directionalWord_smooth W hf).differentiable (by simp) x)]
    rfl

private theorem directionalWord_perm {W V : List X} (h : W.Perm V) {f : X → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    directionalWord W f = directionalWord V f := by
  induction h with
  | nil => rfl
  | cons v h ih => exact congrArg (fun g x => fderiv ℝ g x v) ih
  | swap w v W =>
    let g := directionalWord W f
    have hg : ContDiff ℝ ∞ g := directionalWord_smooth W hf
    funext x
    have hD := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    change fderiv ℝ (fun y => fderiv ℝ g y w) x v =
      fderiv ℝ (fun y => fderiv ℝ g y v) x w
    rw [fderiv_clm_apply hD (differentiableAt_const w),
      fderiv_clm_apply hD (differentiableAt_const v)]
    simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
      using (hg.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) |>.eq v w
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem directionalWord_ofFn (j : ℕ) (v : Fin j → X) {f : X → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    directionalWord (List.ofFn v) f = fun x => iteratedFDeriv ℝ j f x v := by
  induction j with
  | zero => funext x; exact (iteratedFDeriv_zero_apply _).symm
  | succ j ih =>
    rw [List.ofFn_succ]
    change (fun x => fderiv ℝ (directionalWord (List.ofFn fun k => v k.succ) f) x (v 0)) = _
    rw [ih]
    funext x
    have hD := (hf.iteratedFDeriv_right (m := ∞) (by simp) (i := j)).differentiable (by simp) x
    exact (hD.iteratedFDeriv_succ_apply_left' (m := v)).symm

end Symbol

section CoordinateSymbol

open MvPolynomial

def coordinateWord (a : Fin n →₀ ℕ) : List (Fin n) :=
  (List.ofFn (fun i : Fin n => i)).flatMap (fun i => List.replicate (a i) i)

omit [NeZero n] in
private theorem coordinateWord_count_aux (a : Fin n →₀ ℕ) (W : List (Fin n)) (j : Fin n) :
    (W.flatMap (fun i => List.replicate (a i) i)).count j = W.count j * a j := by
  induction W with
  | nil => simp
  | cons i W ih =>
    rw [List.flatMap_cons, List.count_append, List.count_replicate, ih, List.count_cons]
    by_cases e : i = j
    · subst i; simp [Nat.add_mul, Nat.add_comm]
    · simp [e]

omit [NeZero n] in
private theorem coordinateWord_count (a : Fin n →₀ ℕ) (j : Fin n) :
    (coordinateWord a).count j = a j := by
  rw [coordinateWord, coordinateWord_count_aux]
  have h : (Finset.univ.filter fun i : Fin n => i = j) = {j} := by ext i; simp
  simp [h]

omit [NeZero n] in
private theorem coordinateWord_length (a : Fin n →₀ ℕ) : (coordinateWord a).length = a.degree := by
  have hSupp : (coordinateWord a).toFinset = a.support := by
    ext i
    rw [List.mem_toFinset, ← List.count_pos_iff, coordinateWord_count, Finsupp.mem_support_iff]
    omega
  rw [← List.sum_toFinset_count_eq_length, hSupp]
  simp only [coordinateWord_count]
  rfl

omit [NeZero n] in
private theorem coordinateWord_product (a : Fin n →₀ ℕ) (z : Fin n → ℂ) :
    ((coordinateWord a).map z).prod = a.prod (fun i k => z i ^ k) := by
  rw [Finset.prod_list_map_count]
  simp only [coordinateWord_count, Finsupp.prod]
  congr 1
  ext i
  rw [List.mem_toFinset, ← List.count_pos_iff, coordinateWord_count, Finsupp.mem_support_iff]
  omega

/-- Evaluate the constant-coefficient differential symbol at the origin. -/
def applyPointSymbol (P : MvPolynomial (Fin n) ℂ) (f : E n → ℂ) : ℂ :=
  ∑ a ∈ P.support, P.coeff a * directionalWord ((coordinateWord a).map axis) f 0

/-- The principal symbol polynomial from the second-order coefficient matrix. -/
def principalQuadratic (A : Fin n → Fin n → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ i, ∑ j, C (A i j) * X i * X j

/-- A smooth second-order differential operator on the coordinate space. -/
def chartSecondOrder (A : Fin n → Fin n → E n → ℂ) (B : Fin n → E n → ℂ)
    (C₀ f : E n → ℂ) : E n → ℂ :=
  (∑ i, ∑ j, A i j * directionalWord [axis i, axis j] f) +
    (∑ i, B i * directionalWord [axis i] f) + C₀ * f

omit [NeZero n] in
private theorem coordinatePartial_chartSecondOrder_power
    {A : Fin n → Fin n → E n → ℂ} {B : Fin n → E n → ℂ} {C₀ : E n → ℂ}
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hC₀ : ContDiff ℝ ∞ C₀) {f : E n → ℂ} (hf : ContDiff ℝ ∞ f)
    {k : ℕ} (a : Fin n →₀ ℕ) (ha : a.degree ≤ k)
    (l : E n →L[ℝ] ℂ) (h : f =ᶠ[𝓝 0] fun x => (l x) ^ (k + 2)) :
    directionalWord ((coordinateWord a).map axis) (chartSecondOrder A B C₀ f) 0 =
      if a.degree = k then (↑(k + 2).factorial : ℂ) * a.prod (fun i e => (l (axis i)) ^ e) *
        eval (fun i => l (axis i)) (principalQuadratic (fun i j => A i j 0)) else 0 := by
  let W := (coordinateWord a).map axis
  have hW : W.length = a.degree := by simp [W, coordinateWord_length]
  let u (i j : Fin n) := A i j * directionalWord [axis i, axis j] f
  let v (i : Fin n) := B i * directionalWord [axis i] f
  have hu (i j : Fin n) : ContDiff ℝ ∞ (u i j) := (hA i j).mul (directionalWord_smooth _ hf)
  have hv (i : Fin n) : ContDiff ℝ ∞ (v i) := (hB i).mul (directionalWord_smooth _ hf)
  have huSum (i : Fin n) : ContDiff ℝ ∞ (∑ j, u i j) := by
    change ContDiff ℝ ∞ (fun x => (∑ j, u i j) x)
    simpa only [Finset.sum_apply] using ContDiff.sum (s := Finset.univ) (fun j _ => hu i j)
  have hU : ContDiff ℝ ∞ (∑ i, ∑ j, u i j) := by
    change ContDiff ℝ ∞ (fun x => (∑ i, ∑ j, u i j) x)
    simpa only [Finset.sum_apply] using ContDiff.sum (s := Finset.univ) (fun i _ => huSum i)
  have hV : ContDiff ℝ ∞ (∑ i, v i) := by
    change ContDiff ℝ ∞ (fun x => (∑ i, v i) x)
    simpa only [Finset.sum_apply] using ContDiff.sum (s := Finset.univ) (fun i _ => hv i)
  change directionalWord W ((∑ i, ∑ j, u i j) + (∑ i, v i) + C₀ * f) 0 = _
  rw [directionalWord_add W (f := (∑ i, ∑ j, u i j) + (∑ i, v i)) (g := C₀ * f)
      (hU.add hV) (hC₀.mul hf), Pi.add_apply,
    directionalWord_add W (f := ∑ i, ∑ j, u i j) (g := ∑ i, v i) hU hV, Pi.add_apply,
    directionalWord_sum _ W _ (fun i _ => huSum i), directionalWord_sum _ W _ (fun i _ => hv i)]
  simp_rw [directionalWord_sum _ W (u _) (fun j _ => hu _ j)]
  have hv₀ (i : Fin n) : directionalWord W (v i) 0 = 0 := by
    have h' := directionalWord_coefficient_principal_term W [axis i] (hB i) hf
      (by rw [hW]; simp; omega) l h
    simpa only [v, List.length_singleton, hW, ite_eq_right (show a.degree + 1 ≠ k + 2 by omega)] using h'
  have hc₀ : directionalWord W (C₀ * f) 0 = 0 := by
    have h' := directionalWord_coefficient_principal_term W [] hC₀ hf
      (by rw [hW]; simp; omega) l h
    simpa only [directionalWord, List.foldr_nil, List.length_nil, hW, add_zero,
      ite_eq_right (show a.degree ≠ k + 2 by omega)] using h'
  have hu₀ (i j : Fin n) : directionalWord W (u i j) 0 =
      if a.degree = k then (↑(k + 2).factorial : ℂ) * a.prod (fun i e => (l (axis i)) ^ e) *
        (A i j 0 * l (axis i) * l (axis j)) else 0 := by
    have h' := directionalWord_coefficient_principal_term W [axis i, axis j] (hA i j) hf
      (by rw [hW]; simp; omega) l h
    simpa only [u, List.length_cons, List.length_nil, Nat.zero_add, hW, Nat.add_right_cancel_iff,
      List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, one_mul, W, List.map_map, Function.comp_def, coordinateWord_product,
      mul_assoc, mul_comm, mul_left_comm] using h'
  simp only [Finset.sum_apply, hu₀, hv₀, hc₀, Finset.sum_const_zero, add_zero,
    principalQuadratic, map_sum, map_mul, eval_C, eval_X]
  by_cases hk : a.degree = k
  · simp only [hk, ite_true, Finset.mul_sum]
  · simp only [ite_eq_right hk, Finset.sum_const_zero]

/-- The top polynomial of a point-supported distribution is multiplied by the
quadratic principal symbol. This is tested on a cutoff power of a linear coordinate. -/
theorem applyPointSymbol_chartSecondOrder_power
    {A : Fin n → Fin n → E n → ℂ} {B : Fin n → E n → ℂ} {C₀ : E n → ℂ}
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hC₀ : ContDiff ℝ ∞ C₀) {f : E n → ℂ} (hf : ContDiff ℝ ∞ f)
    (P : MvPolynomial (Fin n) ℂ) (l : E n →L[ℝ] ℂ)
    (h : f =ᶠ[𝓝 0] fun x => (l x) ^ (P.totalDegree + 2)) :
    applyPointSymbol P (chartSecondOrder A B C₀ f) = (↑(P.totalDegree + 2).factorial : ℂ) *
      eval (fun i => l (axis i))
        (homogeneousComponent P.totalDegree P * principalQuadratic (fun i j => A i j 0)) := by
  let k := P.totalDegree
  let ξ (i : Fin n) := l (axis i)
  let Q := eval ξ (principalQuadratic (fun i j => A i j 0))
  unfold applyPointSymbol
  calc
    _ = ∑ a ∈ P.support with a.degree = k,
        P.coeff a * ((↑(k + 2).factorial : ℂ) * a.prod (fun i e => ξ i ^ e) * Q) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      rw [coordinatePartial_chartSecondOrder_power hA hB hC₀ hf a (le_totalDegree ha) l h,
        mul_ite, mul_zero]
    _ = _ := by
      rw [map_mul, homogeneousComponent_apply, map_sum]
      simp only [eval_monomial]
      change _ = (↑(k + 2).factorial : ℂ) *
        ((∑ a ∈ P.support with a.degree = k, P.coeff a * a.prod (fun i e => ξ i ^ e)) * Q)
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

omit [NeZero n] in
private theorem topHomogeneous_ne_zero {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  obtain ⟨a, ha, hdeg⟩ :=
    Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hP) (fun a => a.degree)
  change P.totalDegree = a.degree at hdeg
  intro h
  have hh := congrArg (fun Q : MvPolynomial (Fin n) ℂ => Q.coeff a) h
  change (homogeneousComponent P.totalDegree P).coeff a = (0 : MvPolynomial (Fin n) ℂ).coeff a at hh
  rw [coeff_homogeneousComponent, ite_eq_left hdeg.symm] at hh
  exact (mem_support_iff.mp ha) (by simpa using hh)

omit [NeZero n] in
/-- A test with any prescribed smooth germ at the origin inside a fixed compact neighborhood. -/
private theorem exists_compactTest_germ {K : Compacts (E n)} (hK : (K : Set (E n)) ∈ 𝓝 0)
    {u : E n → ℂ} (hu : ContDiff ℝ ∞ u) :
    ∃ f : 𝓓_{K}(E n, ℂ), (f : E n → ℂ) =ᶠ[𝓝 0] u := by
  obtain ⟨r, hr, hrK⟩ := _root_.Metric.mem_nhds_iff.mp hK
  let χ : ContDiffBump (0 : E n) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχ : tsupport (χ : E n → ℝ) ⊆ K := by
    rw [χ.tsupport_eq]
    exact (_root_.Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hrK
  let f : 𝓓_{K}(E n, ℂ) := ⟨fun x => (χ x : ℂ) * u x,
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hu, fun x hx => by
      change (χ x : ℂ) * u x = 0
      rw [image_eq_zero_of_notMem_tsupport (fun hc => hx (hχ hc)), Complex.ofReal_zero, zero_mul]⟩
  refine ⟨f, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with x hx
  change (χ x : ℂ) * u x = u x
  change χ x = 1 at hx
  simp [hx]

/-- If composing a point symbol with the second-order operator yields a functional of first jets,
the point symbol vanishes. No positivity is needed beyond a nonzero principal polynomial. -/
theorem pointSymbol_zero_of_chartSecondOrder_firstJet
    {K : Compacts (E n)} (hK : (K : Set (E n)) ∈ 𝓝 0)
    {A : Fin n → Fin n → E n → ℂ} {B : Fin n → E n → ℂ} {C₀ : E n → ℂ}
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hC₀ : ContDiff ℝ ∞ C₀) (hPrincipal : principalQuadratic (fun i j => A i j 0) ≠ 0)
    (P : MvPolynomial (Fin n) ℂ)
    (hFirst : ∀ f : 𝓓_{K}(E n, ℂ), f 0 = 0 → fderiv ℝ (f : E n → ℂ) 0 = 0 →
      applyPointSymbol P (chartSecondOrder A B C₀ f) = 0) : P = 0 := by
  by_contra hP
  let Q := homogeneousComponent P.totalDegree P * principalQuadratic (fun i j => A i j 0)
  have hQ : Q ≠ 0 := mul_ne_zero (topHomogeneous_ne_zero hP) hPrincipal
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin n → ℂ, eval ξ Q ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (MvPolynomial.funext (fun z => by simpa using h z))
  let l : E n →L[ℝ] ℂ :=
    ∑ i, ξ i • Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hl : (fun i => l (axis i)) = ξ := by
    funext i
    simp [l, axis, apply_ite ((↑) : ℝ → ℂ), mul_ite]
  obtain ⟨f, hf⟩ := exists_compactTest_germ hK (l.contDiff.pow (P.totalDegree + 2))
  have h0 : f 0 = 0 := by
    rw [hf.eq_of_nhds, map_zero, zero_pow (by omega : P.totalDegree + 2 ≠ 0)]
  have h1 : fderiv ℝ (f : E n → ℂ) 0 = 0 := by
    rw [hf.fderiv_eq, fderiv_fun_pow _ l.differentiableAt, l.fderiv, map_zero,
      zero_pow (by omega : P.totalDegree + 2 - 1 ≠ 0), nsmul_zero]
    ext x
    change (0 : ℂ) * l x = 0
    simp
  have h := hFirst f h0 h1
  rw [applyPointSymbol_chartSecondOrder_power hA hB hC₀ f.contDiff P l hf, hl] at h
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hξ) h

private def applyPointSymbolLinear (f : E n → ℂ) : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ :=
  (Finsupp.lsum ℂ fun a : Fin n →₀ ℕ =>
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (directionalWord ((coordinateWord a).map axis) f 0)).comp
      (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

private theorem applyPointSymbolLinear_monomial (f : E n → ℂ) (a : Fin n →₀ ℕ) (c : ℂ) :
    applyPointSymbolLinear f (MvPolynomial.monomial a c) =
      c * directionalWord ((coordinateWord a).map axis) f 0 := by
  change Finsupp.lsum ℂ _ (Finsupp.single a c) = _
  rw [Finsupp.lsum_single]
  rfl

private theorem applyPointSymbolLinear_eq (f : E n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    applyPointSymbolLinear f P = applyPointSymbol P f := by
  conv_lhs => rw [P.as_sum, map_sum]
  simp only [applyPointSymbol, applyPointSymbolLinear_monomial]

private def coordinateDegree {j : ℕ} (idx : Fin j → Fin n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (List.ofFn idx).count i)

private theorem coordinateDerivative_eq (j : ℕ) (idx : Fin j → Fin n) {f : E n → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    directionalWord ((coordinateWord (coordinateDegree idx)).map axis) f =
      fun x => iteratedFDeriv ℝ j f x (fun k => axis (idx k)) := by
  have hperm : (coordinateWord (coordinateDegree idx)).Perm (List.ofFn idx) :=
    List.perm_iff_count.2 fun i => (coordinateWord_count _ i).trans rfl
  rw [directionalWord_perm (hperm.map axis) hf, List.map_ofFn, directionalWord_ofFn _ _ hf]
  rfl

private abbrev FiniteDerivativeIndex (N : ℕ) := Σ j : Fin (N + 1), Fin j.val → Fin n

private def finiteDerivativeMap (N : ℕ) :
    𝓢(E n, ℂ) →ₗ[ℂ] (FiniteDerivativeIndex (n := n) N → ℂ) where
  toFun f k := directionalWord (List.ofFn fun i => axis (k.2 i)) f 0
  map_add' f g := by
    funext k
    exact congrFun (directionalWord_add _ (f.smooth ⊤) (g.smooth ⊤)) 0
  map_smul' c f := by
    funext k
    exact congrFun (directionalWord_const_smul _ c (f.smooth ⊤)) 0

private theorem finiteDerivativeMap_eq_zero_imp (N : ℕ) (f : 𝓢(E n, ℂ))
    (hf : finiteDerivativeMap N f = 0) {j : ℕ} (hj : j ≤ N) :
    iteratedFDeriv ℝ j (f : E n → ℂ) 0 = 0 := by
  ext v
  let L := iteratedFDeriv ℝ j (f : E n → ℂ) 0
  have hL (idx : Fin j → Fin n) : L (fun k => axis (idx k)) = 0 := by
    have h := congrFun hf ⟨⟨j, by omega⟩, idx⟩
    exact (congrFun (directionalWord_ofFn j (fun k => axis (idx k)) (f.smooth ⊤)) 0).symm.trans h
  have hv : v = fun i => ∑ k : Fin n, v i k • axis k := funext fun i => eq_sum_axis (v i)
  change L v = 0
  rw [hv, L.map_sum]
  simp only [ContinuousMultilinearMap.map_smul_univ, hL, smul_zero, Finset.sum_const_zero]

/-- A tempered distribution supported at the origin is represented by a polynomial in the
coordinate derivatives at that point. The finite-order theorem comes from Tau Ceti. -/
theorem exists_pointSymbol_of_tempered_point_support (T : 𝓢'(E n, ℂ))
    (hT : Distribution.dsupport T ⊆ {0}) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ f : 𝓢(E n, ℂ), T f = applyPointSymbol P f := by
  classical
  obtain ⟨N, hN⟩ :=
    Distribution.TemperedDistribution.exists_apply_eq_zero_of_dsupport_subset_singleton hT
  let J₀ := finiteDerivativeMap (n := n) N
  let T₀ := PointwiseConvergenceCLM.coeLM ℂ 𝓢(E n, ℂ) ℂ T
  have hker : J₀.ker ≤ T₀.ker := by
    intro f hf
    exact LinearMap.mem_ker.2 (hN f (fun _ hj => finiteDerivativeMap_eq_zero_imp N f
      (LinearMap.mem_ker.1 hf) hj))
  let Q := J₀.ker.liftQ T₀ hker
  let S : J₀.range →ₗ[ℂ] ℂ := Q.comp (LinearMap.quotKerEquivRange J₀).symm.toLinearMap
  obtain ⟨L, hL⟩ := LinearMap.exists_extend S
  have hLf (f : 𝓢(E n, ℂ)) : L (J₀ f) = T f := by
    have h := DFunLike.congr_fun hL (J₀.rangeRestrict f)
    change L (J₀ f) = Q ((LinearMap.quotKerEquivRange J₀).symm (J₀.rangeRestrict f)) at h
    have he : (LinearMap.quotKerEquivRange J₀).symm (J₀.rangeRestrict f) = J₀.ker.mkQ f := by
      apply (LinearMap.quotKerEquivRange J₀).injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [he] at h
    exact h
  let c (k : FiniteDerivativeIndex (n := n) N) := L (Pi.single k 1)
  let P : MvPolynomial (Fin n) ℂ := ∑ k, MvPolynomial.monomial (coordinateDegree k.2) (c k)
  refine ⟨P, fun f => ?_⟩
  rw [← applyPointSymbolLinear_eq, ← hLf, ← Finset.univ_sum_single (J₀ f), map_sum]
  change _ = applyPointSymbolLinear f (∑ k, MvPolynomial.monomial (coordinateDegree k.2) (c k))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [applyPointSymbolLinear_monomial, coordinateDerivative_eq _ _ (f.smooth ⊤)]
  have hsingle : Pi.single k (J₀ f k) = (J₀ f k) • Pi.single k (1 : ℂ) := by
    funext z
    by_cases hz : z = k <;> simp [hz]
  rw [hsingle, map_smul]
  rw [smul_eq_mul, mul_comm]
  congr 1
  exact congrFun (directionalWord_ofFn k.1.val (fun j => axis (k.2 j)) (f.smooth ⊤)) 0

private theorem directionalWord_zero (W : List (E n)) :
    directionalWord W (0 : E n → ℂ) = 0 := by
  induction W with
  | nil => rfl
  | cons v W ih =>
    funext x
    change fderiv ℝ (directionalWord W 0) x v = 0
    rw [ih, show fderiv ℝ (0 : E n → ℂ) x = 0 by
      exact congrFun (fderiv_const (𝕜 := ℝ) (E := E n) (0 : ℂ)) x]
    rfl

/-- Apply the chart operator to a compact test without enlarging its support. -/
def chartSecondOrderTest {K : Compacts (E n)}
    {A : Fin n → Fin n → E n → ℂ} {B : Fin n → E n → ℂ} {C₀ : E n → ℂ}
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hC₀ : ContDiff ℝ ∞ C₀) (f : 𝓓_{K}(E n, ℂ)) : 𝓓_{K}(E n, ℂ) where
  toFun := chartSecondOrder A B C₀ f
  contDiff' := by
    have h2 : ContDiff ℝ ∞ (fun x => ∑ i, ∑ j, A i j x * directionalWord [axis i, axis j] f x) :=
      ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hA i j).mul (directionalWord_smooth _ f.contDiff)
    have h1 : ContDiff ℝ ∞ (fun x => ∑ i, B i x * directionalWord [axis i] f x) :=
      ContDiff.sum fun i _ => (hB i).mul (directionalWord_smooth _ f.contDiff)
    show ContDiff ℝ ∞ (fun x => chartSecondOrder A B C₀ f x)
    simpa only [chartSecondOrder, Pi.add_apply, Pi.mul_apply, Finset.sum_apply] using
      (h2.add h1).add (hC₀.mul f.contDiff)
  zero_on_compl' := by
    intro x hx
    have hg : (f : E n → ℂ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [K.isCompact.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact f.zero_on_compl hy
    have hD (W : List (E n)) : directionalWord W f x = 0 := by
      rw [(directionalWord_congr_germ W hg).eq_of_nhds, directionalWord_zero]
      rfl
    simp only [chartSecondOrder, Pi.add_apply, Pi.mul_apply, Finset.sum_apply,
      hD, hg.eq_of_nhds, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]

/-- A tempered distribution supported at a point is zero if its transpose composition with
a second-order operator depends only on first jets. -/
theorem tempered_point_support_zero_of_chartSecondOrder_firstJet
    {K : Compacts (E n)} (hK : (K : Set (E n)) ∈ 𝓝 0)
    {A : Fin n → Fin n → E n → ℂ} {B : Fin n → E n → ℂ} {C₀ : E n → ℂ}
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hC₀ : ContDiff ℝ ∞ C₀) (hPrincipal : principalQuadratic (fun i j => A i j 0) ≠ 0)
    (T : 𝓢'(E n, ℂ)) (hT : Distribution.dsupport T ⊆ {0})
    (hFirst : ∀ f : 𝓓_{K}(E n, ℂ), f 0 = 0 → fderiv ℝ (f : E n → ℂ) 0 = 0 →
      T (ContDiffMapSupportedIn.toSchwartzMapCLM ℂ (chartSecondOrderTest hA hB hC₀ f)) = 0) :
    T = 0 := by
  obtain ⟨P, hP⟩ := exists_pointSymbol_of_tempered_point_support T hT
  have hP0 : P = 0 := pointSymbol_zero_of_chartSecondOrder_firstJet hK hA hB hC₀ hPrincipal P
    (fun f h0 h1 => by
      have h := hFirst f h0 h1
      rw [hP, ContDiffMapSupportedIn.coe_toSchwartzMapCLM] at h
      exact h)
  ext f
  simp [hP, hP0, applyPointSymbol]

end CoordinateSymbol

section Punctures

open _root_.Metric

omit [NeZero n] in
/-- A punctured Euclidean ball is path connected in dimension at least two. -/
theorem interior_isPathConnected_punctured_ball (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball (0 : E n) r \ {0}) := by
  have hdim : 1 < Module.rank ℝ (E n) := by
    rw [← Module.finrank_eq_rank]
    have hfin : Module.finrank ℝ (E n) = n := by simp [E]
    rw [hfin]
    exact_mod_cast (show 1 < n by omega)
  let F : ℝ × E n → E n := fun z => z.1 • z.2
  have hF : Continuous F := continuous_fst.smul continuous_snd
  have heq : F '' (Ioo 0 r ×ˢ sphere (0 : E n) 1) = ball (0 : E n) r \ {0} := by
    ext x
    constructor
    · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      have hnV : ‖v‖ = 1 := by simpa [dist_eq_norm] using hv
      have hnF : ‖F (t, v)‖ = t := by simp [F, norm_smul, abs_of_pos ht.1, hnV]
      refine ⟨?_, ?_⟩
      · simpa [mem_ball, dist_eq_norm, hnF] using ht.2
      · intro hh
        have hzero : F (t, v) = 0 := hh
        rw [hzero, norm_zero] at hnF
        exact ht.1.ne' hnF.symm
    · intro hx
      have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => hx.2 h)
      refine ⟨⟨‖x‖, ‖x‖⁻¹ • x⟩, ⟨⟨hnorm, ?_⟩, ?_⟩, ?_⟩
      · simpa only [mem_ball, dist_eq_norm, sub_zero] using hx.1
      · change dist (‖x‖⁻¹ • x) 0 = 1
        simp [dist_eq_norm, norm_smul, hnorm.ne']
      · change ‖x‖ • (‖x‖⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
  rw [← heq]
  exact ((convex_Ioo (0 : ℝ) r).isPathConnected (nonempty_Ioo.mpr hr)).prod
    (isPathConnected_sphere hdim 0 (by norm_num)) |>.image hF

/-- A preconnected open set stays preconnected after puncturing if each puncture has arbitrarily
small neighborhoods whose complements of the removed set are nonempty and preconnected. -/
theorem isPreconnected_sdiff_of_punctured_nhds {Y : Type*} [TopologicalSpace Y]
    {U S : Set Y} (hU : IsOpen U) (hS : IsClosed S) (hconn : IsPreconnected U)
    (hLocal : ∀ p ∈ U ∩ S, ∀ V, IsOpen V → p ∈ V → ∃ B,
      IsOpen B ∧ p ∈ B ∧ B ⊆ U ∩ V ∧ IsConnected (B \ S)) :
    IsPreconnected (U \ S) := by
  let W := U \ S
  have hW : IsOpen W := hU.sdiff hS
  have hdense : U ⊆ closure W := by
    intro p hp
    by_cases h : p ∈ S
    · rw [_root_.mem_closure_iff]
      intro V hV hpV
      obtain ⟨B, _, _, hB, hBc⟩ := hLocal p ⟨hp, h⟩ V hV hpV
      obtain ⟨x, hx⟩ := hBc.nonempty
      exact ⟨x, (hB hx.1).2, (hB hx.1).1, hx.2⟩
    · exact subset_closure ⟨hp, h⟩
  intro a b ha hb hab hWa hWb
  by_contra hnone
  let L := W ∩ a
  let R := W ∩ b
  have hUnion : W = L ∪ R := by
    ext x
    constructor
    · intro hx
      exact (hab hx).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
    · exact fun h => h.elim And.left And.left
  have hCover : U ⊆ closure L ∪ closure R := by
    rw [← closure_union, ← hUnion]
    exact hdense
  have hLc : (U ∩ closure L).Nonempty := by
    obtain ⟨p, hp⟩ := hWa
    exact ⟨p, hp.1.1, subset_closure hp⟩
  have hRc : (U ∩ closure R).Nonempty := by
    obtain ⟨p, hp⟩ := hWb
    exact ⟨p, hp.1.1, subset_closure hp⟩
  obtain ⟨p, hpU, hpL, hpR⟩ :=
    isPreconnected_closed_iff.mp hconn (closure L) (closure R)
      isClosed_closure isClosed_closure hCover hLc hRc
  by_cases hpS : p ∈ S
  · obtain ⟨B, hBo, hpB, hBsub, hBc⟩ :=
      hLocal p ⟨hpU, hpS⟩ univ isOpen_univ (mem_univ p)
    have hBW : B \ S ⊆ W := fun x hx => ⟨(hBsub hx.1).1, hx.2⟩
    obtain ⟨l, hlB, hlW, hla⟩ := _root_.mem_closure_iff.mp hpL B hBo hpB
    obtain ⟨r, hrB, hrW, hrb⟩ := _root_.mem_closure_iff.mp hpR B hBo hpB
    obtain ⟨x, hx, hxa, hxb⟩ :=
      hBc.isPreconnected a b ha hb (hBW.trans hab) ⟨l, ⟨hlB, hlW.2⟩, hla⟩
        ⟨r, ⟨hrB, hrW.2⟩, hrb⟩
    exact hnone ⟨x, hBW hx, hxa, hxb⟩
  · have hpW : p ∈ W := ⟨hpU, hpS⟩
    rcases hab hpW with hpa | hpb
    · obtain ⟨x, hxa, hxW, hxb⟩ := _root_.mem_closure_iff.mp hpR a ha hpa
      exact hnone ⟨x, hxW, hxa, hxb⟩
    · obtain ⟨x, hxb, hxW, hxa⟩ := _root_.mem_closure_iff.mp hpL b hb hpb
      exact hnone ⟨x, hxW, hxa, hxb⟩

/-- Around each selected point, a sufficiently small punctured chart is connected and
avoids the other selected points. -/
theorem exists_punctured_chart_nhds (hn : 2 ≤ n) (s : Finset M)
    (p : M) (hp : p ∈ (J).interior M ∩ (s : Set M))
    (V : Set M) (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ B, IsOpen B ∧ p ∈ B ∧ B ⊆ (J).interior M ∩ V ∧ IsConnected (B \ (s : Set M)) := by
  let U := (J).interior M
  have hU : IsOpen U := (J).isOpen_interior (n := ∞) (by simp)
  let O := (U ∩ V) \ ((s : Set M) \ {p})
  have hO : IsOpen O := (hU.inter hV).sdiff (s.finite_toSet.sdiff.isClosed)
  have hpO : p ∈ O := ⟨⟨hp.1, hpV⟩, fun h => h.2 rfl⟩
  let e := extChartAt J p
  let y₀ := e p
  have hps : p ∈ e.source := mem_extChartAt_source p
  have hyt : y₀ ∈ interior e.target :=
    ((J).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p)
      (mem_chart_source _ p)).mp hp.1
  let D := interior e.target ∩ e.symm ⁻¹' O
  have hDo : IsOpen D :=
    ((continuousOn_extChartAt_symm (I := J) p).mono interior_subset).isOpen_inter_preimage
      isOpen_interior hO
  have hyD : y₀ ∈ D := ⟨hyt, by change e.symm (e p) ∈ O; rw [e.left_inv hps]; exact hpO⟩
  obtain ⟨r, hr, hball⟩ := _root_.Metric.mem_nhds_iff.mp (hDo.mem_nhds hyD)
  let B := e.source ∩ e ⁻¹' ball y₀ r
  have hBo : IsOpen B :=
    (continuousOn_extChartAt (I := J) p).isOpen_inter_preimage
      (isOpen_extChartAt_source p) isOpen_ball
  have hpB : p ∈ B := ⟨hps, mem_ball_self hr⟩
  have hBO : B ⊆ O := by
    intro x hx
    have h := (hball hx.2).2
    change e.symm (e x) ∈ O at h
    rwa [e.left_inv hx.1] at h
  refine ⟨B, hBo, hpB, hBO.trans sdiff_subset, ?_⟩
  let f : E n → M := fun y => e.symm (y₀ + y)
  have htrans {y : E n} (hy : y ∈ ball (0 : E n) r) : y₀ + y ∈ ball y₀ r := by
    simpa [mem_ball, dist_eq_norm, add_sub_cancel_left] using hy
  have htarget {y : E n} (hy : y ∈ ball (0 : E n) r) : y₀ + y ∈ e.target :=
    interior_subset (hball (htrans hy)).1
  have hf : ContinuousOn f (ball (0 : E n) r \ {0}) :=
    (continuousOn_extChartAt_symm (I := J) p).comp (continuous_const.add continuous_id).continuousOn
      (fun _ hy => htarget hy.1)
  have himage : f '' (ball (0 : E n) r \ {0}) = B \ (s : Set M) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hz := e.right_inv (htarget hy.1)
      have hyB : f y ∈ B := by
        refine ⟨e.map_target (htarget hy.1), ?_⟩
        change e (e.symm (y₀ + y)) ∈ ball y₀ r
        rw [hz]
        exact htrans hy.1
      refine ⟨hyB, ?_⟩
      intro hs
      have hne : f y ≠ p := by
        intro he
        have hzero : y₀ + y = y₀ := hz.symm.trans (congrArg (fun x => e x) he)
        exact hy.2 (add_left_cancel (hzero.trans (add_zero y₀).symm))
      exact (hBO hyB).2 ⟨hs, hne⟩
    · intro hx
      refine ⟨e x - y₀, ⟨?_, ?_⟩, ?_⟩
      · have hxB : e x ∈ ball y₀ r := hx.1.2
        simpa only [mem_ball, dist_eq_norm, sub_zero] using hxB
      · intro h
        have heq : e x = e p := sub_eq_zero.mp h
        exact hx.2 ((e.injOn hx.1.1 hps heq).symm ▸ hp.2)
      · change e.symm (y₀ + (e x - y₀)) = x
        rw [add_sub_cancel, e.left_inv hx.1.1]
  rw [← himage]
  exact (interior_isPathConnected_punctured_ball hn hr).isConnected.image f hf

/-- The punctured interior is preconnected. -/
theorem isPreconnected_interior_sdiff_finset [ConnectedSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (hn : 2 ≤ n) (s : Finset M) :
    IsPreconnected ((J).interior M \ (s : Set M)) :=
  isPreconnected_sdiff_of_punctured_nhds ((J).isOpen_interior (n := ∞) (by simp))
    s.finite_toSet.isClosed (isConnected_interior n M).isPreconnected (exists_punctured_chart_nhds hn s)

/-- A nonempty open interior source region has a point outside any given finite set. -/
theorem open_interior_sdiff_finset_nonempty (hn : 2 ≤ n) (s : Finset M)
    {V : Set M} (hV : IsOpen V) (hne : V.Nonempty) (hVi : V ⊆ (J).interior M) :
    (V \ (s : Set M)).Nonempty := by
  obtain ⟨p, hp⟩ := hne
  by_cases hps : p ∈ s
  · obtain ⟨B, _, _, hB, hconn⟩ := exists_punctured_chart_nhds hn s p ⟨hVi hp, hps⟩ V hV hp
    obtain ⟨x, hx⟩ := hconn.nonempty
    exact ⟨x, (hB hx.1).2, hx.2⟩
  · exact ⟨p, hp, hps⟩

end Punctures

/-- The annihilator vanishes locally throughout the punctured interior. -/
theorem punctured_interior_subset_localJetZeroSet
    [ConnectedSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    (s : Finset M) (hs : ∀ p ∈ s, p ∈ (J).interior M)
    (T : InteriorJetData (n := n) s →ₗ[ℂ] ℂ)
    {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty) (hEi : E₀ ⊆ (J).interior M)
    (hT : ∀ f : supportedSmoothScalars n M E₀, T (interiorJetMap s (R f)) = 0) :
    ((J).interior M \ (s : Set M)) ⊆ localJetZeroSet (T.comp ((interiorJetMap s).comp R)) := by
  let Z := localJetZeroSet (T.comp ((interiorJetMap s).comp R))
  have hZo : IsOpen Z := isOpen_localJetZeroSet _
  have hEZ : E₀ ⊆ Z := fun x hx => ⟨E₀, hE₀, hx, hT⟩
  have hneZ : (((J).interior M \ (s : Set M)) ∩ Z).Nonempty := by
    obtain ⟨x, hx, hxs⟩ := open_interior_sdiff_finset_nonempty hn s hE₀ hne hEi
    exact ⟨x, ⟨hEi hx, hxs⟩, hEZ hx⟩
  apply (isPreconnected_interior_sdiff_finset hn s).subset_of_closure_inter_subset hZo hneZ
  rintro x ⟨hxZ, hxi, hxs⟩
  have ho := s.finite_toSet.isClosed.isOpen_compl
  obtain ⟨W, hW, hxW, hWcl⟩ := isCompact_singleton.exists_isOpen_closure_subset
    (show (s : Set M)ᶜ ∈ 𝓝ˢ ({x} : Set M) by rw [nhdsSet_singleton]; exact ho.mem_nhds hxs)
  obtain ⟨c, hcx, hconn, hcW⟩ := GP.exists_patch hxi hW (hxW rfl)
  have hpC : x ∈ c.φ '' (c.U : Set (E n)) := ⟨0, c.zero_mem, hcx⟩
  have hsep : Disjoint (s : Set M) (closure (c.φ '' (c.U : Set (E n)))) :=
    Set.disjoint_left.2 fun y hy hc => (hWcl (closure_mono hcW hc)) hy
  have hmeet : ((c.φ '' (c.U : Set (E n))) ∩ Z).Nonempty :=
    mem_closure_iff.mp hxZ _ c.isOpen_image hpC
  exact localJetZeroSet_contains_patch hn hμ hA hq hinj R hR s hs T c hconn hsep hmeet hpC


section LocalDistribution

open Distribution

private theorem cutoffTempered_point_support {Ω : Opens (E n)} {D : 𝓓'(Ω, ℂ)}
    (hD : dsupport D ⊆ {0}) (χ : 𝓓(Ω, ℂ)) : dsupport (D.cutoffTempered χ) ⊆ {0} := by
  intro x hx
  by_contra h
  apply (Distribution.notMem_dsupport_iff x).mpr _ hx
  refine ⟨{(0 : E n)}ᶜ, ?_, isOpen_compl_singleton, h⟩
  intro φ hφ
  rw [Distribution.cutoffTempered_def]
  have hφ0 : (φ : E n → ℂ) =ᶠ[𝓝 (0 : E n)] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 (fun h => (hφ h) rfl)
  have hg : (φ : E n → ℂ) =ᶠ[𝓝ˢ (dsupport D)] 0 := hφ0.filter_mono (by
    rw [← nhdsSet_singleton]
    exact nhdsSet_mono hD)
  have he := Distribution.complexPairing_eq_of_eventuallyEq D (ψ := 0)
    (φ := TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (φ.smooth ⊤) χ) (by
      filter_upwards [hg] with y hy
      change φ y = 0 at hy
      simp [hy])
  simpa using he

private theorem cutoffTempered_apply_chart_test {Ω : Opens (E n)} {D : 𝓓'(Ω, ℂ)}
    (hD : dsupport D ⊆ {0}) {χ φ : 𝓓(Ω, ℂ)}
    (hχ : (χ : E n → ℂ) =ᶠ[𝓝 (0 : E n)] 1) :
    D.cutoffTempered χ (TestFunction.toSchwartzMapCLM ℝ φ) = D.complexPairing φ := by
  rw [Distribution.cutoffTempered_def]
  apply Distribution.complexPairing_eq_of_eventuallyEq
  filter_upwards [hχ.filter_mono (by rw [← nhdsSet_singleton]; exact nhdsSet_mono hD)] with y hy
  change χ y = 1 at hy
  simp [hy]

private theorem principalQuadratic_patch_ne_zero (g : Metric n M) (c : CoordPatch n M)
    (A : Form n M) (q : M → ℂ) :
    principalQuadratic (fun i j => -(patchOp c g A q).a 0 i j) ≠ 0 := by
  intro h
  let ξ (i : Fin n) : ℂ := if i = 0 then 1 else 0
  have hξ := congrArg (MvPolynomial.eval ξ) h
  have eξ (i j : Fin n) : (-(patchOp c g A q).a 0 i j) * ξ i * ξ j =
      if i = 0 ∧ j = 0 then -(patchOp c g A q).a 0 0 0 else 0 := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [ξ, hi, hj]
  simp only [principalQuadratic, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    map_zero, eξ] at hξ
  have hdiag : -(patchOp c g A q).a 0 0 0 = 0 := by
    simpa [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq'] using hξ
  have hg := GP.pullMetric_posDef g c c.zero_mem
  have hpos : 0 < Thm21.Jg (pullMetric g c.φ) 0 * (pullMetric g c.φ 0)⁻¹ 0 0 :=
    mul_pos (Real.sqrt_pos.mpr hg.det_pos) hg.inv.diag_pos
  apply hpos.ne'
  apply Complex.ofReal_eq_zero.mp
  simpa [patchOp, Thm21.magOp, Thm21.Dg, Thm21.cplx, Matrix.smul_apply] using neg_eq_zero.mp hdiag

private theorem directionalWord_two {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (i j : Fin n) (x : E n) :
    directionalWord [axis i, axis j] φ x = fderiv ℝ (fderiv ℝ φ) x (axis i) (axis j) := by
  change fderiv ℝ (fun y => fderiv ℝ φ y (axis j)) x (axis i) = _
  rw [fderiv_clm_apply ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    (differentiableAt_const (axis j : E n))]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

/-- Local point removal. The smooth coordinate coefficients need only agree as germs
with the globally smooth coefficients used for the homogeneous power tests. -/
theorem chart_distribution_zero_at_singleton
    (c : CoordPatch n M) (g : Metric n M) {A : Form n M} {q : M → ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => (patchOp c g A q).a y i j) c.U)
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun y => (patchOp c g A q).b y i) c.U)
    (hC : ContDiffOn ℝ ∞ (patchOp c g A q).c c.U)
    (D : 𝓓'(c.U, ℂ)) (hD : dsupport D ⊆ {0})
    (hFirst : ∀ φ : 𝓓(c.U, ℂ), φ 0 = 0 → fderiv ℝ (φ : E n → ℂ) 0 = 0 →
      D.complexPairing (chartAppTest (patchOp c g A q) hA hB hC φ) = 0) : D = 0 := by
  let L := patchOp c g A q
  have hK : ({(0 : E n)} : Set (E n)) ⊆ (c.U : Set (E n)) := singleton_subset_iff.mpr c.zero_mem
  choose a ha using fun i j => (hA i j).neg.exists_contDiff_eventuallyEq_on_isCompact
    isCompact_singleton c.U.isOpen hK
  choose b hb using fun i => (hB i).exists_contDiff_eventuallyEq_on_isCompact
    isCompact_singleton c.U.isOpen hK
  obtain ⟨z, hz, _, _, _, hz0⟩ :=
    hC.exists_contDiff_eventuallyEq_on_isCompact isCompact_singleton c.U.isOpen hK
  have hprincipal : principalQuadratic (fun i j => a i j 0) ≠ 0 := by
    convert principalQuadratic_patch_ne_zero g c A q using 2
    funext i j
    exact ((ha i j).2.2.2.2 0 rfl).eq_of_nhds
  obtain ⟨r, hr, hrU⟩ := _root_.Metric.mem_nhds_iff.mp (c.U.isOpen.mem_nhds c.zero_mem)
  let K : Compacts (E n) := ⟨_root_.Metric.closedBall 0 (r / 2), ProperSpace.isCompact_closedBall _ _⟩
  have hKU : (K : Set (E n)) ⊆ c.U :=
    (_root_.Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hrU
  have hK0 : (K : Set (E n)) ∈ 𝓝 0 :=
    _root_.Metric.closedBall_mem_nhds _ (by positivity)
  obtain ⟨ρ, hρ⟩ := exists_compactTest_germ hK0 (u := fun _ => 1) contDiff_const
  let χ := TestFunction.ofSupportedIn hKU ρ
  have hχ : (χ : E n → ℂ) =ᶠ[𝓝 (0 : E n)] (1 : E n → ℂ) := hρ
  let D' := D.cutoffTempered χ
  have hD' : dsupport D' ⊆ {0} := cutoffTempered_point_support hD χ
  have hzero : D' = 0 := tempered_point_support_zero_of_chartSecondOrder_firstJet hK0
    (fun i j => (ha i j).1) (fun i => (hb i).1) hz hprincipal D' hD'
    (fun f hf0 hf1 => by
      let φ := TestFunction.ofSupportedIn hKU f
      let ψ := chartAppTest L hA hB hC φ
      let ψ' := TestFunction.ofSupportedIn hKU (chartSecondOrderTest (fun i j => (ha i j).1)
        (fun i => (hb i).1) hz f)
      have heq : ContDiffMapSupportedIn.toSchwartzMapCLM ℂ
          (chartSecondOrderTest (fun i j => (ha i j).1) (fun i => (hb i).1) hz f) =
          TestFunction.toSchwartzMapCLM ℝ ψ' := by
        apply DFunLike.ext
        intro y
        have hleft := congrFun (ContDiffMapSupportedIn.coe_toSchwartzMapCLM (𝕜 := ℂ)
          (chartSecondOrderTest (fun i j => (ha i j).1) (fun i => (hb i).1) hz f)) y
        exact hleft.trans (TestFunction.toSchwartzMapCLM_apply (𝕜 := ℝ) ψ' y).symm
      rw [heq]
      change D.cutoffTempered χ (TestFunction.toSchwartzMapCLM ℝ ψ') = 0
      rw [cutoffTempered_apply_chart_test hD hχ]
      have he : (ψ' : E n → ℂ) =ᶠ[𝓝 (0 : E n)] ψ := by
        have haG := Filter.eventually_all.2 fun i : Fin n =>
          Filter.eventually_all.2 fun j : Fin n => (ha i j).2.2.2.2 0 rfl
        have hbG := Filter.eventually_all.2 fun i : Fin n => (hb i).2.2.2.2 0 rfl
        filter_upwards [haG, hbG, hz0 0 rfl] with y hya hyb hyz
        change chartSecondOrder a b z f y = L.app f y
        simp only [chartSecondOrder, Thm21.Op.app, Thm21.Op.jet, Finset.sum_apply,
          Pi.add_apply, Pi.mul_apply, directionalWord_two f.contDiff, hya, hyb, hyz, L]
        have hD1 (i : Fin n) : directionalWord [axis i] f y = fderiv ℝ (f : E n → ℂ) y (axis i) := rfl
        simp only [hD1, neg_mul, Finset.sum_neg_distrib]
      have he' : (ψ' : E n → ℂ) =ᶠ[𝓝ˢ (dsupport D)] ψ := he.filter_mono (by
        rw [← nhdsSet_singleton]; exact nhdsSet_mono hD)
      rw [Distribution.complexPairing_eq_of_eventuallyEq D he']
      exact hFirst φ hf0 hf1)
  apply DFunLike.ext
  intro φ
  rw [← Distribution.complexPairing_postcompCLM_ofRealCLM, ← cutoffTempered_apply_chart_test hD hχ,
    show D.cutoffTempered χ = 0 from hzero]
  simp

end LocalDistribution


section LocalJet

variable [ConnectedSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

private theorem chart_push_derivative (c : CoordPatch n M) (φ : 𝓓(c.U, ℂ)) :
    (dform (n := n) (pushPatchTest c Subset.rfl φ : M → ℂ) (c.φ 0)).comp
      (mfderiv 𝓘(ℝ, E n) J c.φ 0) = fderiv ℝ (φ : E n → ℂ) 0 := by
  let v := pushPatchTest c Subset.rfl φ
  have he : (v : M → ℂ) ∘ c.φ =ᶠ[𝓝 (0 : E n)] φ := by
    filter_upwards [c.U.isOpen.mem_nhds c.zero_mem] with y hy
    exact G11.patchExt_apply c φ hy
  have hφ : MDifferentiableAt 𝓘(ℝ, E n) J c.φ 0 :=
    ((c.smooth _ c.zero_mem).contMDiffAt (c.U.isOpen.mem_nhds c.zero_mem)).mdifferentiableAt (by simp)
  change (mfderiv J Cc (v : M → ℂ) (c.φ 0)).comp (mfderiv 𝓘(ℝ, E n) J c.φ 0) = _
  rw [← mfderiv_comp 0 ((show ContMDiff J Cc ∞ (v : M → ℂ) from v.2).mdifferentiableAt (by simp)) hφ,
    mfderiv_eq_fderiv]
  exact he.fderiv_eq

private theorem pushPatch_singleton_jet_zero {s : Finset M} (c : CoordPatch n M)
    (hc : (c.φ '' (c.U : Set (E n))) ∩ (s : Set M) ⊆ {c.φ 0})
    (φ : 𝓓(c.U, ℂ)) (hφ0 : φ 0 = 0) (hφ1 : fderiv ℝ (φ : E n → ℂ) 0 = 0) :
    interiorJetMap s (pushPatchTest c Subset.rfl φ) = 0 := by
  let w := pushPatchTest c Subset.rfl φ
  funext p
  by_cases hp : p.val = c.φ 0
  · change ((w : M → ℂ) p.val, fun i => dform (n := n) (w : M → ℂ) p.val (basisAt p.val i)) = 0
    rw [hp]
    refine Prod.ext ((G11.patchExt_apply c φ c.zero_mem).trans hφ0) (funext fun i => ?_)
    let D : E n →L[ℝ] TangentSpace J (c.φ 0) := mfderiv 𝓘(ℝ, E n) J c.φ 0
    have hsurj : Function.Surjective D :=
      (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp (GP.mfderiv_injective c c.zero_mem)
    obtain ⟨v, hv⟩ := hsurj (basisAt (c.φ 0) i)
    have hd := chart_push_derivative c φ
    rw [hφ1] at hd
    change dform (n := n) (w : M → ℂ) (c.φ 0) (basisAt (c.φ 0) i) = 0
    rw [← hv]
    exact DFunLike.congr_fun hd v
  · have hSi : tsupport (w : M → ℂ) ⊆ c.φ '' (c.U : Set (E n)) :=
      (tsupport_patchExt_subset c φ.hasCompactSupport φ.tsupport_subset).trans
        (image_mono φ.tsupport_subset)
    have he : (w : M → ℂ) =ᶠ[𝓝 p.val] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 (fun h => hp (hc ⟨hSi h, p.property⟩))
    change ((w : M → ℂ) p.val, fun i => dform (n := n) (w : M → ℂ) p.val (basisAt p.val i)) = 0
    refine Prod.ext he.eq_of_nhds (funext fun i => ?_)
    change dform (n := n) (w : M → ℂ) p.val (basisAt p.val i) = 0
    rw [dform, he.mfderiv_eq]
    have hD0 : mfderiv J Cc (0 : M → ℂ) p.val = 0 :=
      mfderiv_const (I := J) (I' := Cc) (c := (0 : ℂ))
    rw [hD0]
    simp; rfl

/-- Remove the distribution supported at the one selected point of a chart. -/
theorem jetFunctional_zero_on_singleton_patch
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    (s : Finset M) (hs : ∀ p ∈ s, p ∈ (J).interior M)
    (T : InteriorJetData (n := n) s →ₗ[ℂ] ℂ)
    (hZ : ((J).interior M \ (s : Set M)) ⊆ localJetZeroSet (T.comp ((interiorJetMap s).comp R)))
    (c : CoordPatch n M) (hc : (c.φ '' (c.U : Set (E n))) ∩ (s : Set M) ⊆ {c.φ 0}) :
    ∀ φ : 𝓓(c.U, ℂ), T (interiorJetMap s (pushPatchTest c Subset.rfl φ)) = 0 := by
  let L := chartJetResponseCLM hμ hA hq hinj R hR s hs T c Subset.rfl
  let W : 𝓓(c.U, ℂ) →L[ℝ] ℂ := (L.restrictScalars ℝ).comp (volumeTestCLM g c Subset.rfl)
  let D : 𝓓'(c.U, ℂ) := W.comp (TestFunction.postcompCLM Complex.ofRealCLM)
  have hPair (φ : 𝓓(c.U, ℂ)) : D.complexPairing φ = W φ := by
    rw [Distribution.complexPairing_apply]
    let a := TestFunction.postcompCLM Complex.ofRealCLM (TestFunction.postcompCLM Complex.reCLM φ)
    let b := TestFunction.postcompCLM Complex.ofRealCLM (TestFunction.postcompCLM Complex.imCLM φ)
    change L (volumeTestCLM g c Subset.rfl a) + Complex.I * L (volumeTestCLM g c Subset.rfl b) = _
    let C := volumeTestCLM g c (show (c.U : Set (E n)) ⊆ c.U from Subset.rfl)
    have he : C a + Complex.I • C b = C φ := by
      apply DFunLike.ext
      intro y
      change C a y + Complex.I * C b y = C φ y
      simp only [C, volumeTestCLM,
        TestFunction.smulLeftCLMOfContDiffOn_apply, Complex.real_smul, a, b,
        TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply,
        Complex.reCLM_apply, Complex.imCLM_apply]
      conv_rhs => rw [← Complex.re_add_im (φ y)]
      ring
    change L (C a) + Complex.I * L (C b) = L (C φ)
    rw [← smul_eq_mul, ← map_smul L, ← map_add L, he]
  have hSuppRel : Distribution.dsupport D ∩ (c.U : Set (E n)) ⊆ {0} := by
    rintro y ⟨hy, hyU⟩
    by_contra hy0
    have hyp : c.φ y ∈ (J).interior M \ (s : Set M) := by
      refine ⟨c.image_interior ⟨y, hyU, rfl⟩, ?_⟩
      intro hys
      have heq : c.φ y = c.φ 0 := hc ⟨⟨y, hyU, rfl⟩, hys⟩
      exact hy0 ((c.left_inv _ hyU).symm.trans ((congrArg c.ψ heq).trans (c.left_inv _ c.zero_mem)))
    obtain ⟨V, hV, hyV, hzero⟩ := hZ hyp
    let O := (c.U : Set (E n)) ∩ c.φ ⁻¹' V
    have hO : IsOpen O := c.smooth.continuousOn.isOpen_inter_preimage c.U.isOpen hV
    apply (Distribution.notMem_dsupport_iff y).mpr _ hy
    refine ⟨O, ?_, hO, hyU, hyV⟩
    intro ψ hψ
    let φ := TestFunction.postcompCLM Complex.ofRealCLM ψ
    have hsub : Function.support (φ : E n → ℂ) ⊆ Function.support (ψ : E n → ℝ) := by
      intro t ht hz
      apply ht
      change (ψ t : ℂ) = 0
      simp [show ψ t = 0 from hz]
    have hS : tsupport φ ⊆ O := (closure_mono hsub).trans hψ
    let F : supportedSmoothScalars n M V :=
      ⟨pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl φ),
        (tsupport_pushPatchTest_volumeTest_subset g c Subset.rfl φ).trans
          (fun z ⟨t, ht, hz⟩ => hz ▸ (hS ht).2)⟩
    exact hzero F
  have hSupp : Distribution.dsupport D ⊆ {0} := by
    intro y hy
    by_contra hy0
    apply (Distribution.notMem_dsupport_iff y).mpr _ hy
    refine ⟨{(0 : E n)}ᶜ, ?_, isOpen_compl_singleton, hy0⟩
    intro φ hφ
    apply Distribution.map_eq_zero_of_disjoint_dsupport D
    exact Set.disjoint_left.2 fun t ht hd => (hφ ht) (hSuppRel ⟨hd, φ.tsupport_subset ht⟩)
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAdm := G11.patchOp_admissible hμ c hA hqLp
  have hC := patchOp_contDiffOn_c c g hA hq
  have hD : D = 0 := chart_distribution_zero_at_singleton c g hAdm.1 hAdm.2.1 hC D hSupp
    (fun φ hφ0 hφ1 => by
      rw [hPair]
      have h := chartJetResponse_transpose hμ hA hq hinj R hR s hs T c Subset.rfl φ
        (chartAppTest (patchOp c g A q) hAdm.1 hAdm.2.1 hC φ) rfl
      change _ = 0
      rw [show W _ = _ from h,
        pushPatch_singleton_jet_zero c hc φ hφ0 hφ1, map_zero])
  intro φ
  let ψ := chartAppTest (patchOp c g A q) hAdm.1 hAdm.2.1 hC φ
  rw [← chartJetResponse_transpose hμ hA hq hinj R hR s hs T c Subset.rfl φ ψ rfl]
  change W ψ = 0
  rw [← hPair, hD]
  simp [Distribution.complexPairing_apply]



/-- A smooth function supported inside a coordinate patch comes from a chart test. -/
theorem exists_pushPatchTest_eq (c : CoordPatch n M) (w : smoothScalars n M)
    (hwU : tsupport (w : M → ℂ) ⊆ c.φ '' (c.U : Set (E n))) :
    ∃ φ : 𝓓(c.U, ℂ), pushPatchTest c Subset.rfl φ = w := by
  let K := c.ψ '' tsupport (w : M → ℂ)
  have hKc : IsCompact K := (HasCompactSupport.of_compactSpace (w : M → ℂ)).isCompact.image_of_continuousOn
    (c.inv_smooth.continuousOn.mono hwU)
  have hKU : K ⊆ (c.U : Set (E n)) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hwU hx
    simpa only [c.left_inv y hy] using hy
  have hw : ContMDiff J Cc ∞ (w : M → ℂ) := w.2
  have hwd : ContDiffOn ℝ ∞ ((w : M → ℂ) ∘ c.φ) c.U := (hw.comp_contMDiffOn c.smooth).contDiffOn
  -- We only use vanishing on the coordinate domain. Extending by zero across
  -- its edge is smooth because the possible nonzero values lie in `K`.
  let f := (c.U : Set (E n)).indicator ((w : M → ℂ) ∘ c.φ)
  have hFz : ∀ y ∉ K, f y = 0 := by
    intro y hy
    by_cases hyU : y ∈ (c.U : Set (E n))
    · rw [show f y = (w : M → ℂ) (c.φ y) from indicator_of_mem hyU _]
      exact image_eq_zero_of_notMem_tsupport fun h => hy ⟨c.φ y, h, c.left_inv y hyU⟩
    · exact indicator_of_notMem hyU _
  have hFs : tsupport f ⊆ K := closure_minimal (fun x hx => by
    by_contra h
    exact hx (hFz x h)) hKc.isClosed
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ (c.U : Set (E n))
    · apply ((hwd y hy).contDiffAt (c.U.isOpen.mem_nhds hy)).congr_of_eventuallyEq
      filter_upwards [c.U.isOpen.mem_nhds hy] with z hz
      exact indicator_of_mem hz _
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 (fun hz => hy (hKU (hFs hz))))
  let φ : 𝓓(c.U, ℂ) := ⟨f, hf, hKc.of_isClosed_subset (isClosed_tsupport f) hFs, hFs.trans hKU⟩
  refine ⟨φ, Subtype.ext (funext fun x => ?_)⟩
  change G11.patchExt c φ x = (w : M → ℂ) x
  by_cases hx : x ∈ c.φ '' (c.U : Set (E n))
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [G11.patchExt_apply c φ hy]
    exact indicator_of_mem hy _
  · rw [G11.patchExt, indicator_of_notMem hx]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hwU h))).symm

/-- The annihilator of interior jets from the smooth source class is trivial. -/
theorem interiorJetAnnihilatorTrivial_main :
    InteriorJetAnnihilatorTrivial (n := n) (M := M) := by
  classical
  intro _ _ _ _ _ _ hn g μ hμ A hA q hq hinj R hR E₀ hE₀ hne hE₀i s hs T hT
  have hZ := punctured_interior_subset_localJetZeroSet hn hμ hA hq hinj R hR s hs T hE₀ hne
    (subset_closure.trans hE₀i) hT
  apply LinearMap.ext
  intro j
  change T j = 0
  rw [← Finset.univ_sum_single j, map_sum]
  apply Finset.sum_eq_zero
  intro p _
  let V := ((s : Set M) \ {p.val})ᶜ
  have hV : IsOpen V := (s.finite_toSet.sdiff.isClosed).isOpen_compl
  have hpV : p.val ∈ V := fun h => h.2 rfl
  obtain ⟨c, hcp, hconn, hcV⟩ := GP.exists_patch (hs p.val p.2) hV hpV
  have hc : (c.φ '' (c.U : Set (E n))) ∩ (s : Set M) ⊆ {c.φ 0} := by
    rintro x ⟨hx, hxs⟩
    rw [hcp]
    by_contra h
    exact hcV hx ⟨hxs, h⟩
  obtain ⟨w, hwU, hw0, hw1⟩ := exists_supported_firstJet c.isOpen_image
    (show p.val ∈ c.φ '' (c.U : Set (E n)) from ⟨0, c.zero_mem, hcp⟩) (j p).1 (j p).2
  obtain ⟨φ, hφ⟩ := exists_pushPatchTest_eq c w hwU
  have h := jetFunctional_zero_on_singleton_patch hμ hA hq hinj R hR s hs T hZ c hc φ
  have hj : interiorJetMap s w = Pi.single p (j p) := by
    funext t
    by_cases ht : t = p
    · subst t
      rw [Pi.single_eq_same]
      exact Prod.ext hw0 (funext hw1)
    · rw [Pi.single_eq_of_ne ht]
      have hnU : t.val ∉ c.φ '' (c.U : Set (E n)) := fun h =>
        ht (Subtype.ext ((hc ⟨h, t.2⟩).trans hcp))
      have he : (w : M → ℂ) =ᶠ[𝓝 t.val] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 (fun h => hnU (hwU h))
      refine Prod.ext he.eq_of_nhds (funext fun i => ?_)
      change dform (n := n) (w : M → ℂ) t.val (basisAt t.val i) = 0
      rw [dform, he.mfderiv_eq]
      have hD0 : mfderiv J Cc (0 : M → ℂ) t.val = 0 :=
        mfderiv_const (I := J) (I' := Cc) (c := (0 : ℂ))
      rw [hD0]
      simp; rfl
  rwa [hφ, hj] at h

end LocalJet

end LocalCalderon.Global
