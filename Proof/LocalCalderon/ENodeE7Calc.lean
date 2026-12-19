module

public import Proof.LocalCalderon.ENodeE7Asym
import Proof.LocalCalderon.InteriorH2Calc
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

/-! # E7: the strong form of `ℰ` and its symbol identities

For a `CaseI` datum `F`, `gE F u = L₂u - L₁u + L₁(Tu) - ∂_l(Y'_l L₂u)` (written with the balanced
first-order coefficients `bt`).  `gE_expand` writes `gE F u x` as a linear form `Φ F x` in the
jets of `u` at `x`; `H3_eq`, `H2_eq` evaluate the third- and second-order symbols. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- `∂_a∂_b∂_c u` (innermost derivative `c`). -/
def d3 (u : E n → ℂ) (a b c : Fin n) (x : E n) : ℂ := d1 (d1 (d1 u c) b) a x

/-- Kronecker delta. -/
def dl (k c : Fin n) : ℂ := if k = c then 1 else 0

/-! ## Calculus on an open set -/

section OnOpen
variable {O : Set (E n)}

theorem dAt (hO : IsOpen O) {f : E n → ℂ} (hf : ContDiffOn ℝ ∞ f O) {x : E n} (hx : x ∈ O) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)

theorem d1_mul_on (hO : IsOpen O) {f g : E n → ℂ} (hf : ContDiffOn ℝ ∞ f O)
    (hg : ContDiffOn ℝ ∞ g O) {x : E n} (hx : x ∈ O) (k : Fin n) :
    d1 (fun z => f z * g z) k x = d1 f k x * g x + f x * d1 g k x :=
  IH.d1_mul (dAt hO hf hx) (dAt hO hg hx) k

theorem d1_sum_on (hO : IsOpen O) {ι : Type*} (s : Finset ι) {f : ι → E n → ℂ}
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) O) {x : E n} (hx : x ∈ O) (k : Fin n) :
    d1 (fun z => ∑ i ∈ s, f i z) k x = ∑ i ∈ s, d1 (f i) k x :=
  PU.d1_finsum s (fun i hi => dAt hO (hf i hi) hx) k

theorem d1_add_on (hO : IsOpen O) {f g : E n → ℂ} (hf : ContDiffOn ℝ ∞ f O)
    (hg : ContDiffOn ℝ ∞ g O) {x : E n} (hx : x ∈ O) (k : Fin n) :
    d1 (fun z => f z + g z) k x = d1 f k x + d1 g k x :=
  IH.d1_add (dAt hO hf hx) (dAt hO hg hx) k

theorem d1_sub_on (hO : IsOpen O) {f g : E n → ℂ} (hf : ContDiffOn ℝ ∞ f O)
    (hg : ContDiffOn ℝ ∞ g O) {x : E n} (hx : x ∈ O) (k : Fin n) :
    d1 (fun z => f z - g z) k x = d1 f k x - d1 g k x :=
  IH.d1_sub (dAt hO hf hx) (dAt hO hg hx) k

theorem d1_congr_on (hO : IsOpen O) {f g : E n → ℂ} (h : EqOn f g O) {x : E n} (hx : x ∈ O)
    (k : Fin n) : d1 f k x = d1 g k x := by
  have : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (hO.mem_nhds hx) h
  unfold d1; rw [this.fderiv_eq]

theorem so_d1 (hO : IsOpen O) {f : E n → ℂ} (hf : ContDiffOn ℝ ∞ f O) (k : Fin n) :
    ContDiffOn ℝ ∞ (d1 f k) O := PU.contDiffOn_d1 hO hf k

end OnOpen

/-! ## Global calculus for polynomials -/

theorem d1_mul_g {f g : E n → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (k : Fin n) : d1 (fun z => f z * g z) k = fun z => d1 f k z * g z + f z * d1 g k z :=
  funext fun z => IH.d1_mul (hf z) (hg z) k

theorem d1_add_g {f g : E n → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (k : Fin n) : d1 (fun z => f z + g z) k = fun z => d1 f k z + d1 g k z :=
  funext fun z => IH.d1_add (hf z) (hg z) k

theorem d1_const_g (c : ℂ) (k : Fin n) : d1 (fun _ : E n => c) k = fun _ => 0 := by
  funext z; unfold d1; simp

theorem d1_coord_g (c k : Fin n) : d1 (fun z => coordC c z) k = fun _ => dl k c := by
  funext z
  unfold d1
  rw [(coordC c).fderiv]
  simp [coordC_apply, axis, dl, eq_comm]
  split_ifs <;> simp

/-! ## The strong form -/

section Strong
variable (F : CaseI n)

/-- Balanced first-order coefficients `b̃_k = -∂_i D_{ik} + b_k`. -/
def bt (j : Fin 2) (x : E n) (k : Fin n) : ℂ := -(∑ i, d1 (fun z => F.D j z i k) i x) + F.bb j x k

/-- The operator `L_j` on jets. -/
def pA (j : Fin 2) (x : E n) (U1 : Fin n → ℂ) (U2 : Fin n → Fin n → ℂ) : ℂ :=
  -(∑ i, ∑ k, F.D j x i k * U2 i k) + ∑ k, bt F j x k * U1 k

/-- `L_j u` for smooth `u`. -/
def opA (j : Fin 2) (u : E n → ℂ) (x : E n) : ℂ :=
  pA F j x (fun k => d1 u k x) (fun i k => d2 u i k x)

/-- Strong form `ℰu = L₂u - L₁u + L₁(Tu) - ∂_l(Y'_l L₂u)`. -/
def gE (u : E n → ℂ) (x : E n) : ℂ :=
  opA F 1 u x - opA F 0 u x + opA F 0 (F.T u) x - ∑ l, d1 (fun z => F.Yv l z * opA F 1 u z) l x

/-- `ℰ` as a linear form in the 3-jet of `u` at `x`. -/
def Φ (x : E n) (U1 : Fin n → ℂ) (U2 : Fin n → Fin n → ℂ) (U3 : Fin n → Fin n → Fin n → ℂ) : ℂ :=
  pA F 1 x U1 U2 - pA F 0 x U1 U2 +
  pA F 0 x (fun k => ∑ l, (d1 (F.X l) k x * U1 l + F.X l x * U2 k l))
    (fun i k => ∑ l, (d1 (d1 (F.X l) k) i x * U1 l + d1 (F.X l) k x * U2 i l +
      (d1 (F.X l) i x * U2 k l + F.X l x * U3 i k l))) -
  ∑ l, (d1 (F.Yv l) l x * pA F 1 x U1 U2 + F.Yv l x *
    (-(∑ i, ∑ k, (d1 (fun z => F.D 1 z i k) l x * U2 i k + F.D 1 x i k * U3 l i k)) +
      ∑ k, (d1 (fun z => bt F 1 z k) l x * U1 k + bt F 1 x k * U2 l k)))

theorem Φ_comb (x : E n) (U1 V1 W1 : Fin n → ℂ) (U2 V2 W2 : Fin n → Fin n → ℂ)
    (U3 V3 W3 : Fin n → Fin n → Fin n → ℂ) (a b : ℂ) :
    Φ F x U1 U2 U3 - a * Φ F x V1 V2 V3 + b * Φ F x W1 W2 W3 =
      Φ F x (fun k => U1 k - a * V1 k + b * W1 k) (fun i k => U2 i k - a * V2 i k + b * W2 i k)
        (fun i k l => U3 i k l - a * V3 i k l + b * W3 i k l) := by
  simp only [Φ, pA, mul_add, mul_sub, mul_neg, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, neg_add, neg_sub]
  ring_nf

variable {F}

theorem smooth_D (j : Fin 2) (i k : Fin n) : ContDiffOn ℝ ∞ (fun z => F.D j z i k) F.S.C.Ω :=
  F.smooth.1 j i k

theorem smooth_bt (j : Fin 2) (k : Fin n) : ContDiffOn ℝ ∞ (fun z => bt F j z k) F.S.C.Ω := by
  unfold bt
  refine (ContDiffOn.neg (ContDiffOn.sum fun i _ => ?_)).add (F.smooth.2.1 j k)
  exact so_d1 F.S.C.Ω.isOpen (smooth_D j i k) i

theorem smooth_opA (j : Fin 2) {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u F.S.C.Ω) :
    ContDiffOn ℝ ∞ (opA F j u) F.S.C.Ω := by
  have hO := F.S.C.Ω.isOpen
  unfold opA pA
  refine (ContDiffOn.neg (ContDiffOn.sum fun i _ => ContDiffOn.sum fun k _ => ?_)).add
    (ContDiffOn.sum fun k _ => ?_)
  · exact (smooth_D j i k).mul (so_d1 hO (so_d1 hO hu k) i)
  · exact (smooth_bt j k).mul (so_d1 hO hu k)

theorem smooth_T {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u F.S.C.Ω) :
    ContDiffOn ℝ ∞ (F.T u) F.S.C.Ω :=
  ContDiffOn.sum fun l _ => (F.smooth.2.2.2.2.1 l).mul (so_d1 F.S.C.Ω.isOpen hu l)

theorem gE_expand {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u F.S.C.Ω) {x : E n} (hx : x ∈ F.S.C.Ω) :
    gE F u x = Φ F x (fun k => d1 u k x) (fun i k => d2 u i k x)
      (fun a b c => d3 u a b c x) := by
  have hO := F.S.C.Ω.isOpen
  have hX := F.smooth.2.2.2.2.1
  have hY := F.smooth.2.2.2.2.2
  have hw : ∀ l, ContDiffOn ℝ ∞ (d1 u l) F.S.C.Ω := fun l => so_d1 hO hu l
  have h1 : ∀ k, ∀ z ∈ (F.S.C.Ω : Set (E n)), d1 (F.T u) k z =
      ∑ l, (d1 (F.X l) k z * d1 u l z + F.X l z * d2 u k l z) := by
    intro k z hz
    show d1 (fun z => ∑ l, F.X l z * d1 u l z) k z = _
    rw [d1_sum_on hO _ (fun l _ => (hX l).mul (hw l)) hz]
    exact Finset.sum_congr rfl fun l _ => d1_mul_on hO (hX l) (hw l) hz k
  have h2 : ∀ i k, d2 (F.T u) i k x = ∑ l, (d1 (d1 (F.X l) k) i x * d1 u l x +
      d1 (F.X l) k x * d2 u i l x + (d1 (F.X l) i x * d2 u k l x + F.X l x * d3 u i k l x)) := by
    intro i k
    show d1 (d1 (F.T u) k) i x = _
    rw [d1_congr_on hO (fun z hz => h1 k z hz) hx i]
    have hs : ∀ l, ContDiffOn ℝ ∞ (fun z => d1 (F.X l) k z * d1 u l z) F.S.C.Ω := fun l =>
      (so_d1 hO (hX l) k).mul (hw l)
    have hs' : ∀ l, ContDiffOn ℝ ∞ (fun z => F.X l z * d2 u k l z) F.S.C.Ω := fun l =>
      (hX l).mul (so_d1 hO (hw l) k)
    rw [d1_sum_on hO _ (fun l _ => (hs l).add (hs' l)) hx]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [d1_add_on hO (hs l) (hs' l) hx, d1_mul_on hO (so_d1 hO (hX l) k) (hw l) hx,
      d1_mul_on (g := fun z => d2 u k l z) hO (hX l) (so_d1 hO (hw l) k) hx]
    rfl
  have hA := smooth_opA (F := F) 1 hu
  have h5 : ∀ l, d1 (opA F 1 u) l x =
      -(∑ i, ∑ k, (d1 (fun z => F.D 1 z i k) l x * d2 u i k x + F.D 1 x i k * d3 u l i k x)) +
        ∑ k, (d1 (fun z => bt F 1 z k) l x * d1 u k x + bt F 1 x k * d2 u l k x) := by
    intro l
    have ha : ∀ i k, ContDiffOn ℝ ∞ (fun z => F.D 1 z i k * d2 u i k z) F.S.C.Ω := fun i k =>
      (smooth_D 1 i k).mul (so_d1 hO (hw k) i)
    have hb : ∀ k, ContDiffOn ℝ ∞ (fun z => bt F 1 z k * d1 u k z) F.S.C.Ω := fun k =>
      (smooth_bt 1 k).mul (hw k)
    have hsa : ContDiffOn ℝ ∞ (fun z => ∑ i, ∑ k, F.D 1 z i k * d2 u i k z) F.S.C.Ω :=
      ContDiffOn.sum fun i _ => ContDiffOn.sum fun k _ => ha i k
    show d1 (fun z => -(∑ i, ∑ k, F.D 1 z i k * d2 u i k z) + ∑ k, bt F 1 z k * d1 u k z) l x = _
    rw [d1_add_on hO hsa.neg (ContDiffOn.sum fun k _ => hb k) hx, PU.d1_neg',
      d1_sum_on hO _ (fun i _ => ContDiffOn.sum fun k _ => ha i k) hx,
      d1_sum_on hO _ (fun k _ => hb k) hx]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [d1_sum_on hO _ (fun k _ => ha i k) hx]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [d1_mul_on (g := fun z => d2 u i k z) hO (smooth_D 1 i k) (so_d1 hO (hw k) i) hx]
      rfl
    · funext k
      rw [d1_mul_on hO (smooth_bt 1 k) (hw k) hx]
      rfl
  have h4 : ∀ l, d1 (fun z => F.Yv l z * opA F 1 u z) l x =
      d1 (F.Yv l) l x * opA F 1 u x + F.Yv l x * d1 (opA F 1 u) l x := fun l =>
    d1_mul_on hO (hY l) hA hx l
  have h1x : (fun k => d1 (F.T u) k x) = fun k =>
      ∑ l, (d1 (F.X l) k x * d1 u l x + F.X l x * d2 u k l x) := funext fun k => h1 k x hx
  have h2x : (fun i k => d2 (F.T u) i k x) = fun i k => ∑ l, (d1 (d1 (F.X l) k) i x * d1 u l x +
      d1 (F.X l) k x * d2 u i l x + (d1 (F.X l) i x * d2 u k l x + F.X l x * d3 u i k l x)) :=
    funext fun i => funext fun k => h2 i k
  unfold gE
  rw [show opA F 0 (F.T u) x = pA F 0 x (fun k => d1 (F.T u) k x) (fun i k => d2 (F.T u) i k x)
    from rfl, h1x, h2x]
  simp only [h4, h5]
  rfl

end Strong

end LocalCalderon.Thm21.Geom.E7
