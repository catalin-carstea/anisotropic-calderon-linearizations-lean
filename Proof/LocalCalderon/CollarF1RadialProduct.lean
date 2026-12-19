module

public import Proof.LocalCalderon.CollarF1CurrentGeometry
public import Proof.LocalCalderon.CollarF1RadialBounds
import Proof.LocalCalderon.CollarF1RadialTest
import Proof.LocalCalderon.CollarF1ProductDivergence
import Proof.LocalCalderon.CollarD5Dual
import Proof.LocalCalderon.PropGermC4Bridge
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set Filter MeasureTheory
open scoped ContDiff Topology
variable {n : ℕ}

def radialEnergyWeight (C : Collar n) (m : ℕ) (s : ℝ) (y : E n) : ℝ :=
  C.r m s y ^ 2 * C.β m s y

def radialCurrentCore (h : MetricField n) (l u : P n → ℝ) (p : P n) : Fin n → ℝ :=
  rellichCurrent (fun x => (h x)⁻¹)
    (gradVec h (fun x => l (x, p.2) ^ 2 / 2)) (fun x => u (x, p.2)) p.1

def radialProductLeft (C : Collar n) (m : ℕ) (s : ℝ) (u : P n → ℝ) (p : P n) (i : Fin n) : ℝ :=
  radialEnergyWeight C m s p.2 * (C.W₀ m s p - 1) *
    radialCurrentCore (C.h m s 0) (C.ell m s) u p i

def hardyProductLeft (C : Collar n) (m : ℕ) (s : ℝ) (u : P n → ℝ) (p : P n) (i : Fin n) : ℝ :=
  radialEnergyWeight C m s p.2 * u p ^ 2 * (C.ell m s p) ^ ((n : ℝ) - 3 / 2) *
    dxGrad (C.h m s 0) (C.ell m s) p i

def collarLeftCurrent (C : Collar n) (m : ℕ) (s : ℝ) (V : P n → Fin n → ℝ)
    (z : E (n + n)) (i : Fin (n + n)) : ℝ :=
  Jg (blockMetric (C.h m s 0) (C.h m s 1)) z * blockField V (fun _ _ => 0) z i

theorem collarLeftCurrent_div (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hx : p.1 ∈ C.Ωc) (hy : p.2 ∈ C.Ωc)
    {V : P n → Fin n → ℝ} (hv : ∀ i, ContDiffAt ℝ 1 (fun q => V q i) p) :
    coordDiv (collarLeftCurrent C m s V) (PU.pe n p) =
      (Jg (C.h m s 0) p.1 * Jg (C.h m s 1) p.2) *
        covDiv (C.h m s 0) (fun x => V (x, p.2)) p.1 := by
  have hh := collar_h_smoothElliptic C m hs 0
  have hg := collar_h_smoothElliptic C m hs 1
  exact coordDiv_weighted_blockField_left (hh.2 _ hx) (hg.2 _ hy)
    (fun i j => ((hh.1 i j).contDiffAt (C.Ωc.isOpen.mem_nhds hx)).of_le (by simp))
    (fun i j => ((hg.1 i j).contDiffAt (C.Ωc.isOpen.mem_nhds hy)).of_le (by simp))
    (collar_h_symm_germ C m hs 0 hx) (collar_h_symm_germ C m hs 1 hy) hv

theorem collarLeftCurrent_flux (C : Collar n) (m : ℕ) (s : ℝ)
    {p : P n} (hl : DifferentiableAt ℝ (C.ell m s) p) (V : P n → Fin n → ℝ) :
    coordDot (fun i => d1 (C.ell m s ∘ (PU.pe n).symm) i (PU.pe n p))
      (collarLeftCurrent C m s V (PU.pe n p)) =
      Jg (blockMetric (C.h m s 0) (C.h m s 1)) (PU.pe n p) *
        coordDot (fun i => d1 (fun x => C.ell m s (x, p.2)) i p.1) (V p) := by
  rw [← coordDot_d1_blockField_left hl V]
  simp only [collarLeftCurrent, coordDot, mul_left_comm (d1 _ _ _), Finset.mul_sum]

theorem collarLeftCurrent_contDiffAt (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hx : p.1 ∈ C.Ωc) (hy : p.2 ∈ C.Ωc)
    {V : P n → Fin n → ℝ} (hv : ∀ i, ContDiffAt ℝ 1 (fun q => V q i) p)
    (i : Fin (n+n)) :
    ContDiffAt ℝ 1 (fun z => collarLeftCurrent C m s V z i) (PU.pe n p) :=
  ((contDiffAt_collar_productDensity C m hs hx hy).of_le (by simp)).mul
    (contDiffAt_blockField_entry hv (fun _ => contDiffAt_const (c := (0 : ℝ))) i)

theorem radialCurrentCore_contDiffAt {h : MetricField n} {u l : P n → ℝ} {p : P n}
    (hh : ∀ i j, ContDiffAt ℝ 1 (fun x => (h x)⁻¹ i j) p.1)
    (hl : ContDiffAt ℝ 2 l p) (hu : ContDiffAt ℝ 2 u p) (i : Fin n) :
    ContDiffAt ℝ 1 (fun q => radialCurrentCore h l u q i) p := by
  have hX (j : Fin n) : ContDiffAt ℝ 1
      (fun q => dxGrad h (fun z => l z ^ 2 / 2) q j) p :=
    dxGrad_contDiffAt hh ((hl.pow 2).div_const 2) j
  have hP (j : Fin n) : ContDiffAt ℝ 1 (fun q => dxGrad h u q j) p := dxGrad_contDiffAt hh hu j
  have hdu (j : Fin n) : ContDiffAt ℝ 1 (fun q => d1 (fun x => u (x, q.2)) j q.1) p := by
    have hh' : ContDiffAt ℝ 1 (fun q => PG.rx u q j) p :=
      (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    apply hh'.congr_of_eventuallyEq
    filter_upwards [hu.eventually (by simp)] with q hq
    exact (rx_fderiv_slice (hq.differentiableAt (by norm_num)) j).symm
  have he : (fun q => radialCurrentCore h l u q i) =
      fun q => 2 * coordDot (dxGrad h (fun z => l z ^ 2 / 2) q)
          (fun j => d1 (fun x => u (x, q.2)) j q.1) * dxGrad h u q i -
        dxGrad h (fun z => l z ^ 2 / 2) q i *
          coordDot (fun j => d1 (fun x => u (x, q.2)) j q.1) (dxGrad h u q) := rfl
  rw [he]
  unfold coordDot
  exact ((contDiffAt_const.mul (ContDiffAt.sum fun j _ => (hX j).mul (hdu j))).mul (hP i)).sub
    ((hX i).mul (ContDiffAt.sum fun j _ => (hdu j).mul (hP j)))

theorem radialEnergyWeight_contDiffAt (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {y : E n} (hy : y ∈ C.Ωc) : ContDiffAt ℝ ∞ (radialEnergyWeight C m s) y := by
  have ⟨hr, hβ⟩ := contDiffAt_collar_radius_beta C m hs hy
  exact (hr.pow 2).mul hβ

theorem radialProductLeft_contDiffAt (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hx : p.1 ∈ C.Ωc) (hy : p.2 ∈ C.Ωc) (hL : 0 < C.ell m s p)
    (hl : ContDiffAt ℝ 2 (C.ell m s) p) {u : P n → ℝ} (hu : ContDiffAt ℝ 2 u p) (i : Fin n) :
    ContDiffAt ℝ 1 (fun q => radialProductLeft C m s u q i) p := by
  have hw := ((radialEnergyWeight_contDiffAt C m hs hy).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
    p contDiffAt_snd
  have hW : ContDiffAt ℝ 1 (C.W₀ m s) p :=
    (Real.contDiffAt_rpow_const_of_ne hL.ne').comp p (hl.of_le (by norm_num))
  exact (hw.mul (hW.sub contDiffAt_const)).mul (radialCurrentCore_contDiffAt
    (fun i j => (collar_h_inv_entry C m hs 0 hx i j).of_le (by simp)) hl hu i)

theorem hardyProductLeft_contDiffAt (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hx : p.1 ∈ C.Ωc) (hy : p.2 ∈ C.Ωc) (hL : 0 < C.ell m s p)
    (hl : ContDiffAt ℝ 2 (C.ell m s) p) {u : P n → ℝ} (hu : ContDiffAt ℝ 2 u p) (i : Fin n) :
    ContDiffAt ℝ 1 (fun q => hardyProductLeft C m s u q i) p := by
  have hw := ((radialEnergyWeight_contDiffAt C m hs hy).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
    p contDiffAt_snd
  have hW : ContDiffAt ℝ 1 (fun q => C.ell m s q ^ ((n : ℝ) - 3 / 2)) p :=
    (Real.contDiffAt_rpow_const_of_ne hL.ne').comp p (hl.of_le (by norm_num))
  have hX := dxGrad_contDiffAt (fun i j => (collar_h_inv_entry C m hs 0 hx i j).of_le
    (by simp)) hl i
  exact ((hw.mul ((hu.of_le (by norm_num)).pow 2)).mul hW).mul hX


theorem radialProduct_divergence (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hx : p.1 ∈ C.Ωc) (hy : p.2 ∈ C.Ωc) (hL : 0 < C.ell m s p)
    (hl : ContDiffAt ℝ 2 (C.ell m s) p) {u : P n → ℝ} (hu : ContDiffAt ℝ 2 u p)
    (heik : let X := dxGrad (C.h m s 0) (C.ell m s) p
            gInner (C.h m s 0) p.1 X X = 1) :
    let h := C.h m s 0
    let l := fun x => C.ell m s (x, p.2)
    let v := fun x => u (x, p.2)
    let L := l p.1
    let W := C.W₀ m s p
    let k := (n : ℝ) - 1 / 2
    let P := dxGrad h u p
    let B := coordDot (fun i => d1 l i p.1) P
    let ρ := Jg h p.1 * Jg (C.h m s 1) p.2
    coordDiv (collarLeftCurrent C m s (radialProductLeft C m s u)) (PU.pe n p) =
      ρ * radialEnergyWeight C m s p.2 *
        (2 * (W - 1) * L * B * lap h v p.1 +
          radialBulk k W (gInner h p.1 P P) (B ^ 2)
            (covHess h (fun x => l x ^ 2 / 2) p.1 P P)
            (lap h (fun x => l x ^ 2 / 2) p.1)) := by
  dsimp only
  rw [collarLeftCurrent_div C m hs hx hy (radialProductLeft_contDiffAt C m hs hx hy hL hl hu)]
  let h := C.h m s 0
  let l := fun x => C.ell m s (x, p.2)
  let v := fun x => u (x, p.2)
  let k := (n : ℝ) - 1 / 2
  let W := fun x : E n => l x ^ k
  let a := radialEnergyWeight C m s p.2
  let Y := fun x i => (W x - 1) * gradVec h (fun x => l x ^ 2 / 2) x i
  let A := fun x => (h x)⁻¹
  have hc := collar_h_smoothElliptic C m hs 0
  have hPos := hc.2 _ hx
  have hslice : ContDiffAt ℝ 2 (fun x : E n => (x, p.2)) p.1 := contDiffAt_id.prodMk contDiffAt_const
  have hl' : ContDiffAt ℝ 2 l p.1 := by
    have hh := hl.comp p.1 hslice
    exact hh
  have hu' : ContDiffAt ℝ 2 v p.1 := by
    have hh := hu.comp p.1 hslice
    exact hh
  have hG (i j : Fin n) : DifferentiableAt ℝ (fun y => h y i j) p.1 :=
    ((hc.1 i j).contDiffAt (C.Ωc.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hY (i) : DifferentiableAt ℝ (fun x => Y x i) p.1 := by
    have hV := dxGrad_contDiffAt
      (fun i j => (collar_h_inv_entry C m hs 0 hx i j).of_le (by simp)) ((hl.pow 2).div_const 2) i
    have hS : DifferentiableAt ℝ (fun x : E n => (x, p.2)) p.1 := hslice.differentiableAt (by norm_num)
    have hX := (hV.differentiableAt one_ne_zero).comp p.1 hS
    have hW : DifferentiableAt ℝ (fun x => W x - 1) p.1 :=
      ((hl'.differentiableAt (by norm_num)).rpow_const (p := k) (Or.inl hL.ne')).sub_const 1
    exact hW.mul hX
  have hD (i) : DifferentiableAt ℝ (fun x => rellichCurrent A Y v x i) p.1 := by
    have hA (i j : Fin n) : DifferentiableAt ℝ (fun y => A y i j) p.1 :=
      (collar_h_inv_entry C m hs 0 hx i j).differentiableAt (by simp)
    have hdu (j : Fin n) : DifferentiableAt ℝ (d1 v j) p.1 :=
      ((hu'.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
    unfold rellichCurrent fluxEnergy coordDot energyFlux
    fun_prop
  have hEq : (fun x => radialProductLeft C m s u (x, p.2)) =
      fun x i => a * rellichCurrent A Y v x i := by
    funext x i
    have he := rellichCurrent_scale (A := A) (V := gradVec h (fun x => l x ^ 2 / 2))
      (u := v) (w := fun x => W x - 1) x i
    change a * (W x - 1) * radialCurrentCore h (C.ell m s) u (x, p.2) i =
      a * rellichCurrent A Y v x i
    rw [show rellichCurrent A Y v x i = (W x - 1) *
      radialCurrentCore h (C.ell m s) u (x, p.2) i from he]
    ring
  rw [hEq, covDiv_mul (differentiableAt_const (c := a)) hD]
  have hzero : coordDot (fun i => d1 (fun _ : E n => a) i p.1)
      (rellichCurrent A Y v p.1) = 0 := by simp [coordDot, d1]
  rw [hzero, zero_add, radial_current_div (k := k) hG hPos (collar_h_symm_germ C m hs 0 hx)
    hl' hL hu' heik]
  rw [← mul_assoc]
  rfl

theorem hardyProduct_divergence (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {p : P n} (hx : p.1 ∈ C.Ωc) (hy : p.2 ∈ C.Ωc) (hL : 0 < C.ell m s p)
    (hl : ContDiffAt ℝ 2 (C.ell m s) p) {u : P n → ℝ} (hu : ContDiffAt ℝ 2 u p)
    (heik : let X := dxGrad (C.h m s 0) (C.ell m s) p
            gInner (C.h m s 0) p.1 X X = 1) :
    let h := C.h m s 0
    let l := fun x => C.ell m s (x, p.2)
    let L := l p.1
    let W := C.W₀ m s p
    let k := (n : ℝ) - 1 / 2
    let X := dxGrad h (C.ell m s) p
    let ρ := Jg h p.1 * Jg (C.h m s 1) p.2
    coordDiv (collarLeftCurrent C m s (hardyProductLeft C m s u)) (PU.pe n p) =
      ρ * radialEnergyWeight C m s p.2 *
        (u p ^ 2 * ((k - 1) * (W / L ^ 2) + W / L * lap h l p.1) +
          2 * u p * L ^ (k - 1) * coordDot (fun i => d1 (fun x => u (x, p.2)) i p.1) X) := by
  dsimp only
  rw [collarLeftCurrent_div C m hs hx hy (hardyProductLeft_contDiffAt C m hs hx hy hL hl hu)]
  let h := C.h m s 0
  let l := fun x => C.ell m s (x, p.2)
  let v := fun x => u (x, p.2)
  let k := (n : ℝ) - 1 / 2
  let w := fun x : E n => l x ^ (k - 1)
  let a := radialEnergyWeight C m s p.2
  let X := fun x i => w x * gradVec h l x i
  have hc := collar_h_smoothElliptic C m hs 0
  have hPos := hc.2 _ hx
  have hslice : ContDiffAt ℝ 2 (fun x : E n => (x, p.2)) p.1 := contDiffAt_id.prodMk contDiffAt_const
  have hl' : ContDiffAt ℝ 2 l p.1 := by
    have hh := hl.comp p.1 hslice
    exact hh
  have hu' : ContDiffAt ℝ 2 v p.1 := by
    have hh := hu.comp p.1 hslice
    exact hh
  have hG (i j : Fin n) : DifferentiableAt ℝ (fun y => h y i j) p.1 :=
    ((hc.1 i j).contDiffAt (C.Ωc.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hX (i) : DifferentiableAt ℝ (fun x => X x i) p.1 := by
    have hV := dxGrad_contDiffAt (fun i j => (collar_h_inv_entry C m hs 0 hx i j).of_le
      (by simp)) hl i
    have hS : DifferentiableAt ℝ (fun x : E n => (x, p.2)) p.1 := hslice.differentiableAt (by norm_num)
    have hf := (hV.differentiableAt one_ne_zero).comp p.1 hS
    have hw : DifferentiableAt ℝ w p.1 :=
      (hl'.differentiableAt (by norm_num)).rpow_const (p := k - 1) (Or.inl hL.ne')
    exact hw.mul hf
  have he : (fun x => hardyProductLeft C m s u (x,p.2)) = fun x i => (a * v x ^ 2) * X x i := by
    funext x i
    change a * v x ^ 2 * l x ^ ((n : ℝ) - 3 / 2) * gradVec h l x i =
      (a * v x ^ 2) * (l x ^ (k - 1) * gradVec h l x i)
    have hk : (n : ℝ) - 3 / 2 = k - 1 := by dsimp [k]; ring
    rw [hk]
    ring
  have hdscale : DifferentiableAt ℝ (fun x => a * v x ^ 2) p.1 :=
    (differentiableAt_const a).mul ((hu'.differentiableAt (by norm_num)).pow 2)
  rw [he, covDiv_mul (g := h) hdscale hX,
    hardy_current_div (k := k) hG hPos (collar_h_symm_germ C m hs 0 hx) hl' hL heik]
  have hvd := hu'.differentiableAt (by norm_num)
  have hd (i) : d1 (fun y => a * v y ^ 2) i p.1 = a * (2 * v p.1 * d1 v i p.1) := by
    simp_rw [pow_two]
    rw [d1_mul_real (g := fun y => v y * v y) (differentiableAt_const a) (hvd.mul hvd),
      d1_mul_real hvd hvd]
    have hz : d1 (fun _ : E n => a) i p.1 = 0 := by simp [d1]
    rw [hz]
    ring
  have hd' : coordDot (fun i => d1 (fun y => a * v y ^ 2) i p.1) (X p.1) =
      a * (2 * v p.1 * w p.1 * coordDot (fun i => d1 v i p.1) (gradVec h l p.1)) := by
    simp only [hd, X, coordDot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd']
  change _ = _ * a * (v p.1 ^ 2 * ((k - 1) * (l p.1 ^ k / l p.1 ^ 2) +
    l p.1 ^ k / l p.1 * lap h l p.1) +
      2 * v p.1 * w p.1 * coordDot (fun i => d1 v i p.1) (gradVec h l p.1))
  ring

end LocalCalderon.Thm21.Geom.Energy
