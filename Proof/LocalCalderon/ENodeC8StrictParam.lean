module

public import Proof.LocalCalderon.PropGermStrict
import Proof.LocalCalderon.InteriorH2Coords
import Mathlib

/-! Stability of strictness on a fixed compact domain for a varying metric.
The proof uses the penalized quadratic form from PropGermStrict. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology Matrix
open scoped ContDiff
open LocalCalderon.Thm21 PG

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

@[local fun_prop] theorem sum_continuousAt {ι : Type*} {f : ι → X → ℝ} {x : X}
    (s : Finset ι) (h : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : X => (0 : ℝ)) x)
  | insert i s hi ih =>
    rw [show (fun y => ∑ j ∈ insert i s, f j y) = f i + (fun y => ∑ j ∈ s, f j y) from
      funext fun y => Finset.sum_insert hi]
    exact (h i).add ih

theorem continuousAt_inv_parameter {g : X → Matrix (Fin n) (Fin n) ℝ} {x₀ : X}
    (hG : (g x₀).PosDef) (hgc : ∀ i j, ContinuousAt (fun x => g x i j) x₀) (k l : Fin n) :
    ContinuousAt (fun x => (g x)⁻¹ k l) x₀ := by
  have hg : ContinuousAt g x₀ :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => hgc i j
  have hdet : (g x₀).det ≠ 0 := hG.det_pos.ne'
  have h1 : ContinuousAt Ring.inverse (g x₀).det := by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet
  have h2 : ContinuousAt (fun x => (g x)⁻¹) x₀ := (continuousAt_matrix_inv (g x₀) h1).comp hg
  exact continuousAt_pi.1 (continuousAt_pi.1 h2 k) l

theorem continuousAt_phi_parameter {g : X → E n → Matrix (Fin n) (Fin n) ℝ} {x : X → E n}
    {ψ : E n → ℝ} {p₀ : X} (hψ : ContDiff ℝ ∞ ψ)
    (hx : ContinuousAt x p₀) (hG : (g p₀ (x p₀)).PosDef)
    (hgc : ∀ i j, ContinuousAt (fun p => g p (x p) i j) p₀)
    (hΓ : ∀ k i j, ContinuousAt (fun p => christoffel (g p) (x p) k i j) p₀)
    (hr : ∃ i, d1 ψ i (x p₀) ≠ 0) (u : Fin n → ℝ) :
    ContinuousAt (fun p : X × (Fin n → ℝ) => Phi (g p.1) ψ (x p.1) p.2) (p₀, u) := by
  have hr1 (k : Fin n) : ContinuousAt (fun p => d1 ψ k (x p)) p₀ :=
    (contDiff_d1_top' hψ k).continuous.continuousAt.comp hx
  have hr2 (i j : Fin n) : ContinuousAt (fun p => d2 ψ i j (x p)) p₀ :=
    (contDiff_d1_top' (contDiff_d1_top' hψ j) i).continuous.continuousAt.comp hx
  have hgrad : ∀ k, ContinuousAt (fun p => gradVec (g p) ψ (x p) k) p₀ := by
    intro k
    unfold gradVec
    have h3 : ∀ l, ContinuousAt (fun p => (g p (x p))⁻¹ k l) p₀ :=
      continuousAt_inv_parameter (g := fun p => g p (x p)) hG hgc k
    fun_prop
  have hN : ContinuousAt (fun p => Nn (g p) ψ (x p)) p₀ := by
    unfold Nn gInner
    apply Real.continuous_sqrt.continuousAt.comp
    apply sum_continuousAt
    intro i
    apply sum_continuousAt
    intro j
    exact ((hgc i j).mul (hgrad i)).mul (hgrad j)
  have hNpos : Nn (g p₀) ψ (x p₀) ≠ 0 := (Real.sqrt_pos.2 (gInner_gr_pos hG hr)).ne'
  have hNi : ContinuousAt (fun p => (Nn (g p) ψ (x p))⁻¹) p₀ := hN.inv₀ hNpos
  have hA : ∀ i j, ContinuousAt (fun p : X × (Fin n → ℝ) => g p.1 (x p.1) i j) (p₀, u) :=
    fun i j => (hgc i j).comp (x := (p₀, u)) (f := Prod.fst) continuousAt_fst
  have hB : ∀ k i j, ContinuousAt (fun p : X × (Fin n → ℝ) => christoffel (g p.1) (x p.1) k i j) (p₀, u) :=
    fun k i j => (hΓ k i j).comp (x := (p₀, u)) (f := Prod.fst) continuousAt_fst
  have hC : ∀ k, ContinuousAt (fun p : X × (Fin n → ℝ) => gradVec (g p.1) ψ (x p.1) k) (p₀, u) :=
    fun k => (hgrad k).comp (x := (p₀, u)) (f := Prod.fst) continuousAt_fst
  have hD : ContinuousAt (fun p : X × (Fin n → ℝ) => (Nn (g p.1) ψ (x p.1))⁻¹) (p₀, u) :=
    hNi.comp (x := (p₀, u)) (f := Prod.fst) continuousAt_fst
  have hE : ∀ k, ContinuousAt (fun p : X × (Fin n → ℝ) => d1 ψ k (x p.1)) (p₀, u) :=
    fun k => (hr1 k).comp (x := (p₀, u)) (f := Prod.fst) continuousAt_fst
  have hF : ∀ i j, ContinuousAt (fun p : X × (Fin n → ℝ) => d2 ψ i j (x p.1)) (p₀, u) :=
    fun i j => (hr2 i j).comp (x := (p₀, u)) (f := Prod.fst) continuousAt_fst
  let e : X × (Fin n → ℝ) → (Fin n → ℝ) := fun p => eV (g p.1) ψ (x p.1)
  have he (i : Fin n) : ContinuousAt (fun p => e p i) (p₀, u) :=
    (hD.mul (hC i))
  have hi (i : Fin n) : ContinuousAt (fun p : X × (Fin n → ℝ) => p.2 i) (p₀, u) :=
    (continuous_apply i).continuousAt.comp continuousAt_snd
  have hInner {v w : X × (Fin n → ℝ) → (Fin n → ℝ)}
      (hv : ∀ i, ContinuousAt (fun p => v p i) (p₀, u))
      (hw : ∀ i, ContinuousAt (fun p => w p i) (p₀, u)) :
      ContinuousAt (fun p => gInner (g p.1) (x p.1) (v p) (w p)) (p₀, u) := by
    unfold gInner
    apply sum_continuousAt
    intro i
    apply sum_continuousAt
    intro j
    exact ((hA i j).mul (hv i)).mul (hw j)
  have hHess {v w : X × (Fin n → ℝ) → (Fin n → ℝ)}
      (hv : ∀ i, ContinuousAt (fun p => v p i) (p₀, u))
      (hw : ∀ i, ContinuousAt (fun p => w p i) (p₀, u)) :
      ContinuousAt (fun p => covHess (g p.1) ψ (x p.1) (v p) (w p)) (p₀, u) := by
    unfold covHess
    apply sum_continuousAt
    intro i
    apply sum_continuousAt
    intro j
    refine (((hF i j).sub (sum_continuousAt _ ?_)).mul (hv i)).mul (hw j)
    intro k
    exact (hB k i j).mul (hE k)
  let w : X × (Fin n → ℝ) → (Fin n → ℝ) := fun p =>
    p.2 - gInner (g p.1) (x p.1) p.2 (e p) • e p
  have hdot := hInner hi he
  have hw (i : Fin n) : ContinuousAt (fun p => w p i) (p₀, u) :=
    (hi i).sub (hdot.mul (he i))
  exact ((hHess hw hw).add ((hHess he he).mul (hInner hw hw))).add (hdot.pow 2)

theorem strict_parameter_nhds {g : X → E n → Matrix (Fin n) (Fin n) ℝ} {x : X → E n}
    {ψ : E n → ℝ} {p₀ : X} (hψ : ContDiff ℝ ∞ ψ)
    (hx : ContinuousAt x p₀) (hG : (g p₀ (x p₀)).PosDef)
    (hgc : ∀ i j, ContinuousAt (fun p => g p (x p) i j) p₀)
    (hΓ : ∀ k i j, ContinuousAt (fun p => christoffel (g p) (x p) k i j) p₀)
    (hs : StrictAt (g p₀) ψ (x p₀)) :
    ∀ᶠ p in 𝓝 p₀, StrictAt (g p) ψ (x p) := by
  obtain ⟨hnonzero, hs'⟩ := (strictAt_iff (g p₀) ψ (x p₀)).1 hs
  have hr : ∃ i, d1 ψ i (x p₀) ≠ 0 := by
    by_contra! h
    apply hnonzero
    rw [← IH.ofCoords_fderiv (fderiv ℝ ψ (x p₀))]
    rw [show (fun k => fderiv ℝ ψ (x p₀) (axis k)) = 0 from funext h]
    ext y
    simp [IH.ofCoords_apply]
  have h0 : ∀ u : Fin n → ℝ, u ≠ 0 → 0 < Phi (g p₀) ψ (x p₀) u := fun u hu =>
    phi_pos hG hr hs' hu
  have htube : ∀ᶠ p in 𝓝 p₀, ∀ u ∈ Metric.sphere (0 : Fin n → ℝ) 1, 0 < Phi (g p) ψ (x p) u := by
    refine (isCompact_sphere (0 : Fin n → ℝ) 1).eventually_forall_of_forall_eventually fun u hu => ?_
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    exact (continuousAt_phi_parameter hψ hx hG hgc hΓ hr u).eventually (lt_mem_nhds (h0 u hu0))
  obtain ⟨i₀, hi₀⟩ := hr
  have hnz : ∀ᶠ p in 𝓝 p₀, d1 ψ i₀ (x p) ≠ 0 :=
    ((contDiff_d1_top' hψ i₀).continuous.continuousAt.comp hx).eventually_ne hi₀
  filter_upwards [htube, hnz] with p hp hpr
  refine strictAt_of_phi ⟨i₀, hpr⟩ fun u hu => ?_
  have hnorm : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hmem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    simpa [Metric.mem_sphere, norm_smul, hnorm.ne'] using inv_mul_cancel₀ hnorm.ne'
  have hnormpos := hp _ hmem
  have hu' : u = ‖u‖ • (‖u‖⁻¹ • u) := by rw [smul_inv_smul₀ hnorm.ne']
  rw [hu', phi_smul]
  exact mul_pos (pow_pos hnorm 2) hnormpos

theorem strict_parameter_compact {g : X → E n → Matrix (Fin n) (Fin n) ℝ} {p₀ : X} {K : Set (E n)}
    (hK : IsCompact K) {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hG : ∀ x ∈ K, (g p₀ x).PosDef)
    (hgc : ∀ x ∈ K, ∀ i j, ContinuousAt (fun p : X × E n => g p.1 p.2 i j) (p₀, x))
    (hΓ : ∀ x ∈ K, ∀ k i j,
      ContinuousAt (fun p : X × E n => christoffel (g p.1) p.2 k i j) (p₀, x))
    (hs : ∀ x ∈ K, StrictAt (g p₀) ψ x) :
    ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, StrictAt (g p) ψ x := by
  refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
  exact strict_parameter_nhds (g := fun p : X × E n => g p.1) (x := Prod.snd) hψ
    continuousAt_snd (hG x hx) (hgc x hx) (hΓ x hx) (hs x hx)

end LocalCalderon.Thm21.Geom.C8
