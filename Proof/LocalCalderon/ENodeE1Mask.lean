module
public import Proof.LocalCalderon.ENodeE1Id8
public import Proof.LocalCalderon.ENodeE1Slice
import Proof.LocalCalderon.CollarBG
import Mathlib

/-! # E1: the masked errors

On `O = N ∩ {x ∈ Ω, y ∈ Y°}` the extension `H'` vanishes almost everywhere where `y ∈ W`
(`Van`); `e12Hz`, `e12DHz` zero it there exactly (`e12_zero_W`).  Almost every slice of `H'` is
weakly differentiable (`e12_ae_GY`, `e12_ae_GX`).  The errors are the commutators restricted to
the band and to good slices (`e12R1`, `e12R2`); they agree almost everywhere with the commutators
(`e12_R1_ae`, `e12_R2_ae`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
  LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

open Classical in
/-- `H` set to zero where `y ∈ W`. -/
def e12Hz (C : Collar n) (H : P n → ℂ) : P n → ℂ := fun p => if p.2 ∈ C.W then 0 else H p

open Classical in
/-- `DH` set to zero where `y ∈ W`. -/
def e12DHz (C : Collar n) (DH : P n → P n →L[ℝ] ℂ) : P n → P n →L[ℝ] ℂ :=
  fun p => if p.2 ∈ C.W then 0 else DH p

theorem e12_r_le_one (C : Collar n) {m : ℕ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n}
    (hy : y ∈ C.Y) : C.r m s y ≤ 1 := by
  have hyψ : |C.ψ y| ≤ 3 * C.t₀ := by rw [C.Y_def] at hy; exact hy.2.2
  have ht : C.t y ≤ 1 / 16 := by
    unfold Collar.t
    linarith [(abs_le.mp hyψ).2, C.t₀_small]
  have hw := RadiusAux.wS_pos s (C.t y) hs.1
  have hwW := BG.wS_le_W0 hs.1 hs.2 ht
  rw [BG.Collar_r_eq C hs.1 y]
  exact pow_le_one₀ hw.le (hwW.trans BG.W0_lt_one.le)

/-- The commutator error vanishes where the cutoff is locally constant. -/
theorem e12_F_zero_of_loc {A : P n → Matrix (Fin n) (Fin n) ℂ} {b : P n → Fin n → ℂ}
    {σ : Fin n → Fin n ⊕ Fin n} {Θ H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ} {p : P n} {c : ℂ}
    (h : Θ =ᶠ[𝓝 p] fun _ => c) : e12F A b σ Θ H DH p = 0 := by
  have hW : ∀ k, e12W A Θ σ k p = 0 := fun k => (e12_W_ev_zero h σ k).self_of_nhds
  have hdW : ∀ k, pd (e12W A Θ σ k) (σ k) p = 0 := fun k =>
    (e12_pd_ev_zero (e12_W_ev_zero h σ k) (σ k)).self_of_nhds
  have hV : e12V A b Θ σ p = 0 := (e12_V_ev_zero h σ).self_of_nhds
  simp [e12F, hW, hdW, hV]

theorem e12_F_congr {A : P n → Matrix (Fin n) (Fin n) ℂ} {b : P n → Fin n → ℂ}
    {σ : Fin n → Fin n ⊕ Fin n} {Θ H H₂ : P n → ℂ} {DH DH₂ : P n → P n →L[ℝ] ℂ} {p : P n}
    (h1 : H p = H₂ p) (h2 : DH p = DH₂ p) : e12F A b σ Θ H DH p = e12F A b σ Θ H₂ DH₂ p := by
  simp only [e12F, h1, h2]

theorem e12_F_zero_of_W (C : Collar n) {A : P n → Matrix (Fin n) (Fin n) ℂ}
    {b : P n → Fin n → ℂ} {σ : Fin n → Fin n ⊕ Fin n} {Θ H : P n → ℂ}
    {DH : P n → P n →L[ℝ] ℂ} {p : P n} (hp : p.2 ∈ C.W) :
    e12F A b σ Θ (e12Hz C H) (e12DHz C DH) p = 0 := by
  simp [e12F, e12Hz, e12DHz, hp]

/-- `Van` and the extension make `H'` and `DH` vanish almost everywhere on `O ∩ {y ∈ W}`. -/
theorem e12_zero_W (S : Setting n) (hvan : S.Van) {m : ℕ} {s : ℝ} {N : Set (P n)}
    {H' : P n → ℂ} (hext : S.ExtAt m s N H') (O : Opens (P n)) (hON : (O : Set (P n)) ⊆ N)
    (hOV : (O : Set (P n)) ⊆ e12Vs S.C) {DH : P n → P n →L[ℝ] ℂ}
    (hD : TauCeti.HasWeakFDerivOn volume O H' DH) :
    H' =ᵐ[volume.restrict O] e12Hz S.C H' ∧ DH =ᵐ[volume.restrict O] e12DHz S.C DH := by
  set t : Set (P n) := {p | p.2 ∈ S.C.W} with ht_def
  have ht : IsOpen t := S.C.W_open.preimage continuous_snd
  set A : Set (P n) := (O : Set (P n)) ∩ t with hA_def
  have hAm : MeasurableSet A := (O.isOpen.inter ht).measurableSet
  have hAc : A ⊆ cross (S.C.Ω : Set (E n)) S.C.W := fun p hp =>
    ⟨Or.inr ⟨(hOV hp.1).1, hp.2⟩, hext.2.2.1 (hON hp.1)⟩
  have hAv : A ⊆ ((S.C.Ω : Set (E n)) ×ˢ S.C.W) ∩ offDiag := fun p hp =>
    ⟨⟨(hOV hp.1).1, hp.2⟩, hext.2.2.1 (hON hp.1)⟩
  have h1 : ∀ᵐ p ∂volume.restrict A, H' p = S.H p :=
    ae_restrict_of_ae_restrict_of_subset hAc hext.2.2.2.2
  have h2 : ∀ᵐ p ∂volume.restrict A, S.H p = 0 :=
    ae_restrict_of_ae_restrict_of_subset hAv hvan
  have h3 : ∀ᵐ p ∂volume, p ∈ A → H' p = 0 := by
    rw [← ae_restrict_iff' hAm]
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2]
  have h4 : ∀ᵐ p ∂volume.restrict O, p ∈ t → H' p = 0 := by
    filter_upwards [ae_restrict_of_ae h3, ae_restrict_mem O.isOpen.measurableSet] with p hp hpO hpt
    exact hp ⟨hpO, hpt⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [h4] with p hp
    by_cases hpt : p.2 ∈ S.C.W
    · simp [e12Hz, hpt, hp hpt]
    · simp [e12Hz, hpt]
  · let b := Module.finBasis ℝ (P n)
    have h5 : ∀ i, ∀ᵐ p ∂volume.restrict O, p ∈ t → DH p (b i) = 0 := fun i =>
      (TauCeti.hasWeakFDerivOn_iff.1 hD (b i)).ae_eq_zero_of_isOpen ht h4
    filter_upwards [ae_all_iff.2 h5] with p hp
    by_cases hpt : p.2 ∈ S.C.W
    · simp only [e12DHz, hpt, if_true]
      exact ContinuousLinearMap.coe_injective (b.ext fun i => by simpa using hp i hpt)
    · simp [e12DHz, hpt]

/-- The zeroed extension keeps the weak derivative. -/
theorem e12_weak_z (C : Collar n) {O : Opens (P n)} {H' : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ}
    (hD : TauCeti.HasWeakFDerivOn volume O H' DH)
    (hz : H' =ᵐ[volume.restrict O] e12Hz C H' ∧ DH =ᵐ[volume.restrict O] e12DHz C DH) :
    TauCeti.HasWeakFDerivOn volume O (e12Hz C H') (e12DHz C DH) :=
  (hD.congr_ae hz.1).congr_ae_deriv hz.2

/-- Slice of an open set at a fixed second coordinate. -/
def e12slY (O : Opens (P n)) (y : E n) : Opens (E n) :=
  ⟨{w | (w, y) ∈ O}, O.isOpen.preimage (continuous_id.prodMk continuous_const)⟩

/-- Slice of an open set at a fixed first coordinate. -/
def e12slX (O : Opens (P n)) (x : E n) : Opens (E n) :=
  ⟨{y | (x, y) ∈ O}, O.isOpen.preimage (continuous_const.prodMk continuous_id)⟩

/-- Centres `y` whose `x`-slice is weakly differentiable. -/
def e12GY (O : Opens (P n)) (H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) : Set (E n) :=
  {y | ∀ k : Fin n, TauCeti.HasWeakLineDerivOn volume (e12slY O y) (fun w => H (w, y))
    (fun w => DH (w, y) (dirv (Sum.inl k))) (axis k)}

/-- Points `x` whose `y`-slice is weakly differentiable. -/
def e12GX (O : Opens (P n)) (H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) : Set (E n) :=
  {x | ∀ k : Fin n, TauCeti.HasWeakLineDerivOn volume (e12slX O x) (fun y => H (x, y))
    (fun y => DH (x, y) (dirv (Sum.inr k))) (axis k)}

theorem e12_ae_GY {O : Opens (P n)} {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ}
    (hD : TauCeti.HasWeakFDerivOn volume O H DH) : ∀ᵐ y, y ∈ e12GY O H DH := by
  refine ae_all_iff.2 fun k => ?_
  have h := TauCeti.hasWeakFDerivOn_iff.1 hD (dirv (Sum.inl k))
  have hp := e12_prodId_of_weak (volume : Measure (E n)) (volume : Measure (E n)) (Ω := O)
    (u := H) (u' := fun p => DH p (dirv (Sum.inl k))) (v := axis k) h
  exact e12_slice_weak volume volume O.isOpen h.locallyIntegrableOn
    h.locallyIntegrableOn_deriv hp

theorem e12_ae_GX {O : Opens (P n)} {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ}
    (hD : TauCeti.HasWeakFDerivOn volume O H DH) : ∀ᵐ x, x ∈ e12GX O H DH := by
  refine ae_all_iff.2 fun k => ?_
  have h := TauCeti.hasWeakFDerivOn_iff.1 hD (dirv (Sum.inr k))
  have hp := e12_prodId_of_weak_snd (volume : Measure (E n)) (volume : Measure (E n)) (Ω := O)
    (u := H) (u' := fun p => DH p (dirv (Sum.inr k))) (w := axis k) h
  exact e12_slice_weak_snd volume volume O.isOpen h.locallyIntegrableOn
    h.locallyIntegrableOn_deriv hp

theorem e12_null_snd {B : Set (E n)} (hB : ∀ᵐ y, y ∈ B) : ∀ᵐ p : P n, p.2 ∈ B := by
  rw [ae_iff] at hB ⊢
  have : {p : P n | ¬p.2 ∈ B} = univ ×ˢ {y | ¬y ∈ B} := by ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, hB, mul_zero]

theorem e12_null_fst {B : Set (E n)} (hB : ∀ᵐ x, x ∈ B) : ∀ᵐ p : P n, p.1 ∈ B := by
  rw [ae_iff] at hB ⊢
  have : {p : P n | ¬p.1 ∈ B} = {x | ¬x ∈ B} ×ˢ univ := by ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, hB, zero_mul]

end LocalCalderon.Thm21.E12
