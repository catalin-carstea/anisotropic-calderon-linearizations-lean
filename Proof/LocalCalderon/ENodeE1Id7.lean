module
public import Proof.LocalCalderon.ENodeE1Ident
public import Proof.LocalCalderon.ENodeE1Cut
public import Proof.LocalCalderon.ProductUCPInt
import Mathlib

/-! # E1: regularity of the extension near the band, and the identity `A_{1,x}(θH') = F₁`

`O = N ∩ {x ∈ Ω, y ∈ Y°}` contains the band; there `H'` has a weak derivative `DH` in `L²_loc`
(`e12_reg_setup`).  For tests `φ` on the inner tube, `∫ θH' A₁ᵀφ = ∫ F₁ φ` (`e12_ident7`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
  LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- `{x ∈ Ω, y ∈ Y°}`. -/
def e12Vs (C : Collar n) : Set (P n) := {p | p.1 ∈ C.Ω ∧ p.2 ∈ interior C.Y}

/-- The complex cutoff. -/
def e12Th (C : Collar n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) : P n → ℂ :=
  fun p => ((C.cut θ₀ m s p : ℝ) : ℂ)

theorem e12_Vs_open (C : Collar n) : IsOpen (e12Vs C) :=
  (C.Ω.isOpen.preimage continuous_fst).inter (isOpen_interior.preimage continuous_snd)

theorem e12_Th_contDiffOn (C : Collar n) {θ₀ : ℝ → ℝ} {m : ℕ} {s : ℝ}
    (hreg : ContDiffOn ℝ ∞ (C.cut θ₀ m s) (e12Z C)) :
    ContDiffOn ℝ ∞ (e12Th C θ₀ m s) (e12Vs C) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn hreg).mono fun _ hp => hp.2

theorem e12_Th_loc {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) (C : Collar n) {m : ℕ} {s : ℝ}
    (hs : 0 < s) (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) {p : P n} (hp : p ∈ e12Vs C)
    (hpD : p ∉ e12Bd C m s) : ∃ c : ℂ, e12Th C θ₀ m s =ᶠ[𝓝 p] fun _ => c := by
  obtain ⟨c, -, hc, -⟩ := e12_cut_locConst hθ C hs hsmall (p := p) hp.2 hpD
  exact ⟨(c : ℂ), by filter_upwards [hc] with q hq; simp [e12Th, hq]⟩

theorem e12_innerTube_sub (C : Collar n) : C.innerTube ⊆ e12Vs C := fun p hp =>
  ⟨e12_mem_Ω_of_ed_lt C (hp.2.trans ENNReal.ofReal_lt_top), hp.1⟩

theorem e12_Bd_sub_Vs (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) : e12Bd C m s ⊆ e12Vs C := fun p hp =>
  ⟨(e12_Bd_props C hs hsmall hp).2.1, hp.1⟩

theorem e12_Vs_sub (C : Collar n) :
    e12Vs C ⊆ ((C.Ω : Set (E n)) ×ˢ (C.Ω : Set (E n))) := fun p hp =>
  ⟨hp.1, C.Y_sub_Ω (interior_subset hp.2)⟩

theorem e12_weakMixed_mono {L₁ L₂ : Op n} {B : (E n → ℂ) → E n → ℂ} {X X' : Set (P n)}
    {G H : P n → ℂ} (h : WeakMixed L₁ L₂ B X G H) (hX : X' ⊆ X) : WeakMixed L₁ L₂ B X' G H :=
  ⟨fun K hK hKc => h.1 K (hK.trans hX) hKc,
    fun φ hφ => h.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hX⟩⟩

/-- Regularity of the extension on `O = N ∩ {x ∈ Ω, y ∈ Y°}`. -/
theorem e12_reg_setup (S : Setting n) {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R) {N : Set (P n)} {H' : P n → ℂ}
    (hext : S.ExtAt m s N H') :
    ∃ DH : P n → P n →L[ℝ] ℂ, e12Bd S.C m s ⊆ N ∩ e12Vs S.C ∧
      WeakMixed S.L₁ S.L₂ S.B (N ∩ e12Vs S.C) S.G H' ∧
      TauCeti.HasWeakFDerivOn volume ⟨N ∩ e12Vs S.C, hext.1.inter (e12_Vs_open S.C)⟩ H' DH ∧
      ∀ Q ⊆ N ∩ e12Vs S.C, IsCompact Q →
        MemLp H' 2 (volume.restrict Q) ∧ MemLp DH 2 (volume.restrict Q) := by
  obtain ⟨hN, hTN, hNd, hW, -⟩ := hext
  have hO : IsOpen (N ∩ e12Vs S.C) := hN.inter (e12_Vs_open S.C)
  have hsub : N ∩ e12Vs S.C ⊆ ((S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n))) ∩ offDiag :=
    fun p hp => ⟨e12_Vs_sub S.C hp.2, hNd hp.1⟩
  have hWO : WeakMixed S.L₁ S.L₂ S.B (N ∩ e12Vs S.C) S.G H' :=
    e12_weakMixed_mono hW fun p hp => Or.inr hp.1
  obtain ⟨DH, _D2H, hL, hD, -⟩ := ENodeE1Reg.mixed_h2 S hO hsub hWO
  refine ⟨DH, fun p hp => ⟨hTN (e12_Bd_props S.C hs hsmall hp).1,
    e12_Bd_sub_Vs S.C hs hsmall hp⟩, hWO, hD, fun Q hQ hQc => ⟨(hL Q hQ hQc).1, (hL Q hQ hQc).2.1⟩⟩

theorem e12_locInt_apply {O : Set (P n)} (hO : IsOpen O) {DH : P n → P n →L[ℝ] ℂ}
    (h : ∀ Q ⊆ O, IsCompact Q → MemLp DH 2 (volume.restrict Q)) (v : P n) :
    LocallyIntegrableOn (fun p => DH p v) O := by
  rw [locallyIntegrableOn_iff hO.isLocallyClosed]
  intro K hKO hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact ((h K hKO hK).integrable (by norm_num)).apply_continuousLinearMap v

/-- `θφ` is supported in the tube part of the inner tube: away from `d < 2r`. -/
theorem e12_tsupport_Thφ {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) (C : Collar n) {m : ℕ} {s : ℝ}
    (hs : 0 < s) (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) {φ : P n → ℂ}
    (hφ : tsupport φ ⊆ C.innerTube) :
    tsupport (fun q => e12Th C θ₀ m s q * φ q) ⊆ C.Tube m s ∩ e12Vs C := by
  intro p hp
  have hpφ : p ∈ C.innerTube := hφ (tsupport_mul_subset_right hp)
  have hr := CutReg.r_pos' C (m := m) hs p.2
  have hge : ENNReal.ofReal (2 * C.r m s p.2) ≤ C.ed p.1 p.2 := by
    by_contra hlt
    rw [not_le] at hlt
    have h0 : (fun q => e12Th C θ₀ m s q * φ q) =ᶠ[𝓝 p] 0 := by
      filter_upwards [e12_lt_ev C m s 2 hpφ.1 hlt] with q hq
      simp [e12Th, e12_cut_zero hθ C hs hq.2]
    exact notMem_tsupport_iff_eventuallyEq.mpr h0 hp
  have hR := hsmall p.2 (interior_subset hpφ.1)
  have hV := e12_innerTube_sub C hpφ
  refine ⟨⟨hpφ.1, hV.1, ?_, ?_⟩, hV⟩
  · refine lt_of_lt_of_le ?_ hge
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  · exact hpφ.2.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])).2
      (by linarith [C.R_pos]))

/-- The `x`-commutator error `F₁`. -/
def e12F1 (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (H' : P n → ℂ)
    (DH : P n → P n →L[ℝ] ℂ) : P n → ℂ :=
  e12F (fun q => (Lt S.L₁).a q.1) (fun q => (Lt S.L₁).b q.1) Sum.inl (e12Th S.C θ₀ m s) H' DH

theorem e12_L1_coeff (S : Setting n) :
    (∀ i k, ContDiffOn ℝ ∞ (fun p : P n => (Lt S.L₁).a p.1 i k) (e12Vs S.C)) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun p : P n => (Lt S.L₁).b p.1 i) (e12Vs S.C)) := by
  have hLt := Lt_admissible S.C.Ω.isOpen S.adm₁
  exact ⟨fun i k => (hLt.1 i k).comp contDiff_fst.contDiffOn fun p hp => hp.1,
    fun i => (hLt.2.1 i).comp contDiff_fst.contDiffOn fun p hp => hp.1⟩

/-- **Identity (7)** before masking. -/
theorem e12_ident7 (S : Setting n) {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hreg : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) (e12Z S.C)) {N : Set (P n)} {H' : P n → ℂ}
    (hext : S.ExtAt m s N H') {DH : P n → P n →L[ℝ] ℂ}
    (hD : TauCeti.HasWeakFDerivOn volume ⟨N ∩ e12Vs S.C, hext.1.inter (e12_Vs_open S.C)⟩ H' DH)
    (hL : ∀ Q ⊆ N ∩ e12Vs S.C, IsCompact Q →
      MemLp H' 2 (volume.restrict Q) ∧ MemLp DH 2 (volume.restrict Q))
    (hWO : WeakMixed S.L₁ S.L₂ S.B (N ∩ e12Vs S.C) S.G H')
    {φ : P n → ℂ} (hφ : TestOn S.C.innerTube φ) :
    Integrable (fun p => S.Kker θ₀ m s H' p * inX S.L₁.appT φ p) ∧
    ∫ p, S.Kker θ₀ m s H' p * inX S.L₁.appT φ p = ∫ p, e12F1 S θ₀ m s H' DH p * φ p := by
  have hO : IsOpen (N ∩ e12Vs S.C) := hext.1.inter (e12_Vs_open S.C)
  have hBO : e12Bd S.C m s ⊆ N ∩ e12Vs S.C := fun p hp =>
    ⟨hext.2.1 (e12_Bd_props S.C hs hsmall hp).1, e12_Bd_sub_Vs S.C hs hsmall hp⟩
  obtain ⟨ha, hb⟩ := e12_L1_coeff S
  have hadm := S.adm₁
  have hψ : ContDiff ℝ ∞ (fun q => e12Th S.C θ₀ m s q * φ q) :=
    e12_contDiff_mul (e12_Vs_open S.C) (e12_Th_contDiffOn S.C hreg) hφ.1
      (hφ.2.2.trans (e12_innerTube_sub S.C))
  have hψs : tsupport (fun q => e12Th S.C θ₀ m s q * φ q) ⊆ N ∩ e12Vs S.C := fun p hp =>
    ⟨hext.2.1 (e12_tsupport_Thφ hθ S.C hs hsmall hφ.2.2 hp).1,
      (e12_tsupport_Thφ hθ S.C hs hsmall hφ.2.2 hp).2⟩
  have hψc : HasCompactSupport (fun q => e12Th S.C θ₀ m s q * φ q) := hφ.2.1.mul_left
  have hint : Integrable (fun p => H' p * inX S.L₁.appT (fun q => e12Th S.C θ₀ m s q * φ q) p) :=
    PU.integrable_inX S.L₁ S.C.Ω.isOpen hadm.1 hadm.2.1 hadm.2.2.1
      (fun Q hQ hQc => (hL Q hQ hQc).1) hψ hψc hψs fun p hp => (hψs hp).2.1
  have hzero : ∫ p, H' p * inX S.L₁.appT (fun q => e12Th S.C θ₀ m s q * φ q) p = 0 :=
    (hWO.2 _ ⟨hψ, hψc, hψs⟩).1
  have key := e12_ident hO (e12_Vs_open S.C) hBO ha hb (T := inX S.L₁.appT)
    (c := fun q => (Lt S.L₁).c q.1)
    (fun ψ hψ p hp => e12_inX_appT S.L₁ S.C.Ω.isOpen hadm.1 hadm.2.1 hψ hp.1)
    (fun ψ _ p h => (sum_appT_zero S.L₁ S.L₁ h).2.1)
    (e12_Th_contDiffOn S.C hreg) (fun p hp hpD => e12_Th_loc hθ S.C hs hsmall hp hpD)
    hD (e12_locInt_of_l2 hO fun Q hQ hQc => (hL Q hQ hQc).1)
    (e12_locInt_apply hO fun Q hQ hQc => (hL Q hQ hQc).2) hφ.1 hφ.2.1
    (hφ.2.2.trans (e12_innerTube_sub S.C)) hint
  rw [hzero, zero_add] at key
  exact key

end LocalCalderon.Thm21.E12
