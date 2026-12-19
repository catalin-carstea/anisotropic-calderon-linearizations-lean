module
public import Proof.LocalCalderon.ENodeE1Pair2
import Mathlib

/-! # E1: the errors `R₁`, `R₂c` and all clauses of `Errors`

`R₁ = 1_{Bd ∩ {y good}} e12F1(H_z)`, `R₂c = 1_{Bd ∩ {x good}} e12F2(H_z)` where `H_z` is the
extension set to zero over `W`, "good" means a weakly differentiable slice and, for `x`, an
integrable `y`-slice of the band commutator when `x ∈ Y₀`.  `e12_errors_core` proves every clause
of `Errors` with the constant `e12Cc`; almost every `x ∈ Y₀` is good by `e12_IX_Y0`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
  LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The mask of `R₁`: band points with a good `x`-slice. -/
abbrev e12M1 (C : Collar n) (m : ℕ) (s : ℝ) (O : Opens (P n)) (H : P n → ℂ)
    (DH : P n → P n →L[ℝ] ℂ) : Set (P n) :=
  {p | p ∈ e12Bd C m s ∧ p.2 ∈ e12GY O H DH}

/-- Points `x` whose `y`-slice of the band commutator `e12F2` is integrable. -/
abbrev e12IX (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (H : P n → ℂ)
    (DH : P n → P n →L[ℝ] ℂ) : Set (E n) :=
  {x | Integrable (fun y => (e12Bd S.C m s).indicator (e12F2 S θ₀ m s H DH) (x, y))}

/-- The mask of `R₂c`: band points with `x ∈ X'`. -/
abbrev e12M2 (C : Collar n) (m : ℕ) (s : ℝ) (X' : Set (E n)) : Set (P n) :=
  {p | p ∈ e12Bd C m s ∧ p.1 ∈ X'}

theorem e12_R2_eq (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (X' : Set (E n))
    (H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) :
    e12R2 S θ₀ m s X' H DH = (e12M2 S.C m s X').indicator (e12F2 S θ₀ m s H DH) := rfl

theorem e12_F_zero_off {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) (C : Collar n) {m : ℕ} {s : ℝ}
    (hs : 0 < s) (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) {p : P n}
    (hp : p.2 ∈ interior C.Y) (hpB : p ∉ e12Bd C m s) {A : P n → Matrix (Fin n) (Fin n) ℂ}
    {b : P n → Fin n → ℂ} {σ : Fin n → Fin n ⊕ Fin n} {H : P n → ℂ}
    {DH : P n → P n →L[ℝ] ℂ} : e12F A b σ (e12Th C θ₀ m s) H DH p = 0 := by
  obtain ⟨c, -, hc, -⟩ := e12_cut_locConst hθ C hs hsmall (p := p) hp hpB
  exact e12_F_zero_of_loc (c := (c : ℂ)) (by filter_upwards [hc] with q hq; simp [e12Th, hq])

theorem e12_supp (C : Collar n) {m : ℕ} {s : ℝ} {M : Set (P n)} (hM : M ⊆ e12Bd C m s)
    {A : P n → Matrix (Fin n) (Fin n) ℂ} {b : P n → Fin n → ℂ} {σ : Fin n → Fin n ⊕ Fin n}
    {Θ H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ} (p : P n)
    (h : M.indicator (e12F A b σ Θ (e12Hz C H) (e12DHz C DH)) p ≠ 0) :
    p.2 ∈ interior C.Y ∧ p.2 ∉ C.W ∧ ENNReal.ofReal (2 * C.r m s p.2) ≤ C.ed p.1 p.2 ∧
      C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * C.r m s p.2) := by
  by_cases hpM : p ∈ M
  · have hB := hM hpM
    refine ⟨hB.1, fun hW => h ?_, hB.2⟩
    rw [indicator_of_mem hpM]
    exact e12_F_zero_of_W C hW
  · exact absurd (indicator_of_notMem hpM _) h

theorem e12_L2 (C : Collar n) {m : ℕ} {s : ℝ} (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R)
    {O : Set (P n)} (hBO : e12Bd C m s ⊆ O) {A : P n → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i k, ContDiffOn ℝ ∞ (fun p => A p i k) (e12Vs C)) {b : P n → Fin n → ℂ}
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun p => b p i) (e12Vs C)) {Θ : P n → ℂ}
    (hΘ : ContDiffOn ℝ ∞ Θ (e12Vs C)) (σ : Fin n → Fin n ⊕ Fin n)
    (hBV : e12Bd C m s ⊆ e12Vs C) {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ}
    (hL : ∀ Q ⊆ O, IsCompact Q → MemLp H 2 (volume.restrict Q) ∧ MemLp DH 2 (volume.restrict Q))
    {M : Set (P n)} (hMB : M ⊆ e12Bd C m s) (hM : ∀ᵐ p, p ∈ e12Bd C m s → p ∈ M) :
    L2LocOn C.innerTube (M.indicator (e12F A b σ Θ H DH)) := by
  intro K hK hKc
  have hDK : IsCompact (e12Bd C m s ∩ K) :=
    e12_Bd_inter_compact C hsmall hKc fun p hp => (hK hp).1
  have hsub : e12Bd C m s ∩ K ⊆ O := fun p hp => hBO hp.1
  exact e12_mask_L2 hBO hMB hM hKc hDK
    (e12_memLp_F (e12_Vs_open C) hA hb hΘ σ hDK (fun p hp => hBV hp.1)
      (hL _ hsub hDK).1 (hL _ hsub hDK).2)

theorem e12_Lz (C : Collar n) {O : Set (P n)} {H' : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ}
    (hL : ∀ Q ⊆ O, IsCompact Q → MemLp H' 2 (volume.restrict Q) ∧ MemLp DH 2 (volume.restrict Q))
    (hzH : H' =ᵐ[volume.restrict O] e12Hz C H') (hzD : DH =ᵐ[volume.restrict O] e12DHz C DH) :
    ∀ Q ⊆ O, IsCompact Q → MemLp (e12Hz C H') 2 (volume.restrict Q) ∧
      MemLp (e12DHz C DH) 2 (volume.restrict Q) := fun Q hQ hc =>
  ⟨(hL Q hQ hc).1.ae_eq (ae_restrict_of_ae_restrict_of_subset hQ hzH),
    (hL Q hQ hc).2.ae_eq (ae_restrict_of_ae_restrict_of_subset hQ hzD)⟩

theorem e12_enorm_Hz (C : Collar n) (H : P n → ℂ) (p : P n) : ‖e12Hz C H p‖ₑ ≤ ‖H p‖ₑ := by
  unfold e12Hz; split_ifs <;> simp

/-- The `x`-slices of `R₁` are integrable. -/
theorem e12_R1_slice (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hreg : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) (e12Z S.C)) (hn : 0 < n) {O : Opens (P n)}
    (hBO : e12Bd S.C m s ⊆ O) {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ} (y : E n) :
    Integrable (fun w => (e12M1 S.C m s O H DH).indicator
      (e12F1 S θ₀ m s H DH) (w, y)) := by
  by_cases hy : y ∈ interior S.C.Y ∧ y ∈ e12GY O H DH
  · let Kw : Set (E n) := {w | (w, y) ∈ e12Bd S.C m s}
    have hKw : IsCompact Kw := by
      have hc := e12_slice_fst_compact (e12_band_compact S.C hsmall isCompact_singleton
        (singleton_subset_iff.2 (interior_subset hy.1))) y
      convert hc using 1
      ext w
      simp only [Kw, e12Bd, mem_setOf_eq, mem_singleton_iff, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hy.1, h⟩⟩
    have e : (fun w => (e12M1 S.C m s O H DH).indicator
        (e12F1 S θ₀ m s H DH) (w, y)) = Kw.indicator (fun w => e12F1 S θ₀ m s H DH (w, y)) := by
      funext w
      by_cases hw : w ∈ Kw
      · rw [indicator_of_mem hw, indicator_of_mem (show (w, y) ∈ e12M1 S.C m s O H DH from ⟨hw, hy.2⟩)]
      · rw [indicator_of_notMem hw, indicator_of_notMem (show (w, y) ∉ e12M1 S.C m s O H DH from fun h => hw h.1)]
    rw [e]
    have hKU : Kw ⊆ e12slY O y := fun w hw => hBO hw
    have hu : LocallyIntegrableOn (fun w => H (w, y)) (e12slY O y) :=
      (TauCeti.hasWeakLineDerivOn_iff_testFunction.1 (hy.2 ⟨0, hn⟩)).2.1
    have hu' : ∀ k, LocallyIntegrableOn (fun w => DH (w, y) (dirv (Sum.inl k))) (e12slY O y) :=
      fun k => (TauCeti.hasWeakLineDerivOn_iff_testFunction.1 (hy.2 k)).2.2.1
    refine IntegrableOn.integrable_indicator ?_ hKw.measurableSet
    exact e12_int_F_slice (e12_Vs_open S.C) (e12_L1_coeff S).1 (e12_L1_coeff S).2
      (e12_Th_contDiffOn S.C hreg) Sum.inl hKw (continuous_id.prodMk continuous_const)
      (fun w hw => e12_Bd_sub_Vs S.C hs hsmall hw)
      (hu.integrableOn_compact_subset hKU hKw)
      (fun k => (hu' k).integrableOn_compact_subset hKU hKw)
  · have e : (fun w => (e12M1 S.C m s O H DH).indicator
        (e12F1 S θ₀ m s H DH) (w, y)) = fun _ => 0 := by
      funext w
      exact indicator_of_notMem (show (w, y) ∉ e12M1 S.C m s O H DH from
        fun h => hy ⟨h.1.1, h.2⟩) _
    rw [e]; exact integrable_zero _ _ _

/-- Over `x ∈ Y₀` the band slice lies in `{χ = 1}` (`near_one`), a compact subset of `Y°`, where
the band commutator is `L²`; hence almost every such `y`-slice is integrable. -/
theorem e12_IX_Y0 (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hreg : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) (e12Z S.C)) {O : Set (P n)}
    (hBO : e12Bd S.C m s ⊆ O) {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ}
    (hL : ∀ Q ⊆ O, IsCompact Q → MemLp H 2 (volume.restrict Q) ∧ MemLp DH 2 (volume.restrict Q)) :
    ∀ᵐ x, x ∈ S.C.Y₀ → Integrable (fun y => (e12Bd S.C m s).indicator
      (e12F2 S θ₀ m s H DH) (x, y)) := by
  have hQY : tsupport S.C.χ ⊆ S.C.Y := S.C.χ_supp.trans interior_subset
  have hQc : IsCompact (tsupport S.C.χ) :=
    S.C.Y_compact.of_isClosed_subset (isClosed_tsupport _) hQY
  let Bq : Set (P n) := {p : P n | p.2 ∈ tsupport S.C.χ ∧
    ENNReal.ofReal (2 * S.C.r m s p.2) ≤ S.C.ed p.1 p.2 ∧
      S.C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * S.C.r m s p.2)}
  have hBqc : IsCompact Bq := e12_band_compact S.C hsmall hQc hQY
  have hBqB : Bq ⊆ e12Bd S.C m s := fun p hp => ⟨S.C.χ_supp hp.1, hp.2⟩
  have hBqO : Bq ⊆ O := fun p hp => hBO (hBqB hp)
  have hF : MemLp (e12F2 S θ₀ m s H DH) 2 (volume.restrict Bq) :=
    e12_memLp_F (e12_Vs_open S.C) (e12_L2_coeff S).1 (e12_L2_coeff S).2
      (e12_Th_contDiffOn S.C hreg) Sum.inr hBqc
      (fun p hp => e12_Bd_sub_Vs S.C hs hsmall (hBqB hp))
      (hL _ hBqO hBqc).1 (hL _ hBqO hBqc).2
  haveI : IsFiniteMeasure (volume.restrict Bq) :=
    isFiniteMeasure_restrict.2 hBqc.measure_lt_top.ne
  have hI : Integrable (Bq.indicator (e12F2 S θ₀ m s H DH)) :=
    IntegrableOn.integrable_indicator (hF.integrable (by norm_num)) hBqc.measurableSet
  rw [Measure.volume_eq_prod] at hI
  filter_upwards [hI.prod_right_ae] with x hx hxY
  refine hx.congr (Eventually.of_forall fun y => ?_)
  by_cases hB : (x, y) ∈ e12Bd S.C m s
  · have hlt : S.C.ed x y < ENNReal.ofReal (2 * S.C.R) := by
      refine lt_of_le_of_lt hB.2.2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith [S.C.R_pos])).2 ?_)
      linarith [hsmall y (interior_subset hB.1), S.C.R_pos]
    have h1 : S.C.χ y = 1 := S.C.near_one x hxY y hlt
    have hq : (x, y) ∈ Bq :=
      ⟨subset_tsupport _ (by rw [Function.mem_support, h1]; norm_num), hB.2⟩
    show Bq.indicator _ (x, y) = (e12Bd S.C m s).indicator _ (x, y)
    rw [indicator_of_mem hq, indicator_of_mem hB]
  · show Bq.indicator _ (x, y) = (e12Bd S.C m s).indicator _ (x, y)
    rw [indicator_of_notMem (fun h => hB (hBqB h)), indicator_of_notMem hB]

/-- **E1 core**: every clause of `Errors`. -/
theorem e12_errors_core (hn : 2 ≤ n) (S : Setting n) {K : ℕ → ℝ} {Kc : ℝ}
    (hstd : S.Std K Kc) {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hreg : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) (e12Z S.C)) {Cj : ℕ → ℝ}
    (hbd : ∀ k : ℕ, ∀ p : P n, p.2 ∈ interior S.C.Y →
      ‖iteratedFDeriv ℝ k (S.C.cut θ₀ m s) p‖ ≤ Cj k * S.C.r m s p.2 ^ (-(k : ℝ)))
    {N : Set (P n)} {H' : P n → ℂ} (hext : S.ExtAt m s N H') :
    ∃ R₁ R₂c : P n → ℂ, S.Errors θ₀ m s (e12Cc n Kc Cj) H' R₁ R₂c := by
  have hs0 : 0 < s := hs.1
  have hn0 : 0 < n := by omega
  obtain ⟨DH, hBd, hWO, hD, hL⟩ := e12_reg_setup S hs0 hsmall hext
  let O : Opens (P n) := ⟨N ∩ e12Vs S.C, hext.1.inter (e12_Vs_open S.C)⟩
  have hBO : e12Bd S.C m s ⊆ O := hBd
  have hBV : e12Bd S.C m s ⊆ e12Vs S.C := e12_Bd_sub_Vs S.C hs0 hsmall
  obtain ⟨hzH, hzD⟩ := e12_zero_W S hstd.van hext O inter_subset_left inter_subset_right hD
  have hDz := e12_weak_z S.C hD ⟨hzH, hzD⟩
  have hLz := e12_Lz S.C hL hzH hzD
  have hGY : ∀ᵐ p : P n, p ∈ e12Bd S.C m s →
      p ∈ e12M1 S.C m s O (e12Hz S.C H') (e12DHz S.C DH) := by
    filter_upwards [e12_null_snd (e12_ae_GY hDz)] with p hp hpB
    exact ⟨hpB, hp⟩
  have hGX : ∀ᵐ p : P n, p ∈ e12Bd S.C m s →
      p ∈ e12M2 S.C m s (e12GX O (e12Hz S.C H') (e12DHz S.C DH) ∩
        {x | x ∈ S.C.Y₀ → x ∈ e12IX S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH)}) := by
    have hXa : ∀ᵐ x, x ∈ e12GX O (e12Hz S.C H') (e12DHz S.C DH) ∩
        {x | x ∈ S.C.Y₀ → x ∈ e12IX S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH)} := (e12_ae_GX hDz).and
          (e12_IX_Y0 S hs0 hsmall hreg hBO hLz)
    filter_upwards [e12_null_fst hXa] with p hp hpB
    exact ⟨hpB, hp⟩
  have hoff1 : ∀ {φ : P n → ℂ}, TestOn S.C.innerTube φ → ∀ p, p ∉ e12Bd S.C m s → φ p ≠ 0 →
      e12F1 S θ₀ m s H' DH p = 0 := fun hφ p hpB hφp =>
    e12_F_zero_off hθ S.C hs0 hsmall (hφ.2.2 (subset_tsupport _ hφp)).1 hpB
  have hoff2 : ∀ {φ : P n → ℂ}, TestOn S.C.innerTube φ → ∀ p, p ∉ e12Bd S.C m s → φ p ≠ 0 →
      e12F2 S θ₀ m s H' DH p = 0 := fun hφ p hpB hφp =>
    e12_F_zero_off hθ S.C hs0 hsmall (hφ.2.2 (subset_tsupport _ hφp)).1 hpB
  have hF1 : ∀ᵐ p ∂volume.restrict O, e12F1 S θ₀ m s H' DH p =
      e12F1 S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH) p := by
    filter_upwards [hzH, hzD] with p h1 h2
    exact e12_F_congr h1 h2
  have hF2 : ∀ᵐ p ∂volume.restrict O, e12F2 S θ₀ m s H' DH p =
      e12F2 S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH) p := by
    filter_upwards [hzH, hzD] with p h1 h2
    exact e12_F_congr h1 h2
  obtain ⟨c2, c1, c0, hB⟩ := hstd.bform
  refine ⟨(e12M1 S.C m s O (e12Hz S.C H') (e12DHz S.C DH)).indicator
      (e12F1 S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH)),
    e12R2 S θ₀ m s (e12GX O (e12Hz S.C H') (e12DHz S.C DH) ∩
      {x | x ∈ S.C.Y₀ → x ∈ e12IX S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH)})
      (e12Hz S.C H') (e12DHz S.C DH), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1), (2) supports
  · exact e12_supp S.C (fun p (hp : p ∈ e12M1 S.C m s O _ _) => hp.1)
  · exact e12_supp S.C (fun p (hp : p ∈ e12M2 S.C m s _) => hp.1)
  -- (3), (4) L²_loc
  · exact e12_L2 S.C hsmall hBO (e12_L1_coeff S).1 (e12_L1_coeff S).2
      (e12_Th_contDiffOn S.C hreg) Sum.inl hBV hLz (fun p (hp : p ∈ e12M1 S.C m s O _ _) => hp.1) hGY
  · exact e12_L2 S.C hsmall hBO (e12_L2_coeff S).1 (e12_L2_coeff S).2
      (e12_Th_contDiffOn S.C hreg) Sum.inr hBV hLz (fun p (hp : p ∈ e12M2 S.C m s _) => hp.1) hGX
  -- (5) slices of R₁
  · exact e12_R1_slice S hs0 hsmall hreg hn0 hBO
  -- (6) slices of R₂c
  · intro x hx0
    by_cases hx : x ∈ e12GX O (e12Hz S.C H') (e12DHz S.C DH) ∩
        {x | x ∈ S.C.Y₀ → x ∈ e12IX S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH)}
    · refine (hx.2 hx0).congr (Eventually.of_forall fun y => ?_)
      by_cases hB : (x, y) ∈ e12Bd S.C m s
      · show (e12Bd S.C m s).indicator _ (x, y) = (e12M2 S.C m s _).indicator _ (x, y)
        rw [indicator_of_mem hB, indicator_of_mem (show (x, y) ∈ e12M2 S.C m s
          (e12GX O (e12Hz S.C H') (e12DHz S.C DH) ∩
            {x | x ∈ S.C.Y₀ → x ∈ e12IX S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH)}) from ⟨hB, hx⟩)]
      · show (e12Bd S.C m s).indicator _ (x, y) = (e12M2 S.C m s _).indicator _ (x, y)
        rw [indicator_of_notMem hB, indicator_of_notMem (show (x, y) ∉ e12M2 S.C m s
          (e12GX O (e12Hz S.C H') (e12DHz S.C DH) ∩
            {x | x ∈ S.C.Y₀ → x ∈ e12IX S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH)}) from fun h => hB h.1)]
    · have e : (fun y => e12R2 S θ₀ m s (e12GX O (e12Hz S.C H') (e12DHz S.C DH) ∩
          {x | x ∈ S.C.Y₀ → x ∈ e12IX S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH)})
          (e12Hz S.C H') (e12DHz S.C DH) (x, y)) = fun _ => 0 := by
        funext y
        rw [e12_R2_eq]
        exact indicator_of_notMem (show (x, y) ∉ e12M2 S.C m s
          (e12GX O (e12Hz S.C H') (e12DHz S.C DH) ∩
            {x | x ∈ S.C.Y₀ → x ∈ e12IX S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH)}) from fun h => hx ⟨h.2.1, h.2.2⟩) _
      rw [e]; exact integrable_zero _ _ _
  -- (7) identity for `A₁ᵀ`
  · intro φ hφ
    rw [(e12_ident7 S hθ hs0 hsmall hreg hext hD hL hWO hφ).2]
    exact e12_mask hBO (fun p (hp : p ∈ e12M1 S.C m s O _ _) => hp.1) hF1 hGY (hoff1 hφ)
  -- (8) identity for `A₂`
  · intro φ hφ
    rw [(e12_ident8 S hθ hs0 hsmall hreg hext hD hL hWO hφ).2,
      e12_split_B hn S hreg hB hφ, e12_mask hBO (fun p (hp : p ∈ e12M2 S.C m s _) => hp.1) hF2 hGX (hoff2 hφ)]
    unfold Setting.R2pair
    rw [e12_R2_eq]
    ring
  -- (9) pair1
  · intro y hyY φ hφ
    by_cases hy : y ∈ interior S.C.Y ∧ y ∈ e12GY O (e12Hz S.C H') (e12DHz S.C DH)
    · have e : ∫ w, (e12M1 S.C m s O (e12Hz S.C H') (e12DHz S.C DH)).indicator
            (e12F1 S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH)) (w, y) * φ w =
          ∫ w, e12F1 S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH) (w, y) * φ w := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        show _ * φ w = _ * φ w
        by_cases hB : (w, y) ∈ e12Bd S.C m s
        · rw [indicator_of_mem (show (w, y) ∈ e12M1 S.C m s O (e12Hz S.C H') (e12DHz S.C DH) from ⟨hB, hy.2⟩)]
        · rw [indicator_of_notMem (show (w, y) ∉ e12M1 S.C m s O (e12Hz S.C H') (e12DHz S.C DH) from fun h => hB h.1)]
          have h0 : e12F1 S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH) (w, y) = 0 :=
            e12_F_zero_off hθ S.C hs0 hsmall (p := (w, y)) hy.1 hB
          rw [h0]
      rw [e]
      refine (e12_pairY S hθ hs hsmall hreg hbd hstd.coeff hn0 hBO hy.2 hy.1 hφ).trans ?_
      refine mul_le_mul_right (lintegral_mono fun w => ?_) _
      exact mul_le_mul_left (e12_enorm_Hz S.C H' (w, y)) _
    · have e : ∫ w, (e12M1 S.C m s O (e12Hz S.C H') (e12DHz S.C DH)).indicator
            (e12F1 S θ₀ m s (e12Hz S.C H') (e12DHz S.C DH)) (w, y) * φ w = 0 := by
        refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
        show _ * φ w = 0
        rw [indicator_of_notMem (show (w, y) ∉ e12M1 S.C m s O (e12Hz S.C H') (e12DHz S.C DH)
          from fun h => hy ⟨h.1.1, h.2⟩)]
        simp
      rw [e]; simp
  -- (10) pair2
  · intro Φ hΦm hQ hΦ
    refine (e12_pair2 S hθ hs hsmall hreg hbd hstd.coeff hn0 hBO hDz inter_subset_left hΦm hQ
      hΦ).trans ?_
    refine mul_le_mul_right (lintegral_mono fun p => ?_) _
    exact mul_le_mul_left (e12_enorm_Hz S.C H' p) _

end LocalCalderon.Thm21.E12
