module
public import Proof.LocalCalderon.ENodeE1PairY
import Mathlib

/-! # E1: the bound `pair2`

The `y`-commutator `e12F2`, masked to the band and to good `x`-slices, paired with `Φ` that is
`C¹` in the `y`-slices of `annWideP` and vanishes for `y` off a compact `Q ⊆ Y°`: integration by
parts in each `y`-slice and Tonelli.  The measurability of the envelope comes from difference
quotients (`e12_aemeas_partial`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
  LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The partial derivative in `y` of a measurable function is a.e.-measurable on a measurable
set where it exists. -/
theorem e12_aemeas_partial {Φ : P n → ℂ} (hΦ : Measurable Φ) {A : Set (P n)}
    (hA : MeasurableSet A) (hd : ∀ p ∈ A, DifferentiableAt ℝ (fun y => Φ (p.1, y)) p.2)
    (v : E n) :
    AEMeasurable (fun p : P n => fderiv ℝ (fun y => Φ (p.1, y)) p.2 v) (volume.restrict A) := by
  let t : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let f : ℕ → P n → ℂ := fun j p =>
    (t j)⁻¹ • (Φ (p.1, p.2 + t j • v) - Φ (p.1, p.2))
  refine aemeasurable_of_tendsto_metrizable_ae' (f := f) (fun j => ?_) ?_
  · have h1 : Measurable fun p : P n => Φ (p.1, p.2 + t j • v) :=
      hΦ.comp (measurable_fst.prodMk (measurable_snd.add_const _))
    exact ((h1.sub hΦ).const_smul ((t j)⁻¹ : ℝ)).aemeasurable
  · refine ae_restrict_of_forall_mem hA fun p hp => ?_
    have hl := ((hd p hp).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
    have ht : Tendsto t atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      exact Eventually.of_forall fun j => by
        simp only [t, mem_compl_iff, mem_singleton_iff]; positivity
    exact hl.comp ht

/-- The open part `{y ∈ Y°, 2r < d < 3r}` of the band. -/
def e12A2 (C : Collar n) (m : ℕ) (s : ℝ) : Set (P n) :=
  {p | p.2 ∈ interior C.Y ∧ p.1 ∈ C.ann m s p.2}

theorem e12_A2_sub_Bd (C : Collar n) {m : ℕ} {s : ℝ} : e12A2 C m s ⊆ e12Bd C m s :=
  fun _ hp => ⟨hp.1, hp.2.1.le, hp.2.2.le⟩

theorem e12_A2_open (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) : IsOpen (e12A2 C m s) := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  have hlt := hp.2.2
  have hx : p.1 ∈ C.Ω := e12_mem_Ω_of_ed_lt C (hlt.trans ENNReal.ofReal_lt_top)
  have hy : p.2 ∈ C.Ω := C.Y_sub_Ω (interior_subset hp.1)
  filter_upwards [e12_lt_ev C m s 3 hp.1 hlt,
    (e12_ofReal_r_contAt C m s 2 hp.1).eventually_lt (C.enode_ed_continuousAt hx hy) hp.2.1]
    with q h1 h2
  exact ⟨h1.1, h2, h1.2⟩

/-- One `x`-slice of `pair2`. -/
theorem e12_pairX_slice (S : Setting n) {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hreg : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) (e12Z S.C)) {Cj : ℕ → ℝ}
    (hbd : ∀ k : ℕ, ∀ p : P n, p.2 ∈ interior S.C.Y →
      ‖iteratedFDeriv ℝ k (S.C.cut θ₀ m s) p‖ ≤ Cj k * S.C.r m s p.2 ^ (-(k : ℝ)))
    {Kc : ℝ} (hcoef : S.CoeffBound Kc) (hn : 0 < n) {O : Opens (P n)}
    (hBO : e12Bd S.C m s ⊆ O) {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ} {x : E n}
    (hxG : x ∈ e12GX O H DH) {Φ : P n → ℂ} {Q : Set (E n)} (hQ : IsCompact Q)
    (hQY : Q ⊆ interior S.C.Y) (hΦQ : ∀ p : P n, Φ p ≠ 0 → p.2 ∈ Q)
    (hΦ : ContDiffOn ℝ 1 (fun y => Φ (x, y)) {y | (x, y) ∈ S.C.annWideP m s}) :
    ‖∫ y, e12F2 S θ₀ m s H DH (x, y) * Φ (x, y)‖ₑ ≤
      ∫⁻ y, (e12A2 S.C m s).indicator (fun p => ‖H p‖ₑ * ENNReal.ofReal
        (n * (2 * |Kc| * |Cj 1|) * (S.C.r m s p.2)⁻¹ *
            (∑ k, ‖fderiv ℝ (fun y => Φ (p.1, y)) p.2 (axis k)‖) +
          (n * (n * (|Kc| * |Cj 2|)) + n * ((2 * n + 1) * |Kc| * |Cj 1|)) *
            ((S.C.r m s p.2) ^ 2)⁻¹ * ‖Φ p‖)) (x, y) := by
  have hs0 : 0 < s := hs.1
  have hQc : IsClosed Q := hQ.isClosed
  let Ky : Set (E n) := {y | (x, y) ∈ {p : P n | p.2 ∈ Q ∧
    ENNReal.ofReal (2 * S.C.r m s p.2) ≤ S.C.ed p.1 p.2 ∧
      S.C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * S.C.r m s p.2)}}
  have hKy : IsCompact Ky := e12_slice_snd_compact
    (e12_band_compact S.C hsmall hQ (hQY.trans interior_subset)) x
  have hKB : ∀ y ∈ Ky, (x, y) ∈ e12Bd S.C m s := fun y hy => ⟨hQY hy.1, hy.2⟩
  have hι : ContDiff ℝ ∞ (fun y : E n => (x, y)) := contDiff_const.prodMk contDiff_id
  have hιc : Continuous (fun y : E n => (x, y)) := continuous_const.prodMk continuous_id
  have hφ0 : ∀ z ∉ Q, (fun y => Φ (x, y)) =ᶠ[𝓝 z] 0 := fun z hz => by
    filter_upwards [hQc.isOpen_compl.mem_nhds hz] with z' hz'
    by_contra h
    exact hz' (hΦQ (x, z') h)
  have hid := e12_slice_app (V := e12Vs S.C) (e12_Vs_open S.C) (e12_L2_coeff S).1
    (e12_L2_coeff S).2 (e12_Th_contDiffOn S.C hreg) Sum.inr hι
    (fun g z hg i => (e12_fd_inr hg i).symm) hn (U := e12slX O x) (H := H) (DH := DH) hxG hKy
    (fun y hy => hBO (hKB y hy)) (fun y hy => e12_Bd_sub_Vs S.C hs0 hsmall (hKB y hy))
    (φ := fun y => Φ (x, y))
    (fun z hz => by
      by_cases hzQ : z ∈ Q
      · have hzB : (x, z) ∉ e12Bd S.C m s := fun h => hz ⟨hzQ, h.2⟩
        obtain ⟨c, -, hc, -⟩ := e12_cut_locConst hθ S.C hs0 hsmall (p := (x, z)) (hQY hzQ) hzB
        left
        exact ⟨(c : ℂ), by filter_upwards [hc] with q hq; simp [e12Th, hq]⟩
      · exact Or.inr (hφ0 z hzQ))
    (fun z hz => by
      refine hΦ.contDiffAt ?_
      have h := (hιc.tendsto z).eventually (e12_wide_nhds S.C hs0 hsmall (hKB z hz))
      exact Filter.mem_of_superset h fun w hw => ⟨hw.1, hw.2.1, hw.2.2⟩)
  unfold e12F2
  rw [hid]
  have hbW := fun y (hy : (x, y) ∈ e12A2 S.C m s) =>
    e12_coef_bd S.C hreg hbd (p := (x, y)) hy.1 (BG.Collar_r_pos S.C hs0 y)
      (e12_r_le_one S.C hs (interior_subset hy.1)) (A := fun q => S.L₂.a q.2)
      (b := fun q => S.L₂.b q.2) (δ := Sum.inr) (a₀ := |Kc|) (b₀ := (2 * n + 1) * |Kc|)
      (abs_nonneg _) (by positivity)
      (fun i k => (hcoef y (S.C.Y_sub_Ω (interior_subset hy.1)) i k).2.2.2.1.trans
        (le_abs_self _))
      (fun i => by
        have h1 := (hcoef y (S.C.Y_sub_Ω (interior_subset hy.1)) i i).2.2.2.2.2
        have h2 : |Kc| ≤ (2 * n + 1) * |Kc| := by
          have : (1 : ℝ) ≤ 2 * n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          nlinarith [abs_nonneg Kc]
        exact h1.trans ((le_abs_self _).trans h2))
  refine (e12_slice_est (u := fun y => H (x, y)) (φ := fun y => Φ (x, y))
    (w := fun k y => e12W (fun q => S.L₂.a q.2) (e12Th S.C θ₀ m s) Sum.inr k (x, y))
    (v := fun y => e12V (fun q => S.L₂.a q.2) (fun q => S.L₂.b q.2)
      (e12Th S.C θ₀ m s) Sum.inr (x, y))
    (A := {y | (x, y) ∈ e12A2 S.C m s})
    (cW := fun y => n * (2 * |Kc| * |Cj 1|) * (S.C.r m s y)⁻¹)
    (cV := fun y => (n * (n * (|Kc| * |Cj 2|)) + n * ((2 * n + 1) * |Kc| * |Cj 1|)) *
      ((S.C.r m s y) ^ 2)⁻¹)
    ?_ ?_).trans (le_of_eq rfl)
  · filter_upwards [e12_sphere_X hθ S.C hs0 hsmall hreg x] with z hz hzA
    by_cases hzY : z ∈ interior S.C.Y
    · obtain ⟨h1, h2⟩ := hz hzY fun h => hzA ⟨hzY, h⟩
      refine ⟨fun k => ?_, ?_⟩
      · simp [e12W, h1]
      · simp [e12V, h1, h2]
    · have hzQ : z ∉ Q := fun h => hzY (hQY h)
      have h0 := hφ0 z hzQ
      refine ⟨fun k => ?_, ?_⟩
      · rw [h0.fderiv_eq]; simp
      · rw [show Φ (x, z) = 0 from h0.self_of_nhds]; simp
  · intro z hz
    exact ⟨fun k => (hbW z hz).1 k, (hbW z hz).2⟩

end LocalCalderon.Thm21.E12
