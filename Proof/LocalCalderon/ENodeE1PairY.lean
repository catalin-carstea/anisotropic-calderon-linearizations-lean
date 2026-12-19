module
public import Proof.LocalCalderon.ENodeE1Pair1
import Mathlib

/-! # E1: the bound `pair1` on a good slice

For `y ∈ Y°` whose `x`-slice of `H` is weakly differentiable, the commutator `e12F1` (the
`x`-commutator of `A₁ᵀ` with `θ`) paired with `φ ∈ C¹(annWide y)` is bounded by
`Cc ∫_{ann y} |H| (r⁻²|φ| + r⁻¹|∇φ|)`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
  LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

theorem e12_d1_le {f : E n → ℂ} {x : E n} (i : Fin n) : ‖d1 f i x‖ ≤ ‖fderiv ℝ f x‖ := by
  unfold d1
  simpa [e12_norm_axis] using (fderiv ℝ f x).le_opNorm (axis i)

theorem e12_Lt_b_bd (S : Setting n) {Kc : ℝ} (hcoef : S.CoeffBound Kc) {x : E n}
    (hx : x ∈ S.C.Ω) (k : Fin n) : ‖(Lt S.L₁).b x k‖ ≤ (2 * n + 1) * |Kc| := by
  show ‖-(∑ i, (d1 (fun z => S.L₁.a z i k) i x + d1 (fun z => S.L₁.a z k i) i x)) -
    S.L₁.b x k‖ ≤ _
  have hK : ∀ i, ‖d1 (fun z => S.L₁.a z i k) i x + d1 (fun z => S.L₁.a z k i) i x‖ ≤
      2 * |Kc| := fun i => by
    refine (norm_add_le _ _).trans ?_
    have h1 := (e12_d1_le (f := fun z => S.L₁.a z i k) (x := x) i).trans (hcoef x hx i k).2.1
    have h2 := (e12_d1_le (f := fun z => S.L₁.a z k i) (x := x) i).trans (hcoef x hx k i).2.1
    linarith [le_abs_self Kc]
  have hs : ‖∑ i, (d1 (fun z => S.L₁.a z i k) i x + d1 (fun z => S.L₁.a z k i) i x)‖ ≤
      n * (2 * |Kc|) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hK i).trans (by simp))
  have hb := (hcoef x hx k k).2.2.1
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  linarith [le_abs_self Kc]

theorem e12_pairY (S : Setting n) {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hreg : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) (e12Z S.C)) {Cj : ℕ → ℝ}
    (hbd : ∀ k : ℕ, ∀ p : P n, p.2 ∈ interior S.C.Y →
      ‖iteratedFDeriv ℝ k (S.C.cut θ₀ m s) p‖ ≤ Cj k * S.C.r m s p.2 ^ (-(k : ℝ)))
    {Kc : ℝ} (hcoef : S.CoeffBound Kc) (hn : 0 < n) {O : Opens (P n)}
    (hBO : e12Bd S.C m s ⊆ O) {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ} {y : E n}
    (hyG : y ∈ e12GY O H DH) (hy : y ∈ interior S.C.Y) {φ : E n → ℂ}
    (hφ : ContDiffOn ℝ 1 φ (S.C.annWide m s y)) :
    ‖∫ w, e12F1 S θ₀ m s H DH (w, y) * φ w‖ₑ ≤ ENNReal.ofReal (e12Cc n Kc Cj) *
      ∫⁻ w in S.C.ann m s y, ‖H (w, y)‖ₑ *
        ENNReal.ofReal ((S.C.r m s y ^ 2)⁻¹ * ‖φ w‖ + (S.C.r m s y)⁻¹ * ‖fderiv ℝ φ w‖) := by
  have hs0 : 0 < s := hs.1
  have hr : 0 < S.C.r m s y := BG.Collar_r_pos S.C hs0 y
  have hr1 : S.C.r m s y ≤ 1 := e12_r_le_one S.C hs (interior_subset hy)
  let Kw : Set (E n) := {w | (w, y) ∈ e12Bd S.C m s}
  have hKw : IsCompact Kw := by
    have hc := e12_slice_fst_compact (e12_band_compact S.C hsmall isCompact_singleton
      (singleton_subset_iff.2 (interior_subset hy))) y
    convert hc using 1
    ext w
    simp only [Kw, e12Bd, mem_setOf_eq, mem_singleton_iff, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  have hι : ContDiff ℝ ∞ (fun w : E n => (w, y)) := contDiff_id.prodMk contDiff_const
  have hιc : Continuous (fun w : E n => (w, y)) := continuous_id.prodMk continuous_const
  have hid := e12_slice_app (V := e12Vs S.C) (e12_Vs_open S.C) (e12_L1_coeff S).1
    (e12_L1_coeff S).2 (e12_Th_contDiffOn S.C hreg) Sum.inl hι
    (fun g z hg i => (e12_fd_inl hg i).symm) hn (U := e12slY O y) (H := H) (DH := DH) hyG hKw
    (fun w hw => hBO hw) (fun w hw => e12_Bd_sub_Vs S.C hs0 hsmall hw) (φ := φ)
    (fun z hz => by
      obtain ⟨c, -, hc, -⟩ := e12_cut_locConst hθ S.C hs0 hsmall (p := (z, y)) hy hz
      left
      exact ⟨(c : ℂ), by filter_upwards [hc] with q hq; simp [e12Th, hq]⟩)
    (fun z hz => by
      refine hφ.contDiffAt ?_
      have h := (hιc.tendsto z).eventually (e12_wide_nhds S.C hs0 hsmall hz)
      exact Filter.mem_of_superset h fun w hw => ⟨hw.2.1, hw.2.2⟩)
  unfold e12F1
  rw [hid]
  set r := S.C.r m s y
  have hbW := fun z (hz : z ∈ S.C.ann m s y) =>
    e12_coef_bd S.C hreg hbd (p := (z, y)) hy hr hr1 (A := fun q => (Lt S.L₁).a q.1)
      (b := fun q => (Lt S.L₁).b q.1) (δ := Sum.inl) (a₀ := |Kc|) (b₀ := (2 * n + 1) * |Kc|)
      (abs_nonneg _) (by positivity)
      (fun i k => (hcoef z (e12_Bd_props S.C hs0 hsmall (p := (z, y))
        ⟨hy, hz.1.le, hz.2.le⟩).2.1 i k).1.trans (le_abs_self _))
      (fun i => e12_Lt_b_bd S hcoef (e12_Bd_props S.C hs0 hsmall (p := (z, y))
        ⟨hy, hz.1.le, hz.2.le⟩).2.1 i)
  refine (e12_slice_est (u := fun z => H (z, y)) (φ := φ)
    (w := fun k z => e12W (fun q => (Lt S.L₁).a q.1) (e12Th S.C θ₀ m s) Sum.inl k (z, y))
    (v := fun z => e12V (fun q => (Lt S.L₁).a q.1) (fun q => (Lt S.L₁).b q.1)
      (e12Th S.C θ₀ m s) Sum.inl (z, y))
    (A := S.C.ann m s y)
    (cW := fun _ => n * (2 * |Kc| * |Cj 1|) * r⁻¹)
    (cV := fun _ => (n * (n * (|Kc| * |Cj 2|)) + n * ((2 * n + 1) * |Kc| * |Cj 1|)) * (r ^ 2)⁻¹)
    ?_ ?_).trans ?_
  · filter_upwards [e12_sphere_Y hθ S.C hs0 hsmall hreg hy] with z hz hzA
    obtain ⟨h1, h2⟩ := hz hzA
    refine ⟨fun k => ?_, ?_⟩
    · simp [e12W, h1]
    · simp [e12V, h1, h2]
  · intro z hz
    exact ⟨fun k => (hbW z hz).1 k, (hbW z hz).2⟩
  · exact e12_final_est (r := fun _ => r) (fun _ => hr) (by positivity) (by positivity)

end LocalCalderon.Thm21.E12
