module
public import Proof.LocalCalderon.ENodeE1SliceIBP
import Mathlib

/-! # E1: the slice integration by parts applied to the commutator `e12F`

Along an affine slice `ι` (`w ↦ (w, y)` or `y ↦ (x, y)`) whose partial derivatives are the
`δ`-derivatives, the commutator error paired with `φ` becomes `∫ (∑ Wₖ ∂ₖφ - V φ) H`
(`e12_slice_app`).  Also: compact slices, and the wide annuli are neighbourhoods of the band. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
  LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

theorem e12_slice_app {V : Set (P n)} (hV : IsOpen V) {A : P n → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i k, ContDiffOn ℝ ∞ (fun p => A p i k) V) {b : P n → Fin n → ℂ}
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun p => b p i) V) {Θ : P n → ℂ} (hΘ : ContDiffOn ℝ ∞ Θ V)
    (δ : Fin n → Fin n ⊕ Fin n) {ι : E n → P n} (hι : ContDiff ℝ ∞ ι)
    (hfd : ∀ (g : P n → ℂ) (z : E n), DifferentiableAt ℝ g (ι z) → ∀ i,
      fderiv ℝ (fun z' => g (ι z')) z (axis i) = pd g (δ i) (ι z))
    (hn : 0 < n) {U : Opens (E n)} {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ}
    (hw : ∀ k, TauCeti.HasWeakLineDerivOn volume U (fun z => H (ι z))
      (fun z => DH (ι z) (dirv (δ k))) (axis k))
    {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U) (hKV : MapsTo ι K V) {φ : E n → ℂ}
    (hoff : ∀ z ∉ K, (∃ c : ℂ, Θ =ᶠ[𝓝 (ι z)] fun _ => c) ∨ φ =ᶠ[𝓝 z] 0)
    (hφ : ∀ z ∈ K, ContDiffAt ℝ 1 φ z) :
    ∫ z, e12F A b δ Θ H DH (ι z) * φ z =
      ∫ z, (∑ k, e12W A Θ δ k (ι z) * fderiv ℝ φ z (axis k) - e12V A b Θ δ (ι z) * φ z) *
        H (ι z) := by
  have hu : LocallyIntegrableOn (fun z => H (ι z)) U :=
    (TauCeti.hasWeakLineDerivOn_iff_testFunction.1 (hw ⟨0, hn⟩)).2.1
  obtain ⟨h1, h2, h3⟩ := e12_coeff_cont hV hA hb hΘ δ
  have hιc : Continuous ι := hι.continuous
  have hWC : ∀ k, ContDiffOn ℝ ∞ (e12W A Θ δ k) V := fun k => e12_W_contDiffOn hV hA hΘ δ k
  have hWat : ∀ k, ∀ z ∈ K, ContDiffAt ℝ 1 (fun z => e12W A Θ δ k (ι z)) z := fun k z hz =>
    (((hWC k).contDiffAt (hV.mem_nhds (hKV hz))).of_le (by simp)).comp z
      (hι.contDiffAt.of_le (by simp))
  have hWd : ∀ k, ∀ z ∈ K, DifferentiableAt ℝ (e12W A Θ δ k) (ι z) := fun k z hz =>
    ((hWC k).contDiffAt (hV.mem_nhds (hKV hz))).differentiableAt (by simp)
  have key := e12_slice_ibp (U := U) (u := fun z => H (ι z))
    (u' := fun k z => DH (ι z) (dirv (δ k))) hu hw hK hKU
    (w := fun k z => e12W A Θ δ k (ι z)) (dw := fun k z => pd (e12W A Θ δ k) (δ k) (ι z))
    (v := fun z => e12V A b Θ δ (ι z)) (φ := φ)
    (fun k z hz => by
      rcases hoff z hz with ⟨c, hc⟩ | hφ0
      · have h := (hιc.tendsto z).eventually (e12_W_ev_zero (A := A) hc δ k)
        filter_upwards [h] with z' hz'
        simp only [Pi.zero_apply] at hz'
        simp [hz']
      · filter_upwards [hφ0] with z' hz'
        simp only [Pi.zero_apply] at hz'
        simp [hz'])
    (fun k z hz => by
      rcases hoff z hz with ⟨c, hc⟩ | hφ0
      · rw [e12_pd_zero_of_ev (e12_W_ev_zero (A := A) hc δ k) (δ k)]; simp
      · rw [show φ z = 0 from hφ0.self_of_nhds]; simp)
    (fun k z hz => by
      rcases hoff z hz with ⟨c, hc⟩ | hφ0
      · rw [show e12W A Θ δ k (ι z) = 0 from (e12_W_ev_zero (A := A) hc δ k).self_of_nhds]
        simp
      · rw [hφ0.fderiv_eq]; simp)
    (fun z hz => by
      rcases hoff z hz with ⟨c, hc⟩ | hφ0
      · rw [show e12V A b Θ δ (ι z) = 0 from (e12_V_ev_zero (A := A) (b := b) hc δ).self_of_nhds]
        simp
      · rw [show φ z = 0 from hφ0.self_of_nhds]; simp)
    hWat
    (fun k z hz => hfd _ z (hWd k z hz) k)
    (fun k => (h2 k).comp hιc.continuousOn hKV) (h3.comp hιc.continuousOn hKV) hφ
  exact key

/-- A compact set meets a horizontal line in a compact set. -/
theorem e12_slice_fst_compact {Kp : Set (P n)} (hK : IsCompact Kp) (y : E n) :
    IsCompact {w : E n | (w, y) ∈ Kp} := by
  have h : {w : E n | (w, y) ∈ Kp} = Prod.fst '' (Kp ∩ {p | p.2 = y}) := by
    ext w
    constructor
    · intro hw; exact ⟨(w, y), ⟨hw, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpy⟩, rfl⟩
      have : p = (p.1, y) := Prod.ext rfl hpy
      rw [this] at hp; exact hp
  rw [h]
  exact (hK.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

/-- A compact set meets a vertical line in a compact set. -/
theorem e12_slice_snd_compact {Kp : Set (P n)} (hK : IsCompact Kp) (x : E n) :
    IsCompact {y : E n | (x, y) ∈ Kp} := by
  have h : {y : E n | (x, y) ∈ Kp} = Prod.snd '' (Kp ∩ {p | p.1 = x}) := by
    ext y
    constructor
    · intro hy; exact ⟨(x, y), ⟨hy, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpx⟩, rfl⟩
      have : p = (x, p.2) := Prod.ext hpx rfl
      rw [this] at hp; exact hp
  rw [h]
  exact (hK.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

/-- The open set `{q ∈ Z : r < d(q) < 4r}` is a neighbourhood of every band point. -/
theorem e12_wide_nhds (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) {p : P n} (hp : p ∈ e12Bd C m s) :
    ∀ᶠ q in 𝓝 p, q.2 ∈ interior C.Y ∧ ENNReal.ofReal (C.r m s q.2) < C.ed q.1 q.2 ∧
      C.ed q.1 q.2 < ENNReal.ofReal (4 * C.r m s q.2) := by
  have hr := BG.Collar_r_pos C (m := m) hs p.2
  obtain ⟨-, hx, hy, -, -⟩ := e12_Bd_props C hs hsmall hp
  have hcont := C.enode_ed_continuousAt hx hy
  have hlt : C.ed p.1 p.2 < ENNReal.ofReal (4 * C.r m s p.2) :=
    hp.2.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  have hgt : ENNReal.ofReal (1 * C.r m s p.2) < C.ed p.1 p.2 :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)) hp.2.1
  filter_upwards [e12_lt_ev C m s 4 hp.1 hlt,
    (e12_ofReal_r_contAt C m s 1 hp.1).eventually_lt hcont hgt] with q h1 h2
  exact ⟨h1.1, by simpa using h2, h1.2⟩

end LocalCalderon.Thm21.E12
