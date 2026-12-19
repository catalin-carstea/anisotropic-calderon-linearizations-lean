module
public import Proof.LocalCalderon.ENodeE1Core
public import Proof.LocalCalderon.ENodeE1Level
import Mathlib

/-! # E1: slice derivatives and the spheres `d = 2r`, `d = 3r`

Partial derivatives along `x` (resp. `y`) are derivatives of the slices (`e12_fd_inl`,
`e12_fd_inr`).  On a slice, almost every point off the open annulus has vanishing first and
second derivatives of the cutoff (`e12_sphere_Y`, `e12_sphere_X`): off the band the cutoff is
locally constant, and on the spheres it takes the values `0`, `1`, where the derivatives vanish
almost everywhere (`e12_level2`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
  LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

theorem e12_fd_inl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : P n → F}
    {w y : E n} (hg : DifferentiableAt ℝ g (w, y)) (i : Fin n) :
    fderiv ℝ g (w, y) (dirv (Sum.inl i)) = fderiv ℝ (fun w' => g (w', y)) w (axis i) := by
  have h := hg.hasFDerivAt.comp w (hasFDerivAt_prodMk_left (𝕜 := ℝ) w y)
  rw [show (fun w' => g (w', y)) = g ∘ fun w' => (w', y) from rfl, h.fderiv]
  simp [dirv]

theorem e12_fd_inr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : P n → F}
    {x y : E n} (hg : DifferentiableAt ℝ g (x, y)) (i : Fin n) :
    fderiv ℝ g (x, y) (dirv (Sum.inr i)) = fderiv ℝ (fun y' => g (x, y')) y (axis i) := by
  have h := hg.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  rw [show (fun y' => g (x, y')) = g ∘ fun y' => (x, y') from rfl, h.fderiv]
  simp [dirv]

theorem e12_pd_ofReal {g : P n → ℝ} {p : P n} (hg : DifferentiableAt ℝ g p)
    (s : Fin n ⊕ Fin n) : pd (fun q => ((g q : ℝ) : ℂ)) s p = ((fderiv ℝ g p (dirv s) : ℝ) : ℂ) := by
  unfold pd
  have h := (Complex.ofRealCLM.hasFDerivAt (x := g p)).comp p hg.hasFDerivAt
  rw [show (fun q => ((g q : ℝ) : ℂ)) = Complex.ofRealCLM ∘ g from rfl, h.fderiv]
  simp

/-- On the level sets `{0, 1}` of a smooth function, its first derivatives and the derivatives
of its partial derivatives vanish almost everywhere. -/
theorem e12_level2 {U : Set (E n)} (hU : IsOpen U) {f : E n → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ᵐ z, z ∈ U → (f z = 0 ∨ f z = 1) →
      fderiv ℝ f z = 0 ∧ ∀ k, fderiv ℝ (fun z' => fderiv ℝ f z' (axis k)) z = 0 := by
  have h1 := e12_ae_fderiv_eq_zero (volume : Measure (E n)) hU hf.continuousOn
    (S := {0, 1}) ((countable_singleton 1).insert 0)
  have hg : ∀ k, ContinuousOn (fun z' => fderiv ℝ f z' (axis k)) U := fun k =>
    (hf.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have h2 := fun k => e12_ae_fderiv_eq_zero (volume : Measure (E n)) hU (hg k)
    (S := {0}) (countable_singleton 0)
  filter_upwards [h1, ae_all_iff.2 h2] with z hz1 hz2 hzU hval
  have hd := hz1 hzU (by rcases hval with h | h <;> simp [h])
  exact ⟨hd, fun k => hz2 k hzU (by simp [hd])⟩

/-- Generic form along an embedded slice `ι` with directions `δ`. -/
theorem e12_sphere_gen {U : Set (E n)} (hU : IsOpen U) {ι : E n → P n} (hι : ContDiff ℝ ∞ ι)
    {Z : Set (P n)} (hZ : IsOpen Z) (hUZ : MapsTo ι U Z) {c : P n → ℝ}
    (hc : ContDiffOn ℝ ∞ c Z) {δ : Fin n → Fin n ⊕ Fin n}
    (hrel : ∀ (g : P n → ℝ) (z : E n), DifferentiableAt ℝ g (ι z) → ∀ i,
      fderiv ℝ g (ι z) (dirv (δ i)) = fderiv ℝ (g ∘ ι) z (axis i)) :
    ∀ᵐ z, z ∈ U → (c (ι z) = 0 ∨ c (ι z) = 1) →
      (∀ i, pd (fun q => ((c q : ℝ) : ℂ)) (δ i) (ι z) = 0) ∧
        ∀ i k, pd (pd (fun q => ((c q : ℝ) : ℂ)) (δ k)) (δ i) (ι z) = 0 := by
  have hf : ContDiffOn ℝ ∞ (c ∘ ι) U := hc.comp hι.contDiffOn hUZ
  have hcA : ∀ q ∈ Z, ContDiffAt ℝ ∞ c q := fun q hq => hc.contDiffAt (hZ.mem_nhds hq)
  have hcD : ∀ q ∈ Z, DifferentiableAt ℝ c q := fun q hq =>
    (hcA q hq).differentiableAt (by simp)
  filter_upwards [e12_level2 hU hf] with z hz hzU hval
  obtain ⟨h1, h2⟩ := hz hzU hval
  have hzZ := hUZ hzU
  refine ⟨fun i => ?_, fun i k => ?_⟩
  · rw [e12_pd_ofReal (hcD _ hzZ), hrel c z (hcD _ hzZ), h1]; simp
  · let g : P n → ℝ := fun q => fderiv ℝ c q (dirv (δ k))
    have hev : pd (fun q => ((c q : ℝ) : ℂ)) (δ k) =ᶠ[𝓝 (ι z)] fun q => ((g q : ℝ) : ℂ) := by
      filter_upwards [hZ.mem_nhds hzZ] with q hq
      exact e12_pd_ofReal (hcD q hq) _
    have hgD : DifferentiableAt ℝ g (ι z) :=
      (((hcA _ hzZ).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const _)
    rw [e12_pd_congr hev, e12_pd_ofReal hgD, hrel g z hgD]
    have hev2 : g ∘ ι =ᶠ[𝓝 z] fun z' => fderiv ℝ (c ∘ ι) z' (axis k) := by
      filter_upwards [hU.mem_nhds hzU] with z' hz'
      exact hrel c z' (hcD _ (hUZ hz')) k
    rw [hev2.fderiv_eq, h2 k]; simp

/-- Off the open annulus, in an `x`-slice with centre `y ∈ Y°`, the first and second
`x`-derivatives of the cutoff vanish almost everywhere. -/
theorem e12_sphere_Y {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) (C : Collar n) {m : ℕ} {s : ℝ}
    (hs : 0 < s) (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R)
    (hreg : ContDiffOn ℝ ∞ (C.cut θ₀ m s) (e12Z C)) {y : E n} (hy : y ∈ interior C.Y) :
    ∀ᵐ w, w ∉ C.ann m s y →
      (∀ i, pd (e12Th C θ₀ m s) (Sum.inl i) (w, y) = 0) ∧
        ∀ i k, pd (pd (e12Th C θ₀ m s) (Sum.inl k)) (Sum.inl i) (w, y) = 0 := by
  have hgen := e12_sphere_gen (U := univ) isOpen_univ (ι := fun w : E n => (w, y))
    (contDiff_id.prodMk contDiff_const) (e12_Z_open C) (fun _ _ => hy) hreg (δ := Sum.inl)
    (fun g w hg i => e12_fd_inl hg i)
  filter_upwards [hgen] with w hw hwann
  by_cases hB : (w, y) ∈ e12Bd C m s
  · exact hw trivial (e12_cut_sphere hθ C hs hB hwann)
  · obtain ⟨c, -, hc, -⟩ := e12_cut_locConst hθ C hs hsmall (p := (w, y)) hy hB
    have hΘ : e12Th C θ₀ m s =ᶠ[𝓝 (w, y)] fun _ => (c : ℂ) := by
      filter_upwards [hc] with q hq; simp [e12Th, hq]
    exact ⟨fun i => (e12_pd_eventually_zero hΘ _).self_of_nhds, fun i k =>
      (e12_pd_eventually_zero (e12_pd_eventually_zero hΘ (Sum.inl k)) (Sum.inl i)).self_of_nhds⟩

/-- The same in a `y`-slice. -/
theorem e12_sphere_X {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) (C : Collar n) {m : ℕ} {s : ℝ}
    (hs : 0 < s) (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R)
    (hreg : ContDiffOn ℝ ∞ (C.cut θ₀ m s) (e12Z C)) (x : E n) :
    ∀ᵐ y, y ∈ interior C.Y → x ∉ C.ann m s y →
      (∀ i, pd (e12Th C θ₀ m s) (Sum.inr i) (x, y) = 0) ∧
        ∀ i k, pd (pd (e12Th C θ₀ m s) (Sum.inr k)) (Sum.inr i) (x, y) = 0 := by
  have hgen := e12_sphere_gen (U := interior C.Y) isOpen_interior (ι := fun y : E n => (x, y))
    (contDiff_const.prodMk contDiff_id) (e12_Z_open C) (fun _ hy => hy) hreg (δ := Sum.inr)
    (fun g y hg i => e12_fd_inr hg i)
  filter_upwards [hgen] with y hw hy hwann
  by_cases hB : (x, y) ∈ e12Bd C m s
  · exact hw hy (e12_cut_sphere hθ C hs hB hwann)
  · obtain ⟨c, -, hc, -⟩ := e12_cut_locConst hθ C hs hsmall (p := (x, y)) hy hB
    have hΘ : e12Th C θ₀ m s =ᶠ[𝓝 (x, y)] fun _ => (c : ℂ) := by
      filter_upwards [hc] with q hq; simp [e12Th, hq]
    exact ⟨fun i => (e12_pd_eventually_zero hΘ _).self_of_nhds, fun i k =>
      (e12_pd_eventually_zero (e12_pd_eventually_zero hΘ (Sum.inr k)) (Sum.inr i)).self_of_nhds⟩

end LocalCalderon.Thm21.E12
