module

public import Proof.LocalCalderon.Geometry
public import Proof.LocalCalderon.RellichChart
public import Proof.LocalCalderon.TransportGhost
public import Proof.LocalCalderon.WeakGreenLp
public import Proof.LocalCalderon.GlobalG6Coeff
public import Proof.LocalCalderon.GlobalG6W1p
public import TauCeti.Analysis.Sobolev.W1p.HyperplaneReflection
public import TauCeti.Analysis.Sobolev.W1p.Localization
public import TauCeti.Analysis.Sobolev.W1p.Density
import Mathlib

/-! Zero face trace gives `W^{1,2}_0` membership of cut-offs on half-balls: the zero extension
across the face lies in `W^{1,2}(ℝⁿ) = W^{1,2}_0(ℝⁿ)`, its odd reflection lies in
`W^{1,2}_0` of the half-space, and localization gives `W^{1,2}_0` of the half-ball. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G6
open Set MeasureTheory Filter TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

local notation "J" => 𝓡∂ n

/-- The open half-space `{0 < y 0}` as an open set. -/
def Hn (n : ℕ) [NeZero n] : Opens (E n) := ⟨{y | 0 < y 0}, isOpen_pos⟩

theorem mem_Hn_iff (x : E n) : x ∈ Hn n ↔ 0 < inner ℝ x (axis (0 : Fin n)) := by
  change 0 < x 0 ↔ _
  rw [axis, EuclideanSpace.inner_single_right]
  simp

theorem axis_ne_zero (i : Fin n) : (axis i : E n) ≠ 0 := by
  intro h
  have := congrArg (fun v : E n => v i) h
  simp [axis] at this

theorem ae_ne_face : ∀ᵐ x ∂(volume : Measure (E n)), x 0 ≠ 0 := by
  rw [ae_iff]
  simpa using volume_face_eq_zero (n := n)

/-- The real cut-off zero extension. -/
def zR (ψ u : E n → ℝ) : E n → ℝ := (tsupport ψ ∩ hs n).indicator (fun y => ψ y * u y)

/-- Its candidate weak partials. -/
def zRD (ψ u du : E n → ℝ) (i : Fin n) : E n → ℝ :=
  (tsupport ψ ∩ hs n).indicator (fun y => ψ y * du y + fderiv ℝ ψ y (axis i) * u y)

theorem zR_eq_re (ψ u : E n → ℝ) (y : E n) :
    zR ψ u y = (zext ψ (fun y => (u y : ℂ)) y).re := by
  by_cases hy : y ∈ tsupport ψ ∩ hs n
  · simp [zR, zext, indicator_of_mem hy]
  · simp [zR, zext, indicator_of_notMem hy]

theorem zRD_eq_re (ψ u du : E n → ℝ) (i : Fin n) (y : E n) :
    zRD ψ u du i y = (zextD ψ (fun y => (u y : ℂ)) (fun y => (du y : ℂ)) i y).re := by
  by_cases hy : y ∈ tsupport ψ ∩ hs n
  · simp [zRD, zextD, indicator_of_mem hy]
  · simp [zRD, zextD, indicator_of_notMem hy]

theorem localL2_ofReal {D : Set (E n)} {f : E n → ℝ} (hf : LocalL2 D f) :
    LocalL2 D (fun y => (f y : ℂ)) := fun K hK hKc =>
  Complex.ofRealCLM.comp_memLp' (hf K hK hKc)

variable {O : Set (E n)} {u : E n → ℝ} {d : Fin n → E n → ℝ}

theorem zeroExtData_ofReal (hO : IsOpen O) (hu : LocalL2 (O ∩ range J) u)
    (hd : ∀ i, WeakPartial (O ∩ range J) i u (d i)) (hb : ByParts (O ∩ range J) 0 u (d 0))
    {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O) :
    ZeroExtData O ψ (fun y => (u y : ℂ)) (fun i y => (d i y : ℂ)) := by
  have hK : tsupport ψ ∩ hs n ⊆ O ∩ range J := by
    rw [← hs_eq_range_J]; exact inter_subset_inter_left _ hψO
  have hKc : IsCompact (tsupport ψ ∩ hs n) := hψc.isCompact.inter_right isClosed_hs
  refine ⟨hO, hψ, hψc, hψO, localL2_ofReal hu _ hK hKc,
    fun i => localL2_ofReal (hd i).1 _ hK hKc, fun i => ?_, ?_⟩
  · rw [hs_eq_range_J]
    exact (hd i).2.clm_comp Complex.ofRealCLM
  · intro ϑ hϑ hϑc hϑs
    rw [hs_eq_range_J] at hϑs ⊢
    have := hb ϑ hϑ hϑc hϑs
    simp only [partialD, smul_eq_mul] at this
    have e1 : ∫ y in O ∩ range J, fderiv ℝ ϑ y (axis 0) • (u y : ℂ) =
        ((∫ y in O ∩ range J, fderiv ℝ ϑ y (axis 0) * u y : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; simp [Complex.real_smul]
    have e2 : ∫ y in O ∩ range J, ϑ y • (d 0 y : ℂ) =
        ((∫ y in O ∩ range J, ϑ y * d 0 y : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; simp [Complex.real_smul]
    rw [e1, e2, this]
    simp

theorem memLp_zR (hu : LocalL2 (O ∩ range J) u) {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O) : MemLp (zR ψ u) 2 volume := by
  have hK : tsupport ψ ∩ hs n ⊆ O ∩ range J := by
    rw [← hs_eq_range_J]; exact inter_subset_inter_left _ hψO
  have hKc : IsCompact (tsupport ψ ∩ hs n) := hψc.isCompact.inter_right isClosed_hs
  unfold zR
  rw [memLp_indicator_iff_restrict hKc.measurableSet.nullMeasurableSet]
  have := LocalL2.smul_continuousOn (c := ψ) hψ.continuous.continuousOn hu _ hK hKc
  simpa [smul_eq_mul] using this

theorem memLp_zRD (hu : LocalL2 (O ∩ range J) u) {du : E n → ℝ} (hdu : LocalL2 (O ∩ range J) du)
    {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O) (i : Fin n) :
    MemLp (zRD ψ u du i) 2 volume := by
  have hK : tsupport ψ ∩ hs n ⊆ O ∩ range J := by
    rw [← hs_eq_range_J]; exact inter_subset_inter_left _ hψO
  have hKc : IsCompact (tsupport ψ ∩ hs n) := hψc.isCompact.inter_right isClosed_hs
  unfold zRD
  rw [memLp_indicator_iff_restrict hKc.measurableSet.nullMeasurableSet]
  have h1 := LocalL2.smul_continuousOn (c := ψ) hψ.continuous.continuousOn hdu _ hK hKc
  have h2 := LocalL2.smul_continuousOn (c := fun y => fderiv ℝ ψ y (axis i))
    (ZeroExtData.continuous_fderiv_apply hψ _).continuousOn hu _ hK hKc
  have h1' : MemLp (fun y => ψ y * du y) 2 (volume.restrict (tsupport ψ ∩ hs n)) := by
    simpa [smul_eq_mul] using h1
  have h2' : MemLp (fun y => fderiv ℝ ψ y (axis i) * u y) 2
      (volume.restrict (tsupport ψ ∩ hs n)) := by
    simpa [smul_eq_mul] using h2
  exact h1'.add h2'

theorem hasWeakLineDerivOn_zR (hO : IsOpen O) (hu : LocalL2 (O ∩ range J) u)
    (hd : ∀ i, WeakPartial (O ∩ range J) i u (d i)) (hb : ByParts (O ∩ range J) 0 u (d 0))
    {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O)
    (i : Fin n) :
    TauCeti.HasWeakLineDerivOn volume (⊤ : Opens (E n)) (zR ψ u) (zRD ψ u (d i) i) (axis i) := by
  have h := ((zeroExtData_ofReal hO hu hd hb hψ hψc hψO).hasWeakLineDerivOn_zext i).clm_comp
    Complex.reCLM
  have e1 : (fun x => Complex.reCLM (zext ψ (fun y => (u y : ℂ)) x)) = zR ψ u := by
    funext x; rw [zR_eq_re]; rfl
  have e2 : (fun x => Complex.reCLM (zextD ψ (fun y => (u y : ℂ)) (fun y => (d i y : ℂ)) i x)) =
      zRD ψ u (d i) i := by
    funext x; rw [zRD_eq_re]; rfl
  rw [e1, e2] at h
  exact h

open TauCeti in
/-- **`W^{1,2}_0` of cut-offs on a half-ball.** If `u` has zero face trace on `O ∩ range J`
and `uW ∈ W^{1,2}(B ∩ {0 < y 0})` represents it, then `ψ uW ∈ W^{1,2}_0(B ∩ {0 < y 0})` for every
test function `ψ` supported in `B ⊆ O`. -/
theorem exists_w1p0_mul (hO : IsOpen O) (hu : LocalL2 (O ∩ range J) u)
    (hd : ∀ i, WeakPartial (O ∩ range J) i u (d i)) (hb : ByParts (O ∩ range J) 0 u (d 0))
    {B : Opens (E n)} (hBO : (B : Set (E n)) ⊆ O) {uW : W1p volume (B ⊓ Hn n) 2}
    (huW : W1p.value uW =ᵐ[volume.restrict (B ⊓ Hn n : Opens (E n))] u)
    {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψB : tsupport ψ ⊆ B) :
    ∃ v : W1p0 volume (B ⊓ Hn n) 2,
      W1p.value (v : W1p volume (B ⊓ Hn n) 2) =ᵐ[volume.restrict (B ⊓ Hn n : Opens (E n))]
        fun x => ψ x * W1p.value uW x := by
  have hψO : tsupport ψ ⊆ O := hψB.trans hBO
  have hrt : volume.restrict ((⊤ : Opens (E n)) : Set (E n)) = volume := by
    simp
  obtain ⟨wW, hw1, -⟩ := exists_w1p_of_partials (Ω := ⊤) (u := zR ψ u)
    (d := fun i => zRD ψ u (d i) i)
    (by rw [hrt]; exact memLp_zR hu hψ hψc hψO)
    (fun i => by rw [hrt]; exact memLp_zRD hu (hd i).1 hψ hψc hψO i)
    (fun i => hasWeakLineDerivOn_zR hO hu hd hb hψ hψc hψO i)
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hwmem : wW ∈ w1p0Submodule volume ⊤ 2 := by
    rw [w1p0Submodule_top_eq_top hp]; trivial
  have hH := mem_Hn_iff (n := n)
  have hU : MapsTo (hyperplaneReflection (axis 0 : E n) 0) ((⊤ : Opens (E n)) : Set (E n))
      ((⊤ : Opens (E n)) : Set (E n)) := fun _ _ => by simp
  set R := W1p.restrictL (inf_le_left : (⊤ : Opens (E n)) ⊓ Hn n ≤ ⊤)
    (wW - W1p.compHyperplaneReflectionL hp (axis 0) 0 hU wW) with hR
  have hRmem : R ∈ w1p0Submodule volume (⊤ ⊓ Hn n) 2 :=
    W1p.restrictL_sub_compHyperplaneReflectionL_mem_w1p0Submodule hp hH hU hwmem
  have hw0 : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens (E n)) : Set (E n))),
      x ∉ Hn n → W1p.value wW x = 0 := by
    filter_upwards [hw1, ae_restrict_of_ae ae_ne_face] with x hx hx0 hxH
    rw [hx]
    simp only [zR]
    apply indicator_of_notMem
    intro hm
    exact hxH (lt_of_le_of_ne hm.2 (Ne.symm hx0))
  have hRv : W1p.value R =ᵐ[volume.restrict ((⊤ ⊓ Hn n : Opens (E n)) : Set (E n))] zR ψ u := by
    have h1 := W1p.value_restrictL_ae (inf_le_left : (⊤ : Opens (E n)) ⊓ Hn n ≤ ⊤)
      (wW - W1p.compHyperplaneReflectionL hp (axis 0) 0 hU wW)
    have h2 := W1p.value_sub_compHyperplaneReflectionL_ae hp (axis_ne_zero 0) hH hU hw0
    have h3 : W1p.value wW =ᵐ[volume.restrict ((⊤ ⊓ Hn n : Opens (E n)) : Set (E n))] zR ψ u :=
      ae_restrict_of_ae_restrict_of_subset (by simp) hw1
    exact h1.trans (h2.trans h3)
  have hle : B ⊓ Hn n ≤ ⊤ ⊓ Hn n := inf_le_inf_right _ le_top
  set w := W1p.restrictL hle R with hw
  have hwv : W1p.value w =ᵐ[volume.restrict ((B ⊓ Hn n : Opens (E n)) : Set (E n))] zR ψ u :=
    (W1p.value_restrictL_ae hle R).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle) hRv)
  have hwmem' : w ∈ w1p0Submodule volume (B ⊓ Hn n) 2 := by
    refine W1p.mem_w1p0Submodule_of_inter_eq_of_isCompact (U := B) (Ω := ⊤ ⊓ Hn n)
      (K := tsupport ψ) ?_ hψc.isCompact hψB hRmem ?_ ?_
    · ext x
      simp only [mem_inter_iff, SetLike.mem_coe, Opens.mem_inf, Opens.mem_top, true_and]
      tauto
    · filter_upwards [hRv] with x hx hxK
      rw [hx]
      exact indicator_of_notMem (fun (h : x ∈ tsupport ψ ∩ hs n) => hxK h.1) _
    · filter_upwards [W1p.value_restrictL_ae hle R,
        ae_restrict_mem (B ⊓ Hn n).isOpen.measurableSet] with x hx hxm
      rw [hx, indicator_of_mem (SetLike.coe_subset_coe.2 hle hxm)]
  refine ⟨⟨w, hwmem'⟩, ?_⟩
  filter_upwards [hwv, huW, ae_restrict_mem (B ⊓ Hn n).isOpen.measurableSet] with x hx hux hxm
  show W1p.value w x = _
  rw [hx, hux]
  simp only [zR]
  have hx0 : 0 < x 0 := (Opens.mem_inf.1 hxm).2
  by_cases hψx : x ∈ tsupport ψ
  · rw [indicator_of_mem (show x ∈ tsupport ψ ∩ hs n from ⟨hψx, le_of_lt hx0⟩)]
  · rw [indicator_of_notMem (fun (h : x ∈ tsupport ψ ∩ hs n) => hψx h.1), image_eq_zero_of_notMem_tsupport hψx, zero_mul]

end LocalCalderon.G6
