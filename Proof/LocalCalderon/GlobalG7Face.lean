module

public import Proof.LocalCalderon.GlobalG7Core
public import TauCeti.Analysis.Sobolev.W1p.Morrey
import Mathlib
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! **G7, the face values.** If a solution with zero face trace agrees near a face point with a
function continuous up to the face, that function vanishes on the face: the zero extension of a
cut-off of the solution lies in `W^{1,p}(ℝⁿ)` for `p = n + 1`, so by Morrey's theorem it has a
continuous representative, which is `0` below the face and equals the function above it.
Also: the weak partials of a solution agreeing with a smooth function are its classical partials
almost everywhere. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G7
open Set MeasureTheory Filter TopologicalSpace _root_.Metric LocalCalderon.G6 TauCeti
open scoped ContDiff Manifold Topology ENNReal NNReal

variable {n : ℕ} [NeZero n]

local notation "J" => 𝓡∂ n

-- Adapted from Proof/LocalCalderon/GlobalG6W1p.lean (this project), for a general exponent.
theorem memLp_vecOf_p {p : ℝ≥0∞} {μ : Measure (E n)} {d : Fin n → E n → ℝ}
    (hd : ∀ i, MemLp (d i) p μ) : MemLp (vecOf d) p μ := by
  have : vecOf d = fun x => ∑ j, d j x • axis j := rfl
  rw [this]
  refine memLp_finsetSum _ fun j _ => ?_
  have := (ContinuousLinearMap.toSpanSingleton ℝ (axis j)).comp_memLp' (hd j)
  simpa [Function.comp_def] using this

-- Adapted from Proof/LocalCalderon/GlobalG6W1p.lean (this project), for a general exponent.
/-- A `W^{1,p}` element from weak coordinate partials. -/
theorem exists_w1p_of_partials_p {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens (E n)} {u : E n → ℝ}
    {d : Fin n → E n → ℝ}
    (hu : MemLp u p (volume.restrict Ω)) (hd : ∀ i, MemLp (d i) p (volume.restrict Ω))
    (hw : ∀ i, HasWeakLineDerivOn volume Ω u (d i) (axis i)) :
    ∃ v : W1p volume Ω p, W1p.value v =ᵐ[volume.restrict Ω] u := by
  set D : E n → E n →L[ℝ] ℝ := fun x => InnerProductSpace.toDual ℝ (E n) (vecOf d x) with hD
  have hDm : MemLp D p (volume.restrict Ω) :=
    (InnerProductSpace.toDual ℝ (E n)).toLinearIsometry.toContinuousLinearMap.comp_memLp'
      (memLp_vecOf_p hd)
  have hDax : ∀ i x, D x (axis i) = d i x := fun i x => by
    rw [hD, toDual_vec_apply_axis, vecOf_apply]
  have hF : HasWeakFDerivOn volume Ω u D := by
    refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.hasWeakFDerivOn_of_forall
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        (hu.locallyIntegrable Fact.out)) fun i => ?_
    have hb : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i = axis i := by
      simp [axis]
    rw [hb]
    simpa only [hDax] using hw i
  obtain ⟨v, hv1, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu hDm hF
  exact ⟨v, hv1⟩

theorem mem_closure_lower {y₀ : E n} (hy0 : y₀ 0 = 0) :
    y₀ ∈ closure {y : E n | y 0 < 0} := by
  have hcont : Continuous fun t : ℝ => y₀ - t • (axis (0 : Fin n) : E n) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => y₀ - t • (axis (0 : Fin n) : E n)) (𝓝[>] 0) (𝓝 y₀) := by
    have := hcont.tendsto 0
    simp only [zero_smul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h0 : (axis (0 : Fin n) : E n) 0 = 1 := by simp [axis]
  change (y₀ - t • (axis (0 : Fin n) : E n)) 0 < 0
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, mul_one, hy0]
  have : (0 : ℝ) < t := ht
  linarith

/-- **Real face values.** -/
theorem face_zero_real {O : Set (E n)} (hO : IsOpen O) {u : E n → ℝ} {d : Fin n → E n → ℝ}
    (hu : LocalL2 (O ∩ range J) u) (hd : ∀ i, WeakPartial (O ∩ range J) i u (d i))
    (hb : ByParts (O ∩ range J) 0 u (d 0)) {y₀ : E n} {r : ℝ} (hr : 0 < r)
    (hrO : ball y₀ r ⊆ O) {w : E n → ℝ} {dw : Fin n → E n → ℝ}
    (hw : ContinuousOn w (ball y₀ r ∩ range J))
    (hdw : ∀ i, ContinuousOn (dw i) (ball y₀ r ∩ range J))
    (huw : u =ᵐ[volume.restrict (ball y₀ r ∩ range J)] w)
    (hdd : ∀ i, d i =ᵐ[volume.restrict (ball y₀ r ∩ range J)] dw i)
    (hy0 : y₀ 0 = 0) : w y₀ = 0 := by
  let ψb : ContDiffBump y₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  set ψ : E n → ℝ := ⇑ψb with hψdef
  have hψ : ContDiff ℝ ∞ ψ := ψb.contDiff
  have hψc : HasCompactSupport ψ := ψb.hasCompactSupport
  have hψt : tsupport ψ = closedBall y₀ (r / 2) := ψb.tsupport_eq
  have hψ1 : ∀ y ∈ closedBall y₀ (r / 4), ψ y = 1 := fun y hy => ψb.one_of_mem_closedBall hy
  set K := tsupport ψ ∩ hs n with hKdef
  have hKc : IsCompact K := hψc.isCompact.inter_right isClosed_hs
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hKB : K ⊆ ball y₀ r ∩ range J := by
    rintro y ⟨hy1, hy2⟩
    rw [hψt] at hy1
    exact ⟨closedBall_subset_ball (by linarith) hy1, mem_range_iff.2 hy2⟩
  have hψO : tsupport ψ ⊆ O := by
    rw [hψt]; exact (closedBall_subset_ball (by linarith)).trans hrO
  have hBm : MeasurableSet (ball y₀ r ∩ range J) :=
    isOpen_ball.measurableSet.inter isClosed_range_J.measurableSet
  -- the exponent
  set p : ℝ≥0 := (n : ℝ≥0) + 1 with hpdef
  haveI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by
    have : (1 : ℝ≥0) ≤ p := by simp [hpdef]
    exact_mod_cast this⟩
  have hp : (Module.finrank ℝ (E n) : ℝ≥0) < p := by
    rw [finrank_euclideanSpace, Fintype.card_fin, hpdef]; exact lt_add_one _
  -- the zero extensions agree with the continuous data
  have huw' := (ae_restrict_iff' hBm).1 huw
  have hzw : zR ψ u =ᵐ[volume] zR ψ w := by
    filter_upwards [huw'] with y hy
    simp only [zR]
    by_cases hyK : y ∈ K
    · rw [indicator_of_mem hyK, indicator_of_mem hyK, hy (hKB hyK)]
    · rw [indicator_of_notMem hyK, indicator_of_notMem hyK]
  have hzd : ∀ i, zRD ψ u (d i) i =ᵐ[volume] zRD ψ w (dw i) i := fun i => by
    filter_upwards [huw', (ae_restrict_iff' hBm).1 (hdd i)] with y hy hy'
    simp only [zRD]
    by_cases hyK : y ∈ K
    · rw [indicator_of_mem hyK, indicator_of_mem hyK, hy (hKB hyK), hy' (hKB hyK)]
    · rw [indicator_of_notMem hyK, indicator_of_notMem hyK]
  have hmz : MemLp (zR ψ w) p volume := by
    simp only [zR]
    rw [memLp_indicator_iff_restrict hKm.nullMeasurableSet]
    exact (hψ.continuous.continuousOn.mul (hw.mono hKB)).memLp_restrict_of_subset_isCompact
      hKc hKm subset_rfl _
  have hmd : ∀ i, MemLp (zRD ψ w (dw i) i) p volume := fun i => by
    simp only [zRD]
    rw [memLp_indicator_iff_restrict hKm.nullMeasurableSet]
    have hc : ContinuousOn (fun y => ψ y * dw i y + fderiv ℝ ψ y (axis i) * w y) K :=
      (hψ.continuous.continuousOn.mul ((hdw i).mono hKB)).add
        ((ZeroExtData.continuous_fderiv_apply hψ (axis i)).continuousOn.mul (hw.mono hKB))
    exact hc.memLp_restrict_of_subset_isCompact hKc hKm subset_rfl _
  have hrt : volume.restrict ((⊤ : Opens (E n)) : Set (E n)) = volume := by simp
  obtain ⟨V, hV⟩ := exists_w1p_of_partials_p (p := (p : ℝ≥0∞)) (Ω := ⊤) (u := zR ψ u)
    (d := fun i => zRD ψ u (d i) i)
    (by rw [hrt]; exact hmz.ae_eq hzw.symm)
    (fun i => by rw [hrt]; exact (hmd i).ae_eq (hzd i).symm)
    (fun i => hasWeakLineDerivOn_zR hO hu hd hb hψ hψc hψO i)
  have hV' : (W1p.value V : E n → ℝ) =ᵐ[volume] zR ψ u := by
    have h := (ae_restrict_iff' (⊤ : Opens (E n)).isOpen.measurableSet).1 hV
    filter_upwards [h] with x hx using hx (by simp)
  set g := W1p.morreyRepresentative V hp with hgdef
  have hgc : Continuous g := W1p.continuous_morreyRepresentative V hp
  have hg : zR ψ w =ᵐ[volume] g :=
    hzw.symm.trans (hV'.symm.trans (W1p.value_ae_eq_morreyRepresentative V hp))
  -- below the face
  have hL : IsOpen {y : E n | y 0 < 0} := isOpen_lt (continuous_apply 0 |>.comp
    (PiLp.continuous_ofLp 2 _)) continuous_const
  have hg0 : EqOn g 0 {y : E n | y 0 < 0} := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (E n))) ?_ hL hgc.continuousOn continuousOn_const
    refine EventuallyEq.trans (ae_restrict_of_ae hg.symm) ?_
    filter_upwards [ae_restrict_mem hL.measurableSet] with y hy
    simp only [zR, Pi.zero_apply]
    refine indicator_of_notMem (fun h => ?_) _
    have : (0 : ℝ) ≤ y 0 := h.2
    exact absurd hy (not_lt.2 this)
  have hgy₀ : g y₀ = 0 := by
    have hsub : {y : E n | y 0 < 0} ⊆ {y | g y = 0} := fun y hy => hg0 hy
    exact (isClosed_eq hgc continuous_const).closure_subset_iff.2 hsub (mem_closure_lower hy0)
  -- above the face, near `y₀`
  set V' : Set (E n) := ((half y₀ (r / 4) : Opens (E n)) : Set (E n)) with hV'
  have hV'o : IsOpen V' := (half y₀ (r / 4)).isOpen
  have hV'B : V' ⊆ ball y₀ r ∩ range J := fun y hy =>
    ⟨ball_subset_ball (by linarith) hy.1, mem_range_iff.2 (le_of_lt hy.2)⟩
  have hwg : EqOn w g V' := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (E n))) ?_ hV'o (hw.mono hV'B) hgc.continuousOn
    refine EventuallyEq.trans ?_ (ae_restrict_of_ae hg)
    filter_upwards [ae_restrict_mem hV'o.measurableSet] with y hy
    have hyK : y ∈ K := by
      refine ⟨?_, show 0 ≤ y 0 from le_of_lt hy.2⟩
      rw [hψt]; exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy.1)
    simp only [zR]
    rw [indicator_of_mem hyK, hψ1 y (ball_subset_closedBall hy.1), one_mul]
  have hy₀B : y₀ ∈ ball y₀ r ∩ range J := ⟨mem_ball_self hr, mem_range_iff.2 hy0.ge⟩
  have hcl : y₀ ∈ closure V' := mem_closure_half (mem_ball_self (by positivity)) hy0.ge
  have : (𝓝[V'] y₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Tendsto w (𝓝[V'] y₀) (𝓝 (w y₀)) := ((hw y₀ hy₀B).mono hV'B).tendsto
  have h2 : Tendsto g (𝓝[V'] y₀) (𝓝 (g y₀)) := hgc.continuousWithinAt.tendsto
  rw [← hgy₀]
  exact tendsto_nhds_unique (h1.congr' (eventuallyEq_nhdsWithin_of_eqOn hwg)) h2

/-- **Face values.** A solution with zero face trace agreeing near a face point with data
continuous up to the face (with continuous partials) forces the data to vanish there. -/
theorem face_zero {O : Set (E n)} (hO : IsOpen O) {U : E n → ℂ} {D : Fin n → E n → ℂ}
    (hu : LocalL2 (O ∩ range J) U) (hd : ∀ i, WeakPartial (O ∩ range J) i U (D i))
    (hb : ByParts (O ∩ range J) 0 U (D 0)) {y₀ : E n} {r : ℝ} (hr : 0 < r)
    (hrO : ball y₀ r ⊆ O) {w : E n → ℂ} {dw : Fin n → E n → ℂ}
    (hw : ContinuousOn w (ball y₀ r ∩ range J))
    (hdw : ∀ i, ContinuousOn (dw i) (ball y₀ r ∩ range J))
    (huw : U =ᵐ[volume.restrict (ball y₀ r ∩ range J)] w)
    (hdd : ∀ i, D i =ᵐ[volume.restrict (ball y₀ r ∩ range J)] dw i)
    (hy0 : y₀ 0 = 0) : w y₀ = 0 := by
  have hT : RelOpen (O ∩ range J) := ⟨O, hO, rfl⟩
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (w y₀) = 0 := fun L =>
    face_zero_real (w := fun y => L (w y)) (dw := fun i y => L (dw i y)) hO (localL2_clm hu L)
      (fun i => weakPartial_clm (hd i) L) (byParts_clm hT hu (hd 0).1 hb L) hr hrO
      (L.continuous.comp_continuousOn hw) (fun i => L.continuous.comp_continuousOn (hdw i))
      (huw.mono fun y hy => by simp only [hy]) (fun i => (hdd i).mono fun y hy => by simp only [hy])
      hy0
  apply Complex.ext
  · simpa using key Complex.reCLM
  · simpa using key Complex.imCLM

/-- Weak partials of a solution agreeing with a smooth function are its classical partials. -/
theorem deriv_ae_eq {O : Set (E n)} {U : E n → ℂ} {D : Fin n → E n → ℂ}
    (hd : ∀ i, WeakPartial (O ∩ range J) i U (D i)) {y₀ : E n} {r : ℝ}
    (hrO : ball y₀ r ⊆ O) {w : E n → ℂ} (hw : ContDiffOn ℝ ∞ w (ball y₀ r ∩ range J))
    (huw : U =ᵐ[volume.restrict (ball y₀ r ∩ range J)] w) (i : Fin n) :
    D i =ᵐ[volume.restrict (ball y₀ r ∩ range J)] dpart i w := by
  have hT : RelOpen (ball y₀ r ∩ range J) := ⟨ball y₀ r, isOpen_ball, rfl⟩
  have h1 := (weakPartial_of_contDiffOn hT hw i).2
  have hle : (⟨interior (ball y₀ r ∩ range J), isOpen_interior⟩ : Opens (E n)) ≤
      ⟨interior (O ∩ range J), isOpen_interior⟩ :=
    interior_mono (inter_subset_inter_left _ hrO)
  have hsub : interior (ball y₀ r ∩ range J) ⊆ ball y₀ r ∩ range J := interior_subset
  have h2 := ((hd i).2.mono hle).congr_ae (ae_restrict_of_ae_restrict_of_subset hsub huw)
  have h3 := h2.ae_eq h1
  have hset : interior (ball y₀ r ∩ range J) = ball y₀ r ∩ {y | 0 < y 0} :=
    interior_inter_range isOpen_ball
  rw [Measure.restrict_congr_set (face_null_sets y₀ r), ← hset]
  exact h3

end LocalCalderon.G7
