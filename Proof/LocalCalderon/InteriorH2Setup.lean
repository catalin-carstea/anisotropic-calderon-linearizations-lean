module

public import Proof.LocalCalderon.InteriorH2Bridge
import Mathlib

/-! Cut-off coefficients and the expansion of the transposed operator. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

-- Adapted from Proof/LocalCalderon/UCPCoeff.lean (anisotropic-calderon-linearizations)
theorem contDiff_of_ts {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F}
    {O : Set (E n)} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hs : tsupport f ⊆ O) :
    ContDiff ℝ ∞ f := by
  refine contDiff_of_contDiffOn_union_of_isOpen hf (t := (tsupport f)ᶜ)
    ((contDiffOn_const (c := (0 : F))).congr fun x hx => image_eq_zero_of_notMem_tsupport hx)
    ?_ hO (isClosed_tsupport f).isOpen_compl
  ext x; by_cases hx : x ∈ tsupport f
  · simp [hs hx]
  · simp [hx]

/-- Cut-off principal matrix. -/
def mt (χ : E n → ℝ) (m : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) : Matrix (Fin n) (Fin n) ℝ :=
  χ x • m x

/-- Cut-off first order coefficient of the normalized operator. -/
def bt (χ : E n → ℝ) (L : Op n) (κ : E n → ℂ) (i : Fin n) (x : E n) : ℂ :=
  (χ x : ℂ) * (L.b x i / κ x)

/-- Total first order coefficient after the divergence-form rewriting. -/
def zt (χ : E n → ℝ) (m : E n → Matrix (Fin n) (Fin n) ℝ) (L : Op n) (κ : E n → ℂ) (i : Fin n)
    (x : E n) : ℂ :=
  ((nuv (mt χ m) i x : ℝ) : ℂ) + bt χ L κ i x

theorem mt_apply (χ : E n → ℝ) (m : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (i k : Fin n) :
    mt χ m x i k = χ x * m x i k := by simp [mt]

theorem mcoef_mt {Ω : Set (E n)} (hΩ : IsOpen Ω) {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω) {m : E n → Matrix (Fin n) (Fin n) ℝ}
    (hm : ∀ i k, ContDiffOn ℝ ∞ (fun x => m x i k) Ω) (hsym : ∀ x ∈ Ω, ∀ i k, m x i k = m x k i) :
    MCoef (mt χ m) := by
  refine ⟨fun i k => ?_, fun i k => ?_, fun x i k => ?_⟩
  · simp only [mt_apply]
    exact contDiff_of_ts hΩ (hχ.contDiffOn.mul (hm i k)) ((tsupport_mul_subset_left).trans hχΩ)
  · simp only [mt_apply]
    exact hχc.mul_right
  · simp only [mt_apply]
    by_cases h0 : χ x = 0
    · simp [h0]
    · have : x ∈ Ω := hχΩ (subset_tsupport _ h0)
      rw [hsym x this i k]

theorem contDiff_bt {Ω : Set (E n)} (hΩ : IsOpen Ω) {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχΩ : tsupport χ ⊆ Ω) {L : Op n} {κ : E n → ℂ} (hκ : ContDiffOn ℝ ∞ κ Ω)
    (hκ0 : ∀ x ∈ Ω, κ x ≠ 0) (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => L.b x i) Ω) (i : Fin n) :
    ContDiff ℝ ∞ (bt χ L κ i) := by
  refine contDiff_of_ts hΩ ?_ ?_
  · have h2 : ContDiffOn ℝ ∞ (fun x => L.b x i / κ x) Ω := by
      simpa [div_eq_mul_inv] using (hb i).mul (hκ.inv hκ0)
    exact (Complex.ofRealCLM.contDiff.comp hχ).contDiffOn.mul h2
  · intro x hx
    refine hχΩ ?_
    refine closure_mono (fun y hy => ?_) hx
    intro h0
    apply hy
    simp [bt, h0]

theorem contDiff_nuv {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) (i : Fin n) :
    ContDiff ℝ ∞ (nuv m i) := by
  unfold nuv
  exact ContDiff.sum fun k _ => contDiff_d1_top (hm.smooth i k) k

theorem expandT {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {bt : Fin n → E n → ℂ}
    (hbt : ∀ i, ContDiff ℝ ∞ (bt i)) {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x : E n) :
    -(∑ i, ∑ k, d2 (fun z => (m z i k : ℂ) * ψ z) i k x) - ∑ i, d1 (fun z => bt i z * ψ z) i x =
      -(Zt m ψ x) - ∑ i, d1 (fun z => (((nuv m i z : ℝ) : ℂ) + bt i z) * ψ z) i x := by
  have hmc : ∀ i k, ContDiff ℝ ∞ (fun z => (m z i k : ℂ)) := fun i k =>
    Complex.ofRealCLM.contDiff.comp (hm.smooth i k)
  have hdψ : ∀ k, ContDiff ℝ ∞ (d1 ψ k) := fun k => contDiff_d1_top hψ k
  have hν : ∀ i, ContDiff ℝ ∞ (fun z => ((nuv m i z : ℝ) : ℂ)) := fun i =>
    Complex.ofRealCLM.contDiff.comp (contDiff_nuv hm i)
  have hdiff : ∀ {f : E n → ℂ}, ContDiff ℝ ∞ f → ∀ y, DifferentiableAt ℝ f y :=
    fun hf y => (hf.differentiable (by simp)) y
  -- first derivative of m_ik ψ
  have h1 : ∀ i k z, d1 (fun w => (m w i k : ℂ) * ψ w) k z =
      ((d1 (fun w => m w i k) k z : ℝ) : ℂ) * ψ z + (m z i k : ℂ) * d1 ψ k z := by
    intro i k z
    rw [d1_mul (hdiff (hmc i k) z) (hdiff hψ z) k,
      d1_ofReal (((hm.smooth i k).differentiable (by simp)) z) k]
  have h2 : ∀ i z, ∑ k, d1 (fun w => (m w i k : ℂ) * ψ w) k z =
      ((nuv m i z : ℝ) : ℂ) * ψ z + ∑ k, (m z i k : ℂ) * d1 ψ k z := by
    intro i z
    simp only [h1, Finset.sum_add_distrib, nuv, ← Finset.sum_mul]
    push_cast; rfl
  have h3 : ∀ i, ∑ k, d2 (fun z => (m z i k : ℂ) * ψ z) i k x =
      d1 (fun z => ((nuv m i z : ℝ) : ℂ) * ψ z) i x +
        ∑ k, d1 (fun z => (m z i k : ℂ) * d1 ψ k z) i x := by
    intro i
    have e : ∀ k, d2 (fun z => (m z i k : ℂ) * ψ z) i k x =
        d1 (fun z => d1 (fun w => (m w i k : ℂ) * ψ w) k z) i x := fun k => rfl
    simp only [e]
    have hk : ∀ k ∈ Finset.univ, DifferentiableAt ℝ (fun z => d1 (fun w => (m w i k : ℂ) * ψ w) k z) x :=
      fun k _ => hdiff (contDiff_d1_top ((hmc i k).mul hψ) k) x
    rw [← d1_sum Finset.univ hk i]
    have : (fun z => ∑ k, d1 (fun w => (m w i k : ℂ) * ψ w) k z) =
        fun z => ((nuv m i z : ℝ) : ℂ) * ψ z + ∑ k, (m z i k : ℂ) * d1 ψ k z := funext (h2 i)
    rw [this, d1_add (hdiff ((hν i).mul hψ) x)
      (hdiff (ContDiff.sum fun k _ => (hmc i k).mul (hdψ k)) x) i,
      d1_sum Finset.univ (fun k _ => hdiff ((hmc i k).mul (hdψ k)) x) i]
  have h4 : ∀ i, d1 (fun z => (((nuv m i z : ℝ) : ℂ) + bt i z) * ψ z) i x =
      d1 (fun z => ((nuv m i z : ℝ) : ℂ) * ψ z) i x + d1 (fun z => bt i z * ψ z) i x := by
    intro i
    have : (fun z => (((nuv m i z : ℝ) : ℂ) + bt i z) * ψ z) =
        fun z => ((nuv m i z : ℝ) : ℂ) * ψ z + bt i z * ψ z := funext fun z => add_mul _ _ _
    rw [this, d1_add (hdiff ((hν i).mul hψ) x) (hdiff ((hbt i).mul hψ) x) i]
  simp only [h3, h4, Zt, Finset.sum_add_distrib]
  ring

theorem d1_eq_zero_of_ev {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F}
    {x : E n} (h : f =ᶠ[𝓝 x] 0) (k : Fin n) : d1 f k x = 0 := by
  unfold d1
  rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) h]; simp

theorem ev_d1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F}
    {x : E n} (h : f =ᶠ[𝓝 x] 0) (k : Fin n) : d1 f k =ᶠ[𝓝 x] 0 := by
  have := Filter.EventuallyEq.fderiv (𝕜 := ℝ) h
  filter_upwards [this] with z hz
  unfold d1
  rw [hz]; simp

theorem Zt_zero_off {m : E n → Matrix (Fin n) (Fin n) ℝ} {ψ : E n → ℂ} {x : E n}
    (hx : x ∉ tsupport ψ) : Zt m ψ x = 0 := by
  have hψ : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  unfold Zt
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  apply d1_eq_zero_of_ev
  filter_upwards [ev_d1 hψ k] with z hz
  simp [hz]

theorem d1_prod_zero_off {c ψ : E n → ℂ} {x : E n} (hx : x ∉ tsupport ψ) (i : Fin n) :
    d1 (fun z => c z * ψ z) i x = 0 := by
  have hψ : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  apply d1_eq_zero_of_ev
  filter_upwards [hψ] with z hz
  simp [hz]

theorem hrel_of_vws {Ω : Set (E n)} (hΩ : IsOpen Ω) {L : Op n} {κ : E n → ℂ}
    {m0 : E n → Matrix (Fin n) (Fin n) ℝ} (hκ : ContDiffOn ℝ ∞ κ Ω) (hκ0 : ∀ x ∈ Ω, κ x ≠ 0)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => L.b x i) Ω)
    (hLa : ∀ x ∈ Ω, ∀ i k, L.a x i k = κ x * (m0 x i k : ℂ)) {χ : E n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    (hmt : MCoef (mt χ m0)) {O : Set (E n)} (hOχ : ∀ x ∈ O, χ x = 1) {K₁ : Set (E n)}
    (hOK : O ⊆ K₁) {u f : E n → ℂ}
    (hvws : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, u x * L.appT φ x = ∫ x, f x * φ x)
    (hu : MemLp (K₁.indicator u) 2 volume)
    (hf : MemLp (K₁.indicator (fun x => f x / κ x)) 2 volume)
    (hcu : MemLp (fun x => L.c x / κ x * K₁.indicator u x) 2 volume)
    {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O) :
    ∫ x, K₁.indicator u x * (-(Zt (mt χ m0) ψ x) -
        ∑ i, d1 (fun z => zt χ m0 L κ i z * ψ z) i x) =
      ∫ x, (K₁.indicator (fun x => f x / κ x) x - L.c x / κ x * K₁.indicator u x) * ψ x := by
  have hOΩ : O ⊆ Ω := fun x hx => hχΩ (subset_tsupport _ (show χ x ≠ 0 by rw [hOχ x hx]; exact one_ne_zero))
  have hbt : ∀ i, ContDiff ℝ ∞ (bt χ L κ i) := contDiff_bt hΩ hχ hχΩ hκ hκ0 hb
  set Φ : E n → ℂ := fun x => ψ x * (κ x)⁻¹ with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := by
    refine contDiff_of_ts hΩ (hψ.contDiffOn.mul (hκ.inv hκ0)) ?_
    exact (tsupport_mul_subset_left).trans (hψO.trans hOΩ)
  have hΦc : HasCompactSupport Φ := hψc.mul_right
  have hΦs : tsupport Φ ⊆ Ω := (tsupport_mul_subset_left).trans (hψO.trans hOΩ)
  have key := hvws Φ hΦ hΦc hΦs
  have hpt : ∀ z, z ∈ tsupport ψ → z ∈ Ω ∧ χ z = 1 := fun z hz => ⟨hOΩ (hψO hz), hOχ z (hψO hz)⟩
  have hA : ∀ i k z, L.a z i k * Φ z = (mt χ m0 z i k : ℂ) * ψ z := by
    intro i k z
    by_cases hz : z ∈ tsupport ψ
    · obtain ⟨hzΩ, hχz⟩ := hpt z hz
      rw [hLa z hzΩ i k, mt_apply, hχz, hΦdef]
      have := hκ0 z hzΩ
      simp only [one_mul]; field_simp
    · have : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hΦdef, this]
  have hB : ∀ i z, L.b z i * Φ z = bt χ L κ i z * ψ z := by
    intro i z
    by_cases hz : z ∈ tsupport ψ
    · obtain ⟨hzΩ, hχz⟩ := hpt z hz
      simp only [bt, hχz, hΦdef]
      have := hκ0 z hzΩ
      push_cast; field_simp
    · have : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hΦdef, this]
  have hApp : ∀ x, L.appT Φ x = -(Zt (mt χ m0) ψ x) -
      ∑ i, d1 (fun z => zt χ m0 L κ i z * ψ z) i x + L.c x / κ x * ψ x := by
    intro x
    have hA' : ∀ i k, (fun z => L.a z i k * Φ z) = fun z => (mt χ m0 z i k : ℂ) * ψ z :=
      fun i k => funext (hA i k)
    have hB' : ∀ i, (fun z => L.b z i * Φ z) = fun z => bt χ L κ i z * ψ z :=
      fun i => funext (hB i)
    unfold Op.appT
    simp only [hA', hB']
    rw [expandT hmt hbt hψ x]
    simp only [zt, hΦdef, div_eq_mul_inv]
    ring
  have hvan : ∀ x, x ∉ K₁ → L.appT Φ x = 0 := by
    intro x hx
    have hxs : x ∉ tsupport ψ := fun h => hx (hOK (hψO h))
    rw [hApp x, Zt_zero_off hxs, Finset.sum_eq_zero fun i _ => d1_prod_zero_off hxs i,
      image_eq_zero_of_notMem_tsupport hxs]
    simp
  have e1 : ∫ x, u x * L.appT Φ x = ∫ x, K₁.indicator u x * L.appT Φ x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K₁
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hvan x hx]
  -- continuity and compact support of the second order part
  set A : E n → ℂ := fun x => -(Zt (mt χ m0) ψ x) - ∑ i, d1 (fun z => zt χ m0 L κ i z * ψ z) i x
    with hAdef
  have hzt : ∀ i, ContDiff ℝ ∞ (zt χ m0 L κ i) := fun i =>
    (Complex.ofRealCLM.contDiff.comp (contDiff_nuv hmt i)).add (hbt i)
  have cA : Continuous A := by
    refine ((contDiff_Zt hmt hψ).continuous.neg).sub (continuous_finsetSum _ fun i _ => ?_)
    exact (contDiff_d1_top ((hzt i).mul hψ) i).continuous
  have sA : HasCompactSupport A := by
    refine (hasCompactSupport_Zt hmt hψc).neg.sub (hcs_sumC _ fun i _ => ?_)
    exact hasCompactSupport_d1 (hψc.mul_left) i
  have iA := integrable_mul_L2 hu cA sA
  have iB := integrable_mul_L2 hcu hψ.continuous hψc
  have iF := integrable_mul_L2 hf hψ.continuous hψc
  have e2 : ∫ x, K₁.indicator u x * L.appT Φ x =
      (∫ x, K₁.indicator u x * A x) + ∫ x, (L.c x / κ x * K₁.indicator u x) * ψ x := by
    rw [← integral_add iA iB]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hApp x, hAdef]; ring
  have e3 : ∫ x, f x * Φ x = ∫ x, K₁.indicator (fun x => f x / κ x) x * ψ x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K₁
    · simp [Set.indicator_of_mem hx, hΦdef, div_eq_mul_inv]; ring
    · have hxs : x ∉ tsupport ψ := fun h => hx (hOK (hψO h))
      simp [Set.indicator_of_notMem hx, hΦdef, image_eq_zero_of_notMem_tsupport hxs]
  have e4 : ∫ x, (K₁.indicator (fun x => f x / κ x) x - L.c x / κ x * K₁.indicator u x) * ψ x =
      (∫ x, K₁.indicator (fun x => f x / κ x) x * ψ x) - ∫ x, (L.c x / κ x * K₁.indicator u x) * ψ x := by
    rw [← integral_sub iF iB]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  rw [e4, ← e3, ← key, e1, e2]
  ring

end LocalCalderon.Thm21.IH
