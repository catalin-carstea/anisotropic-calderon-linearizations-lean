module

public import Proof.LocalCalderon.GreenB0Loc
public import Proof.LocalCalderon.GreenB0Off
import Proof.LocalCalderon.ProductUCPTranspose
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib

/-! B0: kernel existence (`greenKernel_exists`). -/

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 Metric
open scoped ContDiff Topology ENNReal NNReal

variable {n : ℕ} {L : Op n} {U : Opens (E n)} {R : (E n → ℂ) → E n → ℂ}

/-- An a.e. property on an open set follows from the same property on its compact subsets. -/
theorem ae_restrict_open_of_compact {V : Set (E n)} (hV : IsOpen V) {p : E n → Prop}
    (h : ∀ K ⊆ V, IsCompact K → ∀ᵐ x ∂(volume.restrict K), p x) :
    ∀ᵐ x ∂(volume.restrict V), p x := by
  have hr : ∀ x : V, ∃ r > 0, ball (x : E n) r ⊆ V := fun x => Metric.isOpen_iff.1 hV x x.2
  choose r hr0 hrV using hr
  obtain ⟨T, hTc, hTV⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : V => ball (x : E n) (r x / 2)) (fun _ => isOpen_ball)
  have hVeq : V = ⋃ i ∈ T, ball (i : E n) (r i / 2) := by
    rw [hTV]
    ext x
    constructor
    · intro hx
      exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr0 ⟨x, hx⟩))⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hrV i (ball_subset_ball (by linarith [hr0 i]) hi)
  rw [hVeq, ae_restrict_biUnion_iff _ hTc]
  intro i _
  exact ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall
    (h _ ((closedBall_subset_ball (by linarith [hr0 i])).trans (hrV i)) (isCompact_closedBall _ _))

/-- The kernel represents `R` on compactly supported `L²` data, a.e. on `U`. -/
theorem B0Hyp.kernel_ae (hn : 2 ≤ n) (H : B0Hyp L U R) {T : Set (E n)} (hT : IsCompact T)
    (hTU : T ⊆ U) {f : E n → ℂ} (hf : MemLp f 2 volume) (hf0 : ∀ y, y ∉ T → f y = 0) :
    kernelOp U (gK R) f =ᵐ[volume.restrict (U : Set (E n))] R f := by
  refine ae_restrict_open_of_compact U.isOpen fun K hKU hK => ?_
  obtain ⟨ε, G⟩ := exists_locGeom (hK.union hT) (union_subset hKU hTU)
  have := (H.localClaim hn G hf (fun y hy => hf0 y (fun h => hy (Or.inr h)))).2
  exact ae_restrict_of_ae_restrict_of_subset subset_union_left this

/-- Cutting the weak derivatives off outside `tsupport u`. -/
theorem jet_trunc (hL : L.Admissible U) {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ}
    {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ} (hH : H2Loc U u Du D2u) (hc : HasCompactSupport u)
    (hsU : tsupport u ⊆ U) :
    H2Loc U u ((tsupport u).indicator Du) ((tsupport u).indicator D2u) ∧
      L.jet u Du D2u =ᵐ[volume.restrict (U : Set (E n))]
        L.jet u ((tsupport u).indicator Du) ((tsupport u).indicator D2u) ∧
      (∀ x, x ∉ tsupport u →
        L.jet u ((tsupport u).indicator Du) ((tsupport u).indicator D2u) x = 0) ∧
      MemLp (L.jet u ((tsupport u).indicator Du) ((tsupport u).indicator D2u)) 2 volume := by
  obtain ⟨⟨hu2, hDu2, hwDu⟩, hD2u2, hwD2u⟩ := hH
  set T := tsupport u with hTdef
  have hTm : MeasurableSet T := (isClosed_tsupport u).measurableSet
  have hTc : IsCompact T := hc
  have hDu0 : ∀ᵐ x ∂(volume.restrict (U : Set (E n))), x ∉ T → Du x = 0 :=
    hwDu.ae_eq_zero_of_notMem_tsupport
  have hDuT : T.indicator Du =ᵐ[volume.restrict (U : Set (E n))] Du := by
    filter_upwards [hDu0] with x hx
    by_cases hxT : x ∈ T
    · simp [hxT]
    · simp [hxT, hx hxT]
  let Ω' : Opens (E n) := ⟨(U : Set (E n)) ∩ Tᶜ, U.isOpen.inter (isClosed_tsupport u).isOpen_compl⟩
  have hΩ'm : MeasurableSet (Ω' : Set (E n)) := Ω'.isOpen.measurableSet
  have hw' : TauCeti.HasWeakFDerivOn volume Ω' Du D2u :=
    hwD2u.mono (by intro x hx; exact hx.1)
  have hDu0' : Du =ᵐ[volume.restrict (Ω' : Set (E n))] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (show (Ω' : Set (E n)) ⊆ U from
      fun x hx => hx.1) hDu0, ae_restrict_mem hΩ'm] with x hx hxΩ
    exact hx hxΩ.2
  have hw0 : TauCeti.HasWeakFDerivOn volume Ω' 0 D2u := hw'.congr_ae hDu0'
  have hD2u0' : D2u =ᵐ[volume.restrict (Ω' : Set (E n))] 0 :=
    hw0.ae_eq TauCeti.hasWeakFDerivOn_zero
  have hD2u0 : ∀ᵐ x ∂(volume.restrict (U : Set (E n))), x ∉ T → D2u x = 0 := by
    have h1 := (ae_restrict_iff' hΩ'm).1 hD2u0'
    rw [ae_restrict_iff' U.isOpen.measurableSet]
    filter_upwards [h1] with x hx hxU hxT
    exact hx ⟨hxU, hxT⟩
  have hD2uT : T.indicator D2u =ᵐ[volume.restrict (U : Set (E n))] D2u := by
    filter_upwards [hD2u0] with x hx
    by_cases hxT : x ∈ T
    · simp [hxT]
    · simp [hxT, hx hxT]
  have hDu2' : L2Loc (U : Set (E n)) (T.indicator Du) := fun K hK hKc =>
    (hDu2 K hK hKc).indicator hTm.nullMeasurableSet
  have hD2u2' : L2Loc (U : Set (E n)) (T.indicator D2u) := fun K hK hKc =>
    (hD2u2 K hK hKc).indicator hTm.nullMeasurableSet
  have hJ0 : ∀ x, x ∉ T → L.jet u (T.indicator Du) (T.indicator D2u) x = 0 := by
    intro x hxT
    simp [Op.jet, hxT, image_eq_zero_of_notMem_tsupport hxT]
  refine ⟨⟨⟨hu2, hDu2', hwDu.congr_ae_deriv hDuT.symm⟩, hD2u2',
    (hwD2u.congr_ae hDuT.symm).congr_ae_deriv hD2uT.symm⟩, ?_, hJ0, ?_⟩
  · filter_upwards [hDuT, hD2uT] with x h1 h2
    simp only [Op.jet, h1, h2]
  · have hJT : MemLp (L.jet u (T.indicator Du) (T.indicator D2u)) 2 (volume.restrict T) :=
      memLp_jet hL hTc hsU (hu2 T hsU hTc) (hDu2' T hsU hTc) (hD2u2' T hsU hTc)
    have heq : L.jet u (T.indicator Du) (T.indicator D2u) =
        T.indicator (L.jet u (T.indicator Du) (T.indicator D2u)) := by
      funext x
      by_cases hxT : x ∈ T
      · simp [hxT]
      · rw [indicator_of_notMem hxT, hJ0 x hxT]
    rw [heq]
    exact (memLp_indicator_iff_restrict hTm.nullMeasurableSet).2 hJT

end LocalCalderon.Thm21.GK0

namespace LocalCalderon.Thm21
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- B0. Kernel existence (TeX 680–688, localized): a local two-sided inverse that is `L²`
bounded on compact sets is integration against a kernel.  Callers in §7–§9 apply this to the
restriction of the enlarged Dirichlet inverse (after multipliers and a chart change) and so
never construct kernels globally. -/
theorem greenKernel_exists (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    (R : (E n → ℂ) → E n → ℂ)
    (hlin : ∀ (f₁ f₂ : E n → ℂ) (c : ℂ), R (f₁ + c • f₂) = R f₁ + c • R f₂)
    (hae : ∀ f₁ f₂ : E n → ℂ, f₁ =ᵐ[volume] f₂ → R f₁ =ᵐ[volume.restrict U] R f₂)
    (hbd : ∀ K ⊆ (U : Set (E n)), IsCompact K → ∃ C : ℝ, ∀ f : E n → ℂ, MemLp f 2 volume →
      (∀ y, y ∉ K → f y = 0) →
      eLpNorm (R f) 2 (volume.restrict K) ≤ ENNReal.ofReal C * eLpNorm f 2 volume)
    (hright : ∀ f : E n → ℂ, MemLp f 2 volume → HasCompactSupport f → tsupport f ⊆ U →
      ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ x, R f x * L.appT φ x = ∫ x, f x * φ x)
    (hleft : ∀ u Du D2u, H2Loc U u Du D2u → HasCompactSupport u → tsupport u ⊆ U →
      R (L.jet u Du D2u) =ᵐ[volume.restrict U] u) :
    ∃ G : P n → ℂ, GreenKernel L U G ∧
      ∀ f : E n → ℂ, MemLp f 2 volume → HasCompactSupport f → tsupport f ⊆ U →
        kernelOp U G f =ᵐ[volume.restrict U] R f := by
  have H : GK0.B0Hyp L U R := ⟨hL, hlin, hae, hbd, hright, hleft⟩
  refine ⟨GK0.gK R, ⟨?_, ?_, ?_, H.offDiag_l2 hn⟩, ?_⟩
  · intro K hKU hK
    obtain ⟨ε, G⟩ := GK0.exists_locGeom hK hKU
    obtain ⟨C, hC⟩ := hbd K hKU hK
    refine ⟨C, fun f hf hf0 => ?_⟩
    obtain ⟨h1, h2⟩ := H.localClaim hn G hf hf0
    exact ⟨h1, (eLpNorm_congr_ae h2).trans_le (hC f hf hf0)⟩
  · intro f hf hfc hfU φ hφ hφc hφU
    rw [← hright f hf hfc hfU φ hφ hφc hφU]
    have hK : IsCompact (tsupport f ∪ tsupport φ) := IsCompact.union hfc hφc
    obtain ⟨ε, G⟩ := GK0.exists_locGeom hK (union_subset hfU hφU)
    have h2 := (H.localClaim hn G hf
      (fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy (Or.inl h)))).2
    have hKm : MeasurableSet (tsupport f ∪ tsupport φ) := hK.isClosed.measurableSet
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hKm).1 h2] with x hx
    by_cases hxK : x ∈ tsupport f ∪ tsupport φ
    · rw [hx hxK]
    · have : L.appT φ x = 0 := (PU.app_appT_zero L (fun h => hxK (Or.inr h))).2
      rw [this, mul_zero, mul_zero]
  · intro u Du D2u hH hc hsU
    obtain ⟨hH', hJ, hJ0, hJ2⟩ := GK0.jet_trunc hL hH hc hsU
    have hk : kernelOp U (GK0.gK R) (L.jet u Du D2u) =
        kernelOp U (GK0.gK R)
          (L.jet u ((tsupport u).indicator Du) ((tsupport u).indicator D2u)) :=
      funext fun x => integral_congr_ae (hJ.mono fun y hy => by simp only [hy])
    rw [hk]
    exact (H.kernel_ae hn hc hsU hJ2 hJ0).trans (hleft _ _ _ hH' hc hsU)
  · intro f hf hfc hfU
    exact H.kernel_ae hn hfc hfU hf (fun y hy => image_eq_zero_of_notMem_tsupport hy)

end LocalCalderon.Thm21
