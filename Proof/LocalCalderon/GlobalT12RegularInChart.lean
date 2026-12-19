module

public import Proof.LocalCalderon.GlobalT12FlowLie
public import Proof.LocalCalderon.GlobalT12ChartSobolev
public import Proof.LocalCalderon.GlobalT12ChartNeighborhood
public import Proof.LocalCalderon.GlobalT12NormalTrace
import Proof.LocalCalderon.SmoothDensityApprox
import Mathlib

/-! # T12: transfer square integrability through the two chart changes -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter MeasureTheory Set TopologicalSpace Matrix
open scoped ContDiff Topology Manifold
open LocalCalderon.Global.Cap

variable {n : ℕ} [NeZero n]

local notation "J" => 𝓡∂ n
abbrev positiveSide (n : ℕ) [NeZero n] : Set (E n) := {x | 0 < x 0}
local notation "Pos" => positiveSide n

theorem interior_relOpen_eq_pos {T : Set (E n)} (hT : RelOpen T) :
    interior T = T ∩ Pos := by
  obtain ⟨O, hO, rfl⟩ := hT
  rw [interior_inter_range hO]
  ext x
  constructor
  · intro hx
    exact ⟨⟨hx.1, mem_range_iff.2 hx.2.le⟩, hx.2⟩
  · exact fun hx => ⟨hx.1.1, hx.2⟩

omit [NeZero n] in
theorem localL2_congr_restrict_ae {S : Set (E n)} {u v : E n → ℝ}
    (hu : LocalL2 S u) (he : u =ᵐ[volume.restrict S] v) : LocalL2 S v := by
  intro K hK hKc
  exact (hu K hK hKc).ae_eq (ae_restrict_of_ae_restrict_of_subset hK he)

omit [NeZero n] in
theorem localL2_of_restrict_memLp {S : Set (E n)} {u : E n → ℝ}
    (hu : MemLp u 2 (volume.restrict S)) : LocalL2 S u :=
  fun _K hK _ => hu.mono_measure (Measure.restrict_mono hK le_rfl)

/-- An orthogonal defining chart promotes the first jet to local square integrability in
the original chart. The height component is the pullback of a known Sobolev function. -/
theorem localL2_lie_of_orthogonal_chart {a : E n} (ha : a 0 = 0)
    {T Ω U : Set (E n)} (hT : RelOpen T) (hΩ : IsOpen Ω) (hU : IsOpen U)
    (haΩ : a ∈ Ω) (haU : a ∈ U) {F H : E n → E n}
    (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (_hFmap : MapsTo F Ω U) (hHmap : MapsTo H U Ω)
    (hFH : ∀ y ∈ U, F (H y) = y) (hHF : ∀ y ∈ Ω, H (F y) = y)
    (hHa : H a = a)
    (hFdet : ∀ y ∈ Ω, (fderiv ℝ F y).det ≠ 0)
    (hHdet : ∀ y ∈ U, (fderiv ℝ H y).det ≠ 0)
    (hFhalf : MapsTo F (Ω ∩ range J) T)
    (hside : ∀ y ∈ Ω, 0 < F y 0 ↔ 0 < y 0)
    (hhalf : ∀ y ∈ Ω, 0 ≤ F y 0 ↔ 0 ≤ y 0)
    {G K : E n → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j))
    (hGdet : ∀ y ∈ Ω, Matrix.det (pullChartMatrix F G y) ≠ 0)
    (hGsym : ∀ y ∈ Ω ∩ Pos, ∀ i j, pullChartMatrix F G y i j = pullChartMatrix F G y j i)
    (hGorth : ∀ y ∈ Ω ∩ Pos, ∀ i ≠ 0, pullChartMatrix F G y i 0 = 0)
    (hK : ∀ i j, LocalL2 T (fun y => K y i j))
    {V : Fin n → E n → ℝ} {D : Fin n → Fin n → E n → ℝ}
    (hV : ∀ i, LocalL2 (interior T) (V i))
    (hD : ∀ i a, WeakPartial (interior T) i (V a) (D i a))
    (hLie : ∀ᵐ x ∂volume.restrict (interior T), ∀ i j, K x i j = ∑ a,
      (V a x * partialD a (fun y => G y i j) x + G x a j * D i a x + G x i a * D j a x))
    {w : E n → ℝ} {Dw : Fin n → E n → ℝ}
    (hDw : ∀ i, WeakPartial T i w (Dw i))
    (hheight : ∀ y ∈ Ω ∩ Pos, pullChartField F V 0 y = w (F y)) :
    ∃ A : Set (E n), IsOpen A ∧ a ∈ A ∧
      (∀ i, LocalL2 (A ∩ T) (V i)) ∧ ∀ i a, LocalL2 (A ∩ T) (D i a) := by
  let ΩH := Ω ∩ range J
  have hΩH : RelOpen ΩH := ⟨Ω, hΩ, rfl⟩
  have hΩP : IsOpen (Ω ∩ Pos) := hΩ.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin n)).continuous)
  let W : Opens (E n) := ⟨interior T, isOpen_interior⟩
  let U₀ : Opens (E n) := ⟨Ω ∩ Pos, hΩP⟩
  have hFint : MapsTo F (U₀ : Set (E n)) (W : Set (E n)) := by
    intro x hx
    change F x ∈ interior T
    rw [interior_relOpen_eq_pos hT]
    exact ⟨hFhalf ⟨hx.1, mem_range_iff.2 hx.2.le⟩, (hside x hx.1).2 hx.2⟩
  let Gc : E n → Matrix (Fin n) (Fin n) ℝ := pullChartMatrix F G
  let Kc : E n → Matrix (Fin n) (Fin n) ℝ := pullChartMatrix F K
  let Vc := pullChartField F V
  let Dc := pullChartFieldDeriv F V D
  obtain ⟨hVc, hDc, hLc⟩ := pullChartField_lie (U := U₀) (W := W) hF (fun y hy => hFdet y hy.1)
    hFint (fun x hx y hy he =>
      (hHF x hx.1).symm.trans ((congrArg H he).trans (hHF y hy.1))) hG hV hD hLie
  have hKc (i j : Fin n) : LocalL2 ΩH (fun x => Kc x i j) :=
    pullChartMatrix_localL2 (S := ΩH) (T := T) hF (fun x hx => hFdet x hx.1) hFhalf hK i j
  have hGcm (i j : Fin n) : ContDiff ℝ ∞ (fun x => Gc x i j) :=
    pullChartMatrix_contDiff hF hG i j
  have horth (y : E n) (hy : y ∈ U₀) (i : Fin n) (hi : i ≠ 0) :
      Gc y 0 i = 0 ∧ Gc y i 0 = 0 :=
    ⟨(hGsym y hy 0 i).trans (hGorth y hy i hi), hGorth y hy i hi⟩
  have horthD (y : E n) (hy : y ∈ U₀) (i : Fin n) (hi : i ≠ 0) (j : Fin n) :
      partialD j (fun z => Gc z 0 i) y = 0 := by
    have he : (fun z => Gc z 0 i) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hΩP.mem_nhds hy] with z hz
      exact (horth z hz i hi).1
    simp [partialD, he.fderiv_eq]
  let d0 (i : Fin n) (x : E n) := ∑ j, (fderiv ℝ F x (axis i) j) * Dw j (F x)
  have h0Lp (i : Fin n) : LocalL2 ΩH (d0 i) := by
    refine LocalL2.sum _ fun j _ => ?_
    have hC : Continuous (fun x => fderiv ℝ F x (axis i) j) :=
      (EuclideanSpace.proj j).continuous.comp ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact LocalL2.smul_continuousOn (c := _) hC.continuousOn
      (localL2_comp_real (S := ΩH) (T := T) (hDw j).1 hF (fun x hx => hFdet x hx.1) hFhalf)
  have h0D (i : Fin n) : TauCeti.HasWeakLineDerivOn volume U₀ (Vc 0) (d0 i) (axis i) := by
    have h := hasWeakLineDerivOn_comp_axes_real (U := U₀) (V := W)
      (fun j => (hDw j).2) hF (fun x hx => hFdet x hx.1) hFint i
    exact h.congr_ae (ae_restrict_of_forall_mem hΩP.measurableSet fun x hx => (hheight x hx).symm)
  have heq0 (i : Fin n) : d0 i =ᵐ[volume.restrict (U₀ : Set (E n))] Dc i 0 := by
    apply (h0D i).ae_eq
    have h := (hDc i 0).2
    convert h using 2
    exact hΩP.interior_eq.symm
  obtain ⟨r, z, hr, haR, hbox⟩ := exists_normalBox_mem_subset_nhds ha (hΩ.mem_nhds haΩ)
  let P := Metric.ball z r
  let Pc := Metric.closedBall z r
  let R := normalBox (Ioo (-r) r) P
  let S := normalBox (Ioo 0 r) P
  let B := normalBox (Icc 0 r) Pc
  let L := normalBox (Icc (r / 2) r) Pc
  have hP : IsOpen P := Metric.isOpen_ball
  have hR : IsOpen R := isOpen_normalBox isOpen_Ioo hP
  have hS : IsOpen S := isOpen_normalBox isOpen_Ioo hP
  have hPc : IsCompact Pc := isCompact_closedBall z r
  have hB : IsCompact B := isCompact_normalBox isCompact_Icc hPc
  have hL : IsCompact L := isCompact_normalBox isCompact_Icc hPc
  have hBΩ : B ⊆ Ω := fun x hx => hbox
    ⟨⟨(neg_nonpos.mpr hr.le).trans hx.1.1, hx.1.2⟩, hx.2⟩
  have hBΩH : B ⊆ ΩH := fun x hx => ⟨hBΩ hx, mem_range_iff.2 hx.1.1⟩
  have hSB : S ⊆ B := fun _ hx => ⟨Ioo_subset_Icc_self hx.1, Metric.ball_subset_closedBall hx.2⟩
  have hS₀ : S ⊆ (U₀ : Set (E n)) := fun x hx => ⟨hBΩ (hSB hx), hx.1.1⟩
  have hL₀ : L ⊆ (U₀ : Set (E n)) := by
    intro x hx
    have hx₀ : r / 2 ≤ x 0 := hx.1.1
    have hpos : 0 < x 0 := (half_pos hr).trans_le hx₀
    exact ⟨hBΩ ⟨⟨hpos.le, hx.1.2⟩, hx.2⟩, hpos⟩
  have hsmeas : MeasurableSet S := hS.measurableSet
  have hRΩ : R ⊆ Ω := fun x hx => hbox ⟨Ioo_subset_Icc_self hx.1, Metric.ball_subset_closedBall hx.2⟩
  have hBand (i : Fin n) : MemLp (Vc i) 2
      (volume.restrict (normalBox (Ioo (r / 2) r) P)) :=
    (hVc i L hL₀ hL).mono_measure (Measure.restrict_mono
      (show normalBox (Ioo (r / 2) r) P ⊆ L from
        fun _ hx => ⟨Ioo_subset_Icc_self hx.1, Metric.ball_subset_closedBall hx.2⟩) le_rfl)
  have hD₀ (i : Fin n) : MemLp (Dc i 0) 2 (volume.restrict S) :=
    ((h0Lp i B hBΩH hB).mono_measure (Measure.restrict_mono hSB le_rfl)).ae_eq
      (ae_restrict_of_ae_restrict_of_subset hS₀ (heq0 i))
  have hK₂ (i j : Fin n) : MemLp (fun x => Kc x i j) 2 (volume.restrict S) :=
    (hKc i j B hBΩH hB).mono_measure (Measure.restrict_mono hSB le_rfl)
  have hDint (i a : Fin n) :
      TauCeti.HasWeakLineDerivOn volume ⟨S, hS⟩ (Vc a) (Dc i a) (axis i) := by
    exact (hDc i a).2.mono (fun x hx => by
      change x ∈ interior (U₀ : Set (E n))
      rw [U₀.isOpen.interior_eq]
      exact hS₀ hx)
  obtain ⟨χ, hχ, hχA, hχc, hχR, _⟩ :=
    SmoothDens.exists_cutoff isCompact_singleton hR (singleton_subset_iff.2 haR)
  have hχ₁ : ∀ᶠ x in 𝓝 a, χ x = 1 := by simpa using hχA
  obtain ⟨A, hAR, hAopen, haA⟩ := mem_nhds_iff.1 (inter_mem (hR.mem_nhds haR) hχ₁)
  have hAR' : A ⊆ R := fun x hx => (hAR hx).1
  have hχA' : EqOn χ 1 A := fun x hx => (hAR hx).2
  have hJet := memLp_lie_chart_jet hr hP hAopen hAR' hSB hB hχ hχc hχR hχA' hGcm
    (fun x hx => hGdet x (hBΩ hx)) hDint hBand hD₀ hK₂
    (ae_restrict_of_forall_mem hsmeas fun x hx => horth x (hS₀ hx))
    (ae_restrict_of_forall_mem hsmeas fun x hx => horthD x (hS₀ hx))
    (ae_restrict_of_forall_mem hsmeas fun x hx => hGsym x (hS₀ hx))
    (ae_restrict_of_ae_restrict_of_subset hS₀ hLc)
  let Ah := A ∩ range J
  have hAh : RelOpen Ah := ⟨A, hAopen, rfl⟩
  have hAhInt : interior Ah = A ∩ Pos := interior_inter_range hAopen
  have hAh₀ : interior Ah ⊆ (U₀ : Set (E n)) := by
    rw [hAhInt]
    exact inter_subset_inter (hAR'.trans hRΩ) subset_rfl
  have hVc' (i : Fin n) : LocalL2 Ah (Vc i) := by
    apply localL2_of_restrict_memLp
    rw [restrict_relOpen_eq_interior hAh, hAhInt]
    exact hJet.1 i
  have hDc' (i a : Fin n) : WeakPartial Ah i (Vc a) (Dc i a) := by
    refine ⟨localL2_of_restrict_memLp ?_, ?_⟩
    · rw [restrict_relOpen_eq_interior hAh, hAhInt]
      exact hJet.2 i a
    · exact (hDc i a).2.mono (fun x hx => by
        change x ∈ interior (U₀ : Set (E n))
        rw [U₀.isOpen.interior_eq]
        exact hAh₀ hx)
  let O := U ∩ H ⁻¹' A
  let T' := O ∩ T
  have hO : IsOpen O := hU.inter (hAopen.preimage hH.continuous)
  have hT' : RelOpen T' := by
    obtain ⟨T₀, hT₀, rfl⟩ := hT
    exact ⟨O ∩ T₀, hO.inter hT₀, (inter_assoc O T₀ (range J)).symm⟩
  have haO : a ∈ O := ⟨haU, by change H a ∈ A; rwa [hHa]⟩
  have hHhalf : MapsTo H T' Ah := by
    intro y hy
    have hyU : y ∈ U := hy.1.1
    refine ⟨hy.1.2, mem_range_iff.mpr ?_⟩
    apply (hhalf _ (hHmap hyU)).1
    rw [hFH y hyU]
    exact mem_range_iff.mp (hT.subset_range hy.2)
  have hHint : MapsTo H (interior T') (interior Ah) := by
    rw [interior_relOpen_eq_pos hT', hAhInt]
    intro y hy
    have hyU : y ∈ U := hy.1.1.1
    refine ⟨hy.1.1.2, (hside (H y) (hHmap hyU)).1 ?_⟩
    rw [hFH y hyU]
    exact hy.2
  obtain ⟨hback, hbackD⟩ := pullField_weakPartial_piece (S := T') (T := Ah)
    hH (fun y hy => hHdet y hy.1.1)
    hHhalf hHint hVc' hDc'
  have hback_eq (i : Fin n) : EqOn (pullChartField H Vc i) (V i) T' := by
    intro y hy
    have hyU : y ∈ U := hy.1.1
    have hyΩ : H y ∈ Ω := hHmap hyU
    have hFg : (fderiv ℝ F (H y)).comp (fderiv ℝ H y) = ContinuousLinearMap.id ℝ (E n) := by
      have he : F ∘ H =ᶠ[𝓝 y] id := by
        filter_upwards [hU.mem_nhds hyU] with x hx
        exact hFH x hx
      exact (((hF.differentiable (by simp) (H y)).hasFDerivAt.comp y
        (hH.differentiable (by simp) y).hasFDerivAt).congr_of_eventuallyEq he.symm).unique
          (hasFDerivAt_id y)
    have hVec := push_pullChartField (hHdet y hyU) Vc
    have hOrig := push_pullChartField (hFdet (H y) hyΩ) V
    rw [hFH y hyU] at hOrig
    have he := congrArg (fun u : E n => fderiv ℝ F (H y) u) hVec
    change ((fderiv ℝ F (H y)).comp (fderiv ℝ H y))
      (WithLp.toLp 2 (fun a => pullChartField H Vc a y)) = _ at he
    rw [hFg, ContinuousLinearMap.id_apply, hOrig] at he
    exact congrArg (fun u : E n => u i) he
  refine ⟨O, hO, haO, fun i => localL2_congr (hback i) (hback_eq i), fun i a => ?_⟩
  have hDback := (hbackD i a).2
  have hfix := hDback.congr_ae ((ae_restrict_mem isOpen_interior.measurableSet).mono
    fun y hy => hback_eq a (interior_subset hy))
  have hsub : interior T' ⊆ interior (interior T) := by
    rw [interior_interior]
    exact interior_mono (inter_subset_right : T' ⊆ T)
  have huniq := hfix.ae_eq ((hD i a).2.mono hsub)
  have huniq' : pullChartFieldDeriv H Vc Dc i a =ᵐ[volume.restrict T'] D i a := by
    rwa [restrict_relOpen_eq_interior hT']
  exact localL2_congr_restrict_ae (hbackD i a).1 huniq'

end LocalCalderon.Global.T12
