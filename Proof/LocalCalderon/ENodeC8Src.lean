module

public import Proof.LocalCalderon.ENodeC6Glue
public import Proof.LocalCalderon.ProductUCP
public import Proof.LocalCalderon.Inhomogeneous
import Mathlib

/-! # C8, inhomogeneity: weak solutions with a source

`WeakSrc L₁ L₂ src X H`: `A_{1,x} H = 0` and `A_{2,y}ᵀ H = src` weakly on `X`.  On subsets of the
separated part `UU U` of `U × U` this is `WeakMixed` (`weakMixed_iff_src`).  Differences of such
solutions are weak joint solutions (`weakSrc_sub`), which gives uniqueness by `productUCP`
(`weakSrc_unique`); they glue (`weakSrc_glue2`, `exists_weakSrc_glue_directed`).  Local particular
solutions exist near every separated pair (`exists_particular`, from C7 `inhomogeneous`), so local
propagation for the homogeneous system transfers to the inhomogeneous one
(`srcProp_of_jointProp`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8.Src
open Set MeasureTheory Filter Topology TopologicalSpace _root_.Metric
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21

variable {n : ℕ}

/-- `H ∈ L²_loc(X)` with `A_{1,x} H = 0` and `A_{2,y}ᵀ H = src` weakly on `X`. -/
def WeakSrc (L₁ L₂ : Op n) (src : P n → ℂ) (X : Set (P n)) (H : P n → ℂ) : Prop :=
  L2LocOn X H ∧ ∀ φ, TestOn X φ →
    (∫ p, H p * inX L₁.appT φ p = 0) ∧ (∫ p, H p * inY L₂.app φ p = ∫ p, src p * φ p)

/-- The separated part of `U × U`. -/
def UU (U : Opens (E n)) : Set (P n) := ((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag

theorem UU_open (U : Opens (E n)) : IsOpen (UU U) :=
  (U.isOpen.prod U.isOpen).inter isClosed_diagonal.isOpen_compl

theorem UU_sub (U : Opens (E n)) : UU U ⊆ (U : Set (E n)) ×ˢ (U : Set (E n)) := inter_subset_left

theorem weakMixed_iff_src {L₁ L₂ : Op n} {U : Opens (E n)} {B : (E n → ℂ) → E n → ℂ}
    {G src : P n → ℂ}
    (hGB : ∀ φ, TestOn (UU U) φ → ∫ p, G p * inY B φ p = ∫ p, src p * φ p)
    {X : Set (P n)} (hX : X ⊆ UU U) {H : P n → ℂ} :
    WeakMixed L₁ L₂ B X G H ↔ WeakSrc L₁ L₂ src X H := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun φ hφ => ?_⟩
    obtain ⟨a, b⟩ := h2 φ hφ
    exact ⟨a, b.trans (hGB φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hX⟩)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun φ hφ => ?_⟩
    obtain ⟨a, b⟩ := h2 φ hφ
    exact ⟨a, b.trans (hGB φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hX⟩).symm⟩

variable {L₁ L₂ : Op n} {U : Opens (E n)}

theorem testOn_mono {X Y : Set (P n)} {φ : P n → ℂ} (h : TestOn X φ) (hXY : X ⊆ Y) :
    TestOn Y φ := ⟨h.1, h.2.1, h.2.2.trans hXY⟩

theorem int_X (h₁ : L₁.Admissible U) {X : Set (P n)} (hX : X ⊆ UU U) {H : P n → ℂ}
    (hH : L2LocOn X H) {φ : P n → ℂ} (hφ : TestOn X φ) :
    Integrable (fun p => H p * inX L₁.appT φ p) := by
  have hg := Cross.goodX_appT h₁ U.isOpen φ hφ.1 hφ.2.1
    (hφ.2.2.trans (hX.trans ((UU_sub U).trans (prod_mono subset_rfl (subset_univ _)))))
  exact PG.integrable_mul_bdd hH hφ.2.1 hφ.2.2 hg.1 hg.2.1 hg.2.2

theorem int_Y (h₂ : L₂.Admissible U) {X : Set (P n)} (hX : X ⊆ UU U) {H : P n → ℂ}
    (hH : L2LocOn X H) {φ : P n → ℂ} (hφ : TestOn X φ) :
    Integrable (fun p => H p * inY L₂.app φ p) := by
  have hg := Cross.goodY_app h₂ U.isOpen φ hφ.1 hφ.2.1
    (hφ.2.2.trans (hX.trans ((UU_sub U).trans (prod_mono (subset_univ _) subset_rfl))))
  exact PG.integrable_mul_bdd hH hφ.2.1 hφ.2.2 hg.1 hg.2.1 hg.2.2

theorem int_src {X : Set (P n)} {s : P n → ℂ} (hs : L2LocOn X s) {φ : P n → ℂ}
    (hφ : TestOn X φ) : Integrable (fun p => s p * φ p) := by
  obtain ⟨C, hC⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  exact PG.integrable_mul_bdd hs hφ.2.1 hφ.2.2 hφ.1.continuous.aestronglyMeasurable
    ⟨C, Eventually.of_forall hC⟩ fun p hp => image_eq_zero_of_notMem_tsupport hp

theorem weakSrc_mono {src : P n → ℂ} {X Y : Set (P n)} {H : P n → ℂ}
    (h : WeakSrc L₁ L₂ src Y H) (hXY : X ⊆ Y) : WeakSrc L₁ L₂ src X H :=
  ⟨fun K hK hKc => h.1 K (hK.trans hXY) hKc, fun φ hφ => h.2 φ (testOn_mono hφ hXY)⟩

theorem weakSrc_sub (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {src : P n → ℂ}
    {X : Set (P n)} (hX : X ⊆ UU U) {H₁ H₂ : P n → ℂ} (hH₁ : WeakSrc L₁ L₂ src X H₁)
    (hH₂ : WeakSrc L₁ L₂ src X H₂) : WeakJoint L₁.appT L₂.app X (H₁ - H₂) := by
  refine ⟨fun K hK hKc => (hH₁.1 K hK hKc).sub (hH₂.1 K hK hKc), fun φ hφ => ?_⟩
  obtain ⟨a1, b1⟩ := hH₁.2 φ hφ
  obtain ⟨a2, b2⟩ := hH₂.2 φ hφ
  have e1 : (fun p => (H₁ - H₂) p * inX L₁.appT φ p) =
      fun p => H₁ p * inX L₁.appT φ p - H₂ p * inX L₁.appT φ p := by
    funext p; simp only [Pi.sub_apply]; ring
  have e2 : (fun p => (H₁ - H₂) p * inY L₂.app φ p) =
      fun p => H₁ p * inY L₂.app φ p - H₂ p * inY L₂.app φ p := by
    funext p; simp only [Pi.sub_apply]; ring
  rw [e1, e2, integral_sub (int_X h₁ hX hH₁.1 hφ) (int_X h₁ hX hH₂.1 hφ),
    integral_sub (int_Y h₂ hX hH₁.1 hφ) (int_Y h₂ hX hH₂.1 hφ), a1, a2, b1, b2]
  simp

theorem weakSrc_add (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {src : P n → ℂ}
    {X : Set (P n)} (hX : X ⊆ UU U) {H F : P n → ℂ} (hH : WeakSrc L₁ L₂ src X H)
    (hF : WeakJoint L₁.appT L₂.app X F) : WeakSrc L₁ L₂ src X (H + F) := by
  refine ⟨fun K hK hKc => (hH.1 K hK hKc).add (hF.1 K hK hKc), fun φ hφ => ?_⟩
  obtain ⟨a1, b1⟩ := hH.2 φ hφ
  obtain ⟨a2, b2⟩ := hF.2 φ hφ
  have e1 : (fun p => (H + F) p * inX L₁.appT φ p) =
      fun p => H p * inX L₁.appT φ p + F p * inX L₁.appT φ p := by
    funext p; simp only [Pi.add_apply]; ring
  have e2 : (fun p => (H + F) p * inY L₂.app φ p) =
      fun p => H p * inY L₂.app φ p + F p * inY L₂.app φ p := by
    funext p; simp only [Pi.add_apply]; ring
  rw [e1, e2, integral_add (int_X h₁ hX hH.1 hφ) (int_X h₁ hX hF.1 hφ),
    integral_add (int_Y h₂ hX hH.1 hφ) (int_Y h₂ hX hF.1 hφ), a1, a2, b1, b2]
  simp

theorem weakSrc_congr {src : P n → ℂ} {X : Set (P n)} {H H₀ : P n → ℂ}
    (hW : WeakSrc L₁ L₂ src X H) (he : H =ᵐ[volume.restrict X] H₀) :
    WeakSrc L₁ L₂ src X H₀ := by
  refine ⟨fun K hK hKc => (hW.1 K hK hKc).ae_eq (ae_restrict_of_ae_restrict_of_subset hK he),
    fun φ hφ => ?_⟩
  have h := (ae_restrict_iff' (isClosed_tsupport φ).measurableSet).1
    (ae_restrict_of_ae_restrict_of_subset hφ.2.2 he)
  obtain ⟨h1, h2⟩ := hW.2 φ hφ
  constructor
  · rw [← h1]
    apply integral_congr_ae
    filter_upwards [h] with p hp
    by_cases hps : p ∈ tsupport φ
    · simp [hp hps]
    · simp [Cross.appT_local L₁ (Cross.ev_slice_x hps), inX]
  · rw [← h2]
    apply integral_congr_ae
    filter_upwards [h] with p hp
    by_cases hps : p ∈ tsupport φ
    · simp [hp hps]
    · simp [Cross.app_local L₂ (Cross.ev_slice_y hps), inY]

/-- Uniqueness by `productUCP`. -/
theorem weakSrc_unique (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {src : P n → ℂ}
    {Ω : Set (P n)} (hΩ : IsOpen Ω) (hc : IsConnected Ω) (hΩU : Ω ⊆ UU U) {H₁ H₂ : P n → ℂ}
    (hH₁ : WeakSrc L₁ L₂ src Ω H₁) (hH₂ : WeakSrc L₁ L₂ src Ω H₂) {V : Set (P n)}
    (hV : IsOpen V) (hne : V.Nonempty) (hVΩ : V ⊆ Ω) (hag : H₁ =ᵐ[volume.restrict V] H₂) :
    H₁ =ᵐ[volume.restrict Ω] H₂ := by
  have hW := weakSrc_sub h₁ h₂ hΩU hH₁ hH₂
  have h0 : H₁ - H₂ =ᵐ[volume.restrict V] 0 := by
    filter_upwards [hag] with p hp; simp [hp]
  have := productUCP h₁ h₂ hΩ hc (hΩU.trans (UU_sub U)) hW hV hne hVΩ h0
  filter_upwards [this] with p hp
  exact sub_eq_zero.1 hp

/-! ### Splitting test functions and gluing -/

theorem exists_split {D₁ D₂ : Set (P n)} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) {φ : P n → ℂ}
    (hφ : TestOn (D₁ ∪ D₂) φ) :
    ∃ ψ η : P n → ℂ, TestOn D₁ ψ ∧ TestOn D₂ η ∧ ∀ p, φ p = ψ p + η p := by
  obtain ⟨hφs, hφc, hφK⟩ := hφ
  set K := tsupport φ with hKdef
  have hKc : IsCompact K := hφc
  set A := K \ D₂ with hAdef
  set B := K \ D₁ with hBdef
  have hA : IsCompact A := hKc.diff hD₂
  have hB : IsCompact B := hKc.diff hD₁
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro p hpA hpB
    rcases hφK hpA.1 with h | h
    · exact hpB.2 h
    · exact hpA.2 h
  obtain ⟨δ, hδ, hdis⟩ := hAB.exists_cthickenings hA hB.isClosed
  obtain ⟨χ, hχ, -, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (n := (⊤ : ℕ∞)) (isClosed_cthickening (E := B) (δ := δ))
    (isClosed_cthickening (E := A) (δ := δ)) hdis.symm
  set OA := thickening δ A with hOAdef
  set OB := thickening δ B with hOBdef
  have hOA : IsOpen OA := isOpen_thickening
  have hOB : IsOpen OB := isOpen_thickening
  have hχA : ∀ p ∈ OA, χ p = 1 := fun p hp =>
    (hχ1 p).1 (thickening_subset_cthickening _ _ hp)
  have hχB : ∀ p ∈ OB, χ p = 0 := fun p hp =>
    (hχ0 p).1 (thickening_subset_cthickening _ _ hp)
  have hAO : A ⊆ OA := self_subset_thickening hδ A
  have hBO : B ⊆ OB := self_subset_thickening hδ B
  set χc : P n → ℂ := fun p => ((χ p : ℝ) : ℂ) with hχcdef
  have hχc : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ
  set ψ : P n → ℂ := fun p => χc p * φ p with hψdef
  set η : P n → ℂ := fun p => (1 - χc p) * φ p with hηdef
  have hψs : ContDiff ℝ ∞ ψ := hχc.mul hφs
  have hηs : ContDiff ℝ ∞ η := (contDiff_const.sub hχc).mul hφs
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hηc : HasCompactSupport η := hφc.mul_left
  have hψK : tsupport ψ ⊆ K \ OB := by
    refine closure_minimal ?_ (hKc.isClosed.sdiff hOB)
    intro p hp
    obtain ⟨hχp, hφp⟩ := mul_ne_zero_iff.mp hp
    refine ⟨subset_closure (Function.mem_support.2 hφp), fun hpB => hχp ?_⟩
    simp [hχcdef, hχB p hpB]
  have hηK : tsupport η ⊆ K \ OA := by
    refine closure_minimal ?_ (hKc.isClosed.sdiff hOA)
    intro p hp
    obtain ⟨hχp, hφp⟩ := mul_ne_zero_iff.mp hp
    refine ⟨subset_closure (Function.mem_support.2 hφp), fun hpA => hχp ?_⟩
    simp [hχcdef, hχA p hpA]
  have hψD : tsupport ψ ⊆ D₁ := by
    intro p hp
    obtain ⟨hpK, hpB⟩ := hψK hp
    by_contra hD
    exact hpB (hBO ⟨hpK, hD⟩)
  have hηD : tsupport η ⊆ D₂ := by
    intro p hp
    obtain ⟨hpK, hpA⟩ := hηK hp
    by_contra hD
    exact hpA (hAO ⟨hpK, hD⟩)
  exact ⟨ψ, η, ⟨hψs, hψc, hψD⟩, ⟨hηs, hηc, hηD⟩, fun p => by simp only [hψdef, hηdef]; ring⟩

theorem inX_add (h₁ : L₁.Admissible U) {ψ η : P n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hη : ContDiff ℝ ∞ η) (hψU : tsupport ψ ⊆ (U : Set (E n)) ×ˢ univ)
    (hηU : tsupport η ⊆ (U : Set (E n)) ×ˢ univ) (p : P n) :
    inX L₁.appT (fun q => ψ q + η q) p = inX L₁.appT ψ p + inX L₁.appT η p := by
  have hcd : ContDiff ℝ ∞ fun x : E n => (x, p.2) := contDiff_id.prodMk contDiff_const
  by_cases hp : p.1 ∈ (U : Set (E n))
  · simp only [inX]
    exact C6.appT_add h₁ U.isOpen (hψ.comp hcd) (hη.comp hcd) hp
  · have hpψ : p ∉ tsupport ψ := fun h => hp (hψU h).1
    have hpη : p ∉ tsupport η := fun h => hp (hηU h).1
    have e1 := Cross.ev_slice_x hpψ
    have e2 := Cross.ev_slice_x hpη
    have e3 : ∀ᶠ z in 𝓝 p.1, ψ (z, p.2) + η (z, p.2) = 0 := by
      filter_upwards [e1, e2] with z h1 h2; simp [h1, h2]
    simp only [inX]
    rw [Cross.appT_local L₁ e1, Cross.appT_local L₁ e2, Cross.appT_local L₁ e3, add_zero]

theorem inY_add {ψ η : P n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hη : ContDiff ℝ ∞ η) (p : P n) :
    inY L₂.app (fun q => ψ q + η q) p = inY L₂.app ψ p + inY L₂.app η p := by
  have hcd : ContDiff ℝ ∞ fun y : E n => (p.1, y) := contDiff_const.prodMk contDiff_id
  simp only [inY]
  exact C6.app_add L₂ (hψ.comp hcd) (hη.comp hcd) p.2

theorem l2Loc_union2 {D₁ D₂ : Set (P n)} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) {H : P n → ℂ}
    (h1 : L2LocOn D₁ H) (h2 : L2LocOn D₂ H) : L2LocOn (D₁ ∪ D₂) H := by
  intro K hK hKc
  obtain ⟨Kf, hKf, hKfU, hKcov⟩ := hKc.finite_compact_cover (Finset.univ : Finset (Fin 2))
    ![D₁, D₂] (fun i _ => by fin_cases i <;> simp [hD₁, hD₂])
    (by
      intro p hp
      have := hK hp
      simp only [Finset.mem_univ, iUnion_true]
      rcases this with h | h
      · exact mem_iUnion.2 ⟨0, h⟩
      · exact mem_iUnion.2 ⟨1, h⟩)
  have e : K = Kf 0 ∪ Kf 1 := by
    rw [hKcov]; ext p; simp [Fin.exists_fin_two]
  have m0 := h1 (Kf 0) (hKfU 0) (hKf 0)
  have m1 := h2 (Kf 1) (hKfU 1) (hKf 1)
  rw [e]
  exact (m0.add_measure m1).mono_measure (Measure.restrict_union_le _ _)

theorem weakSrc_union2 (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {src : P n → ℂ}
    (hs : L2LocOn (UU U) src) {D₁ D₂ : Set (P n)} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hD₁U : D₁ ⊆ UU U) (hD₂U : D₂ ⊆ UU U) {H : P n → ℂ}
    (h1 : WeakSrc L₁ L₂ src D₁ H) (h2 : WeakSrc L₁ L₂ src D₂ H) :
    WeakSrc L₁ L₂ src (D₁ ∪ D₂) H := by
  refine ⟨l2Loc_union2 hD₁ hD₂ h1.1 h2.1, fun φ hφ => ?_⟩
  obtain ⟨ψ, η, hψ, hη, hsum⟩ := exists_split hD₁ hD₂ hφ
  have hφe : φ = fun q => ψ q + η q := funext hsum
  have hX1 : tsupport ψ ⊆ (U : Set (E n)) ×ˢ univ :=
    hψ.2.2.trans (hD₁U.trans ((UU_sub U).trans (prod_mono subset_rfl (subset_univ _))))
  have hX2 : tsupport η ⊆ (U : Set (E n)) ×ˢ univ :=
    hη.2.2.trans (hD₂U.trans ((UU_sub U).trans (prod_mono subset_rfl (subset_univ _))))
  have hs1 : L2LocOn D₁ src := fun K hK hKc => hs K (hK.trans hD₁U) hKc
  have hs2 : L2LocOn D₂ src := fun K hK hKc => hs K (hK.trans hD₂U) hKc
  obtain ⟨a1, b1⟩ := h1.2 ψ hψ
  obtain ⟨a2, b2⟩ := h2.2 η hη
  subst hφe
  constructor
  · have e : (fun p => H p * inX L₁.appT (fun q => ψ q + η q) p) =
        fun p => H p * inX L₁.appT ψ p + H p * inX L₁.appT η p := by
      funext p; rw [inX_add h₁ hψ.1 hη.1 hX1 hX2 p]; ring
    rw [e, integral_add (int_X h₁ hD₁U h1.1 hψ) (int_X h₁ hD₂U h2.1 hη), a1, a2, add_zero]
  · have e : (fun p => H p * inY L₂.app (fun q => ψ q + η q) p) =
        fun p => H p * inY L₂.app ψ p + H p * inY L₂.app η p := by
      funext p; rw [inY_add hψ.1 hη.1 p]; ring
    have e' : (fun p => src p * (fun q => ψ q + η q) p) =
        fun p => src p * ψ p + src p * η p := by
      funext p; simp only; ring
    rw [e, integral_add (int_Y h₂ hD₁U h1.1 hψ) (int_Y h₂ hD₂U h2.1 hη), b1, b2, e',
      integral_add (int_src hs1 hψ) (int_src hs2 hη)]

theorem weakSrc_glue2 (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {src : P n → ℂ}
    (hs : L2LocOn (UU U) src) {D₁ D₂ : Set (P n)} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hD₁U : D₁ ⊆ UU U) (hD₂U : D₂ ⊆ UU U) {F₁ F₂ : P n → ℂ}
    (h1 : WeakSrc L₁ L₂ src D₁ F₁) (h2 : WeakSrc L₁ L₂ src D₂ F₂)
    (hag : F₁ =ᵐ[volume.restrict (D₁ ∩ D₂)] F₂) :
    ∃ H : P n → ℂ, WeakSrc L₁ L₂ src (D₁ ∪ D₂) H ∧
      H =ᵐ[volume.restrict D₁] F₁ ∧ H =ᵐ[volume.restrict D₂] F₂ := by
  classical
  let H : P n → ℂ := fun p => if p ∈ D₁ then F₁ p else F₂ p
  have hH1 : H =ᵐ[volume.restrict D₁] F₁ :=
    (ae_restrict_iff' hD₁.measurableSet).2 (Eventually.of_forall fun p hp => by simp [H, hp])
  have hag' : ∀ᵐ p ∂(volume : Measure (P n)), p ∈ D₁ ∩ D₂ → F₁ p = F₂ p :=
    (ae_restrict_iff' (hD₁.inter hD₂).measurableSet).1 hag
  have hH2 : H =ᵐ[volume.restrict D₂] F₂ := by
    refine (ae_restrict_iff' hD₂.measurableSet).2 ?_
    filter_upwards [hag'] with p hp hp2
    by_cases hp1 : p ∈ D₁
    · simp [H, hp1, hp ⟨hp1, hp2⟩]
    · simp [H, hp1]
  exact ⟨H, weakSrc_union2 h₁ h₂ hs hD₁ hD₂ hD₁U hD₂U (weakSrc_congr h1 hH1.symm)
    (weakSrc_congr h2 hH2.symm), hH1, hH2⟩

theorem weakSrc_iUnion_directed {src : P n → ℂ} {D : ℕ → Set (P n)} (hD : ∀ k, IsOpen (D k))
    (hmono : Monotone D) {H : P n → ℂ} (h : ∀ k, WeakSrc L₁ L₂ src (D k) H) :
    WeakSrc L₁ L₂ src (⋃ k, D k) H := by
  refine ⟨fun K hK hKc => ?_, fun φ hφ => ?_⟩
  · obtain ⟨k, hk⟩ := hKc.elim_directed_cover D hD hK hmono.directed_le
    exact (h k).1 K hk hKc
  · obtain ⟨k, hk⟩ := hφ.2.1.elim_directed_cover D hD hφ.2.2 hmono.directed_le
    exact (h k).2 φ ⟨hφ.1, hφ.2.1, hk⟩

theorem exists_weakSrc_glue_directed {src : P n → ℂ} {D : ℕ → Set (P n)}
    (hD : ∀ k, IsOpen (D k)) (hmono : Monotone D) {F : ℕ → P n → ℂ}
    (hF : ∀ k, WeakSrc L₁ L₂ src (D k) (F k))
    (hag : ∀ j k, j ≤ k → F j =ᵐ[volume.restrict (D j)] F k) :
    ∃ H : P n → ℂ, WeakSrc L₁ L₂ src (⋃ k, D k) H ∧
      ∀ j, H =ᵐ[volume.restrict (D j)] F j := by
  classical
  let H : P n → ℂ := fun p => if h : ∃ j, p ∈ D j then F (Nat.find h) p else 0
  have hag' (j k : ℕ) : ∀ᵐ p ∂(volume.restrict (D j)), p ∈ D k → F k p = F j p := by
    by_cases hjk : j ≤ k
    · exact (hag j k hjk).mono fun _ h _ => h.symm
    · exact ae_restrict_of_ae ((ae_restrict_iff' (hD k).measurableSet).1
        (hag k j (le_of_not_ge hjk)))
  have hEq (j : ℕ) : H =ᵐ[volume.restrict (D j)] F j := by
    filter_upwards [ae_restrict_mem (hD j).measurableSet, ae_all_iff.2 (hag' j)] with p hp hp'
    have h : ∃ k, p ∈ D k := ⟨j, hp⟩
    change (if h : ∃ k, p ∈ D k then F (Nat.find h) p else 0) = F j p
    rw [dif_pos h]
    exact hp' _ (Nat.find_spec h)
  exact ⟨H, weakSrc_iUnion_directed hD hmono fun k => weakSrc_congr (hF k) (hEq k).symm, hEq⟩

/-! ### Local particular solutions and transfer of local propagation -/

theorem exists_particular (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {src : P n → ℂ}
    (hs : L2LocOn (UU U) src)
    (hsA : ∀ φ, TestOn (UU U) φ → ∫ p, src p * inX L₁.appT φ p = 0)
    {p₀ : P n} (hp₀ : p₀ ∈ UU U) :
    ∃ V : Set (P n), IsOpen V ∧ p₀ ∈ V ∧ V ⊆ UU U ∧ ∃ Lk : P n → ℂ, WeakSrc L₁ L₂ src V Lk := by
  obtain ⟨⟨hx₀, hy₀⟩, hne⟩ := hp₀
  have hD : 0 < dist p₀.1 p₀.2 := dist_pos.2 hne
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 U.isOpen _ hx₀
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.1 U.isOpen _ hy₀
  set ε := min ε₁ ε₂ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hcb₁ : closedBall p₀.1 ε ⊆ U := (closedBall_subset_ball (by
    simp only [hεdef]; linarith [min_le_left ε₁ ε₂, lt_min hε₁ hε₂])).trans hb₁
  have hcb₂ : closedBall p₀.2 ε ⊆ U := (closedBall_subset_ball (by
    simp only [hεdef]; linarith [min_le_right ε₁ ε₂, lt_min hε₁ hε₂])).trans hb₂
  set K := closedBall p₀.1 ε ∪ closedBall p₀.2 ε
  have hK : IsCompact K := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hKU : K ⊆ U := union_subset hcb₁ hcb₂
  obtain ⟨r₀, hr₀, hinh⟩ := inhomogeneous h₁ h₂ hK hKU
  set r := min (r₀ / 2) (min ε (dist p₀.1 p₀.2 / 4)) with hrdef
  have hr : 0 < r := lt_min (by positivity) (lt_min hε (by positivity))
  have hrr₀ : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrε : r ≤ ε := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrD : r ≤ dist p₀.1 p₀.2 / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hdisj : Disjoint (closedBall p₀.1 r) (closedBall p₀.2 r) :=
    closedBall_disjoint_closedBall (by linarith)
  have hsep : closedBall p₀.1 r ×ˢ closedBall p₀.2 r ⊆ UU U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨⟨hcb₁ (closedBall_subset_closedBall hrε hx),
      hcb₂ (closedBall_subset_closedBall hrε hy)⟩, ?_⟩
    intro hxy
    have hxy' : x = y := hxy
    exact (Set.disjoint_left.1 hdisj hx) (hxy' ▸ hy)
  set V := ball p₀.1 r ×ˢ ball p₀.2 r
  have hVsub : V ⊆ closedBall p₀.1 r ×ˢ closedBall p₀.2 r :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  have hsV : MemLp src 2 (volume.restrict V) :=
    (hs _ hsep ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).mono_measure
      (Measure.restrict_mono hVsub le_rfl)
  have hO : IsOpen (ball p₀.1 r) := isOpen_ball
  have hOK : ball p₀.1 r ⊆ K :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall hrε).trans subset_union_left)
  have hyK : p₀.2 ∈ K := Or.inr (mem_closedBall_self hε.le)
  have hcl : Disjoint (closure (ball p₀.1 r)) (closedBall p₀.2 r) :=
    hdisj.mono_left (closure_ball_subset_closedBall)
  obtain ⟨Lk, hLk, hLkeq⟩ := hinh (ball p₀.1 r) p₀.2 r hO hOK hyK hr hrr₀ hcl src hsV
    (fun φ hφ => hsA φ (testOn_mono hφ (hVsub.trans hsep)))
  refine ⟨V, isOpen_ball.prod isOpen_ball, ⟨mem_ball_self hr, mem_ball_self hr⟩,
    hVsub.trans hsep, Lk, fun K' hK' _ => hLk.mono_measure (Measure.restrict_mono hK' le_rfl),
    hLkeq⟩

/-- Local propagation for weak joint solutions from the side `S` at `p₀` (the form of
`prop_germ` and of `band_gluing`'s `hloc`). -/
def JointProp (L₁ L₂ : Op n) (p₀ : P n) (S : Set (P n)) : Prop :=
  ∀ N₀ ∈ 𝓝 p₀, ∃ N ∈ 𝓝 p₀, N ⊆ N₀ ∧ ∀ F : P n → ℂ,
    WeakJoint L₁.appT L₂.app (interior N₀ ∩ S) F →
    ∃ F' : P n → ℂ, WeakJoint L₁.appT L₂.app (interior N) F' ∧
      F' =ᵐ[volume.restrict (interior N ∩ S)] F

/-- The same with a source. -/
def SrcProp (L₁ L₂ : Op n) (src : P n → ℂ) (p₀ : P n) (S : Set (P n)) : Prop :=
  ∀ N₀ ∈ 𝓝 p₀, ∃ N ∈ 𝓝 p₀, N ⊆ N₀ ∧ ∀ F : P n → ℂ,
    WeakSrc L₁ L₂ src (interior N₀ ∩ S) F →
    ∃ F' : P n → ℂ, WeakSrc L₁ L₂ src (interior N) F' ∧
      F' =ᵐ[volume.restrict (interior N ∩ S)] F

/-- **Subtraction of a local particular solution** (TeX end of Section `sec_cross`):
local propagation for the homogeneous system gives it with the source. -/
theorem srcProp_of_jointProp (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {src : P n → ℂ}
    (hs : L2LocOn (UU U) src)
    (hsA : ∀ φ, TestOn (UU U) φ → ∫ p, src p * inX L₁.appT φ p = 0)
    {p₀ : P n} (hp₀ : p₀ ∈ UU U) {S : Set (P n)} (hJ : JointProp L₁ L₂ p₀ S) :
    SrcProp L₁ L₂ src p₀ S := by
  obtain ⟨V, hV, hpV, hVU, Lk, hLk⟩ := exists_particular h₁ h₂ hs hsA hp₀
  intro N₀ hN₀
  obtain ⟨N, hN, hNsub, hext⟩ := hJ (N₀ ∩ V) (inter_mem hN₀ (hV.mem_nhds hpV))
  refine ⟨N, hN, hNsub.trans inter_subset_left, fun F hF => ?_⟩
  set D := interior (N₀ ∩ V) ∩ S
  have hDV : D ⊆ V := inter_subset_left.trans (interior_subset.trans inter_subset_right)
  have hDN : D ⊆ interior N₀ ∩ S :=
    inter_subset_inter_left _ (interior_mono inter_subset_left)
  have hW : WeakJoint L₁.appT L₂.app D (F - Lk) :=
    weakSrc_sub h₁ h₂ (hDV.trans hVU) (weakSrc_mono hF hDN) (weakSrc_mono hLk hDV)
  obtain ⟨F', hF', hag⟩ := hext (F - Lk) hW
  have hNV : interior N ⊆ V := interior_subset.trans (hNsub.trans inter_subset_right)
  refine ⟨Lk + F', weakSrc_add h₁ h₂ (hNV.trans hVU) (weakSrc_mono hLk hNV) hF', ?_⟩
  filter_upwards [hag] with p hp
  simp [hp]

end LocalCalderon.Thm21.Geom.C8.Src
