module

public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.PropGermJoint
public import Proof.LocalCalderon.Thm21CrossOps
import Mathlib

/-! # C6, part 1: gluing weak joint solutions

Two weak joint solutions that agree on the overlap of their (open) domains glue to a weak joint
solution on the union, provided one of the domains lies in `U₁ ×ˢ U₂` where the operators are
admissible.  The proof splits a test function by a smooth cutoff, which is legitimate because
`L.appT` is additive on smooth functions near points of `U₁`.  Increasing unions need no cutoff. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.C6
open Set MeasureTheory Filter Topology TopologicalSpace Metric
open scoped ContDiff
open LocalCalderon.Thm21

variable {n : ℕ}

theorem appT_congr (L : Op n) {v w : E n → ℂ} {x : E n} (h : v =ᶠ[𝓝 x] w) :
    L.appT v x = L.appT w x := by
  have hm : ∀ B : E n → ℂ, (fun z => B z * v z) =ᶠ[𝓝 x] (fun z => B z * w z) := fun B => by
    filter_upwards [h] with z hz
    simp [hz]
  unfold Op.appT d2 d1
  have e1 : ∀ i, fderiv ℝ (fun z => L.b z i * v z) x = fderiv ℝ (fun z => L.b z i * w z) x :=
    fun i => (hm _).fderiv_eq
  have e2 : ∀ i k, fderiv ℝ (fun z => fderiv ℝ (fun z => L.a z i k * v z) z (axis k)) x =
      fderiv ℝ (fun z => fderiv ℝ (fun z => L.a z i k * w z) z (axis k)) x := fun i k => by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(hm (fun z => L.a z i k)).eventuallyEq_nhds] with z hz
    rw [hz.fderiv_eq]
  simp [e1, e2, h.self_of_nhds]

theorem d1_add {f g : E n → ℂ} {x : E n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    d1 (fun z => f z + g z) i x = d1 f i x + d1 g i x := by
  unfold d1
  rw [fderiv_fun_add hf hg]
  rfl

theorem d2_add {f g : E n → ℂ} {x : E n} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (i k : Fin n) : d2 (fun z => f z + g z) i k x = d2 f i k x + d2 g i k x := by
  unfold d2
  have h1 : (fun z => fderiv ℝ (fun z => f z + g z) z (axis k)) =ᶠ[𝓝 x]
      fun z => fderiv ℝ f z (axis k) + fderiv ℝ g z (axis k) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz hgz
    rw [fderiv_fun_add (hfz.differentiableAt (by norm_num)) (hgz.differentiableAt (by norm_num))]
    rfl
  have hdf : DifferentiableAt ℝ (fun z => fderiv ℝ f z (axis k)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hdg : DifferentiableAt ℝ (fun z => fderiv ℝ g z (axis k)) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  rw [h1.fderiv_eq, fderiv_fun_add hdf hdg]
  rfl

theorem appT_add {L : Op n} {Ω : Set (E n)} (hL : L.Admissible Ω) (hΩ : IsOpen Ω)
    {v w : E n → ℂ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) {x : E n} (hx : x ∈ Ω) :
    L.appT (fun z => v z + w z) x = L.appT v x + L.appT w x := by
  obtain ⟨ha, hb, -, -⟩ := hL
  have key : ∀ B : E n → ℂ, ContDiffOn ℝ ∞ B Ω →
      ContDiffAt ℝ 2 (fun z => B z * v z) x ∧ ContDiffAt ℝ 2 (fun z => B z * w z) x := by
    intro B hB
    have hBx : ContDiffAt ℝ ∞ B x := hB.contDiffAt (hΩ.mem_nhds hx)
    exact ⟨(hBx.mul hv.contDiffAt).of_le (by norm_cast),
      (hBx.mul hw.contDiffAt).of_le (by norm_cast)⟩
  unfold Op.appT
  have h2 : ∀ i k, d2 (fun z => L.a z i k * (v z + w z)) i k x =
      d2 (fun z => L.a z i k * v z) i k x + d2 (fun z => L.a z i k * w z) i k x := fun i k => by
    have := d2_add (key _ (ha i k)).1 (key _ (ha i k)).2 i k
    simpa only [mul_add] using this
  have h1 : ∀ i, d1 (fun z => L.b z i * (v z + w z)) i x =
      d1 (fun z => L.b z i * v z) i x + d1 (fun z => L.b z i * w z) i x := fun i => by
    have := d1_add ((key _ (hb i)).1.differentiableAt (by norm_num))
      ((key _ (hb i)).2.differentiableAt (by norm_num)) i
    simpa only [mul_add] using this
  simp only [h2, h1, Finset.sum_add_distrib]
  ring

theorem app_add (L : Op n) {v w : E n → ℂ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (x : E n) : L.app (fun z => v z + w z) x = L.app v x + L.app w x := by
  have hv1 : Differentiable ℝ v := hv.differentiable (by simp)
  have hw1 : Differentiable ℝ w := hw.differentiable (by simp)
  have hv2 : Differentiable ℝ (fderiv ℝ v) := (hv.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp)
  have hw2 : Differentiable ℝ (fderiv ℝ w) := (hw.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp)
  have e1 : fderiv ℝ (fun z => v z + w z) = fun z => fderiv ℝ v z + fderiv ℝ w z := by
    funext z; rw [fderiv_fun_add (hv1 z) (hw1 z)]
  have e2 : fderiv ℝ (fderiv ℝ (fun z => v z + w z)) =
      fun z => fderiv ℝ (fderiv ℝ v) z + fderiv ℝ (fderiv ℝ w) z := by
    rw [e1]; funext z; rw [fderiv_fun_add (hv2 z) (hw2 z)]
  unfold Op.app Op.jet
  rw [e2, e1]
  simp only [add_apply, mul_add, Finset.sum_add_distrib]
  ring


/-- Weak joint solutions are stable under a.e. equality on the (open or arbitrary) domain. -/
theorem wj_congr {L₁ L₂ : Op n} {X : Set (P n)} {F F₀ : P n → ℂ}
    (hW : WeakJoint L₁.appT L₂.app X F) (he : F =ᵐ[volume.restrict X] F₀) :
    WeakJoint L₁.appT L₂.app X F₀ := by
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

theorem weakJoint_mono' {L₁ L₂ : Op n} {X Y : Set (P n)} {F : P n → ℂ}
    (hW : WeakJoint L₁.appT L₂.app Y F) (hXY : X ⊆ Y) : WeakJoint L₁.appT L₂.app X F :=
  PG.weakJoint_mono hW hXY

theorem weakJoint_union2 {L₁ L₂ : Op n} {U₁ U₂ : Opens (E n)} (h₁ : L₁.Admissible U₁)
    (h₂ : L₂.Admissible U₂) {D₁ D₂ : Set (P n)} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₂ ⊆ (U₁ : Set (E n)) ×ˢ (U₂ : Set (E n))) {H : P n → ℂ}
    (h1 : WeakJoint L₁.appT L₂.app D₁ H) (h2 : WeakJoint L₁.appT L₂.app D₂ H) :
    WeakJoint L₁.appT L₂.app (D₁ ∪ D₂) H := by
  classical
  refine ⟨?_, ?_⟩
  · intro K hK hKc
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
    have m0 := h1.1 (Kf 0) (hKfU 0) (hKf 0)
    have m1 := h2.1 (Kf 1) (hKfU 1) (hKf 1)
    rw [e]
    exact (m0.add_measure m1).mono_measure (Measure.restrict_union_le _ _)
  · intro φ hφ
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
      have := hφK hpA.1
      rcases this with h | h
      · exact hpB.2 h
      · exact hpA.2 h
    obtain ⟨δ, hδ, hdis⟩ := hAB.exists_cthickenings hA hB.isClosed
    obtain ⟨χ, hχ, hχr, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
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
    have hψt : TestOn D₁ ψ := ⟨hψs, hψc, hψD⟩
    have hηt : TestOn D₂ η := ⟨hηs, hηc, hηD⟩
    have hφsl : ∀ p : P n, ∀ x : E n, φ (x, p.2) = ψ (x, p.2) + η (x, p.2) := by
      intro p x; simp only [hψdef, hηdef]; ring
    have hφsl' : ∀ p : P n, ∀ y : E n, φ (p.1, y) = ψ (p.1, y) + η (p.1, y) := by
      intro p y; simp only [hψdef, hηdef]; ring
    have hX : ∀ p : P n, inX L₁.appT φ p = inX L₁.appT ψ p + inX L₁.appT η p := by
      intro p
      have hc : Continuous fun x : E n => (x, p.2) := continuous_id.prodMk continuous_const
      have hcd : ContDiff ℝ ∞ fun x : E n => (x, p.2) := contDiff_id.prodMk contDiff_const
      by_cases hpK : p ∈ K
      · by_cases hpA : p ∈ OA
        · have hev : ∀ᶠ x in 𝓝 p.1, (x, p.2) ∈ OA :=
            (hOA.preimage hc).mem_nhds (by simpa using hpA)
          have e1 : (fun x => φ (x, p.2)) =ᶠ[𝓝 p.1] fun x => ψ (x, p.2) := by
            filter_upwards [hev] with x hx
            simp [hψdef, hχcdef, hχA _ hx]
          have e2 : ∀ᶠ x in 𝓝 p.1, η (x, p.2) = 0 := by
            filter_upwards [hev] with x hx
            simp [hηdef, hχcdef, hχA _ hx]
          simp only [inX]
          rw [Cross.appT_local L₁ e2, add_zero]
          exact appT_congr L₁ e1
        · by_cases hpB : p ∈ OB
          · have hev : ∀ᶠ x in 𝓝 p.1, (x, p.2) ∈ OB :=
              (hOB.preimage hc).mem_nhds (by simpa using hpB)
            have e1 : (fun x => φ (x, p.2)) =ᶠ[𝓝 p.1] fun x => η (x, p.2) := by
              filter_upwards [hev] with x hx
              simp [hηdef, hχcdef, hχB _ hx]
            have e2 : ∀ᶠ x in 𝓝 p.1, ψ (x, p.2) = 0 := by
              filter_upwards [hev] with x hx
              simp [hψdef, hχcdef, hχB _ hx]
            simp only [inX]
            rw [Cross.appT_local L₁ e2, zero_add]
            exact appT_congr L₁ e1
          · have hpD : p ∈ D₂ := by
              rcases hφK hpK with h | h
              · by_contra hD2
                exact hpA (hAO ⟨hpK, hD2⟩) |>.elim
              · exact h
            have hp1 : p.1 ∈ (U₁ : Set (E n)) := (hsub hpD).1
            simp only [inX]
            rw [show (fun x => φ (x, p.2)) = fun x => ψ (x, p.2) + η (x, p.2) from
              funext fun x => hφsl p x]
            exact appT_add h₁ U₁.isOpen (hψs.comp hcd) (hηs.comp hcd) hp1
      · have h0 : ∀ q : P n → ℂ, tsupport q ⊆ K → inX L₁.appT q p = 0 := fun q hq =>
          Cross.appT_local L₁ (Cross.ev_slice_x fun h => hpK (hq h))
        rw [h0 φ subset_rfl, h0 ψ (hψK.trans sdiff_subset), h0 η (hηK.trans sdiff_subset), add_zero]
    have hY : ∀ p : P n, inY L₂.app φ p = inY L₂.app ψ p + inY L₂.app η p := by
      intro p
      have hcd : ContDiff ℝ ∞ fun y : E n => (p.1, y) := contDiff_const.prodMk contDiff_id
      simp only [inY]
      rw [show (fun y => φ (p.1, y)) = fun y => ψ (p.1, y) + η (p.1, y) from
        funext fun y => hφsl' p y]
      exact app_add L₂ (hψs.comp hcd) (hηs.comp hcd) p.2
    have hηX := Cross.goodX_appT h₁ U₁.isOpen η hηs hηc
      (hηD.trans (hsub.trans (prod_mono subset_rfl (subset_univ _))))
    have hηY := Cross.goodY_app h₂ U₂.isOpen η hηs hηc
      (hηD.trans (hsub.trans (prod_mono (subset_univ _) subset_rfl)))
    have iX : Integrable (fun p => H p * inX L₁.appT η p) :=
      PG.integrable_mul_bdd h2.1 hηc hηD hηX.1 hηX.2.1 hηX.2.2
    have iY : Integrable (fun p => H p * inY L₂.app η p) :=
      PG.integrable_mul_bdd h2.1 hηc hηD hηY.1 hηY.2.1 hηY.2.2
    constructor
    · have e0 := (h2.2 η hηt).1
      have e1 := (h1.2 ψ hψt).1
      by_cases hψint : Integrable (fun p => H p * inX L₁.appT ψ p)
      · have : (fun p => H p * inX L₁.appT φ p) =
            fun p => H p * inX L₁.appT ψ p + H p * inX L₁.appT η p := by
          funext p; rw [hX p]; ring
        rw [this, integral_add hψint iX, e0, e1, add_zero]
      · apply integral_undef
        intro hφint
        apply hψint
        refine (hφint.sub iX).congr (Eventually.of_forall fun p => ?_)
        simp only [Pi.sub_apply, hX p]
        ring
    · have e0 := (h2.2 η hηt).2
      have e1 := (h1.2 ψ hψt).2
      by_cases hψint : Integrable (fun p => H p * inY L₂.app ψ p)
      · have : (fun p => H p * inY L₂.app φ p) =
            fun p => H p * inY L₂.app ψ p + H p * inY L₂.app η p := by
          funext p; rw [hY p]; ring
        rw [this, integral_add hψint iY, e0, e1, add_zero]
      · apply integral_undef
        intro hφint
        apply hψint
        refine (hφint.sub iY).congr (Eventually.of_forall fun p => ?_)
        simp only [Pi.sub_apply, hY p]
        ring

theorem glue2 {L₁ L₂ : Op n} {U₁ U₂ : Opens (E n)} (h₁ : L₁.Admissible U₁)
    (h₂ : L₂.Admissible U₂) {D₁ D₂ : Set (P n)} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₂ ⊆ (U₁ : Set (E n)) ×ˢ (U₂ : Set (E n))) {F₁ F₂ : P n → ℂ}
    (h1 : WeakJoint L₁.appT L₂.app D₁ F₁) (h2 : WeakJoint L₁.appT L₂.app D₂ F₂)
    (hag : F₁ =ᵐ[volume.restrict (D₁ ∩ D₂)] F₂) :
    ∃ H : P n → ℂ, WeakJoint L₁.appT L₂.app (D₁ ∪ D₂) H ∧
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
  have w1 : WeakJoint L₁.appT L₂.app D₁ H := wj_congr h1 hH1.symm
  have w2 : WeakJoint L₁.appT L₂.app D₂ H := wj_congr h2 hH2.symm
  exact ⟨H, weakJoint_union2 h₁ h₂ hD₁ hD₂ hsub w1 w2, hH1, hH2⟩

theorem weakJoint_iUnion_directed {L₁ L₂ : Op n} {D : ℕ → Set (P n)} (hD : ∀ k, IsOpen (D k))
    (hmono : Monotone D) {H : P n → ℂ} (h : ∀ k, WeakJoint L₁.appT L₂.app (D k) H) :
    WeakJoint L₁.appT L₂.app (⋃ k, D k) H := by
  refine ⟨fun K hK hKc => ?_, fun φ hφ => ?_⟩
  · obtain ⟨k, hk⟩ := hKc.elim_directed_cover D hD hK hmono.directed_le
    exact (h k).1 K hk hKc
  · obtain ⟨k, hk⟩ := hφ.2.1.elim_directed_cover D hD hφ.2.2 hmono.directed_le
    exact (h k).2 φ ⟨hφ.1, hφ.2.1, hk⟩

/-- Gluing of an increasing sequence of compatible weak joint solutions. -/
theorem exists_glue_directed {L₁ L₂ : Op n} {D : ℕ → Set (P n)} (hD : ∀ k, IsOpen (D k))
    (hmono : Monotone D) {F : ℕ → P n → ℂ} (hF : ∀ k, WeakJoint L₁.appT L₂.app (D k) (F k))
    (hag : ∀ j k, j ≤ k → F j =ᵐ[volume.restrict (D j)] F k) :
    ∃ H : P n → ℂ, WeakJoint L₁.appT L₂.app (⋃ k, D k) H ∧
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
  refine ⟨H, weakJoint_iUnion_directed hD hmono fun k => wj_congr (hF k) (hEq k).symm, hEq⟩

end LocalCalderon.Thm21.C6
