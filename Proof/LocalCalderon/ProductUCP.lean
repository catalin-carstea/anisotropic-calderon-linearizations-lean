module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.ProductUCPInt
public import Proof.LocalCalderon.InteriorH2
public import Proof.LocalCalderon.UCP
import Mathlib

/-! Node A2 of the Theorem 2.1 design: unique continuation for the elliptic sum
`L_{1,x}ᵀ + L_{2,y}` on a connected open set of the product (TeX 652–655, 2479–2481).
Route: divide each equation by its principal multiplier (`Nrm`), write the transpose of `L₂` as
an operator (`Lt`), form the block operator `SumOp` on `E (n+n) ≃ P n`, apply `interiorH2` and
`weakUCP`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21.PU
open scoped ContDiff Topology

variable {n : ℕ}

theorem tsupport_slice_snd_subset {φ : P n → ℂ} (x : E n) :
    tsupport (fun y : E n => φ (x, y)) ⊆ {y | (x, y) ∈ tsupport φ} := by
  refine closure_minimal ?_ (isClosed_tsupport φ |>.preimage (by fun_prop : Continuous
    fun y : E n => (x, y)))
  intro y hy
  exact subset_closure hy

theorem testTransport {Ω : Set (P n)} {φ' : E (n + n) → ℂ} (h : ContDiff ℝ ∞ φ')
    (hc : HasCompactSupport φ') (hs : tsupport φ' ⊆ (pe n).symm ⁻¹' Ω) :
    TestOn Ω (φ' ∘ (pe n)) := by
  refine ⟨h.comp (pe n).contDiff, hc.comp_homeomorph (pe n).toHomeomorph, ?_⟩
  have h1 : tsupport (φ' ∘ (pe n)) ⊆ (pe n) ⁻¹' tsupport φ' := by
    refine closure_minimal ?_ ((isClosed_tsupport φ').preimage (pe n).continuous)
    intro p hp
    exact subset_closure (by simpa [Function.mem_support] using hp)
  intro p hp
  have := hs (h1 hp)
  simpa using this

/-- A2. Unique continuation for the elliptic sum `L_{1,x} + L_{2,y}ᵀ` on a connected open set
of the product (TeX 652–655, 2479–2481).  Reduces to `weakUCP (2n)` after division by the
principal multipliers, joint `H²_loc` regularity and `E n × E n ≃ E (2n)`. -/
theorem productUCP {L₁ L₂ : Op n} {U₁ U₂ : Opens (E n)} (h₁ : L₁.Admissible U₁)
    (h₂ : L₂.Admissible U₂) {Ω : Set (P n)} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hsub : Ω ⊆ (U₁ : Set (E n)) ×ˢ (U₂ : Set (E n))) {F : P n → ℂ}
    (hF : WeakJoint L₁.appT L₂.app Ω F) {V : Set (P n)} (hV : IsOpen V) (hne : V.Nonempty)
    (hVΩ : V ⊆ Ω) (h0 : F =ᵐ[volume.restrict V] 0) : F =ᵐ[volume.restrict Ω] 0 := by
  have hU₁ : IsOpen (U₁ : Set (E n)) := U₁.isOpen
  have hU₂ : IsOpen (U₂ : Set (E n)) := U₂.isOpen
  obtain ⟨κ₁, hκ₁, hκ₁0, ha₁, hb₁, hc₁, m₁, hm₁, hN₁⟩ := Nrm_data h₁
  obtain ⟨κ₂, hκ₂, hκ₂0, ha₂, hb₂, hc₂, m₂, hm₂, hN₂⟩ := Nrm_data (Lt_admissible hU₂ h₂)
  set N₁ : Op n := Nrm κ₁ L₁ with hN₁def
  set N₂ : Op n := Nrm κ₂ (Lt L₂) with hN₂def
  -- the open set in `E (n+n)`
  set Ω' : Set (E (n + n)) := (pe n).symm ⁻¹' Ω with hΩ'def
  have hΩ'o : IsOpen Ω' := hΩ.preimage (pe n).symm.continuous
  have hΩ₁ : ∀ w ∈ Ω', proj1 w ∈ (U₁ : Set (E n)) := fun w hw => (hsub hw).1
  have hΩ₂ : ∀ w ∈ Ω', proj2 w ∈ (U₂ : Set (E n)) := fun w hw => (hsub hw).2
  obtain ⟨hSa, hSb, hSc⟩ := SumOp_smooth N₁ N₂ hΩ₁ hΩ₂ ha₁ hb₁ hc₁ ha₂ hb₂ hc₂
  obtain ⟨m, hm, ham⟩ := SumOp_elliptic N₁ N₂ m₁ m₂ hΩ₁ hΩ₂ hm₁ hm₂ hN₁ hN₂
  set S : Op (n + n) := SumOp N₁ N₂ with hSdef
  have hSadm : S.Admissible Ω' :=
    ⟨hSa, hSb, hSc, fun _ => 1, m, contDiff_const.contDiffOn, fun _ _ => one_ne_zero, hm,
      fun w hw => by rw [ham w hw, one_smul]⟩
  have hemb : MeasurableEmbedding (pe n) := (pe n).toHomeomorph.measurableEmbedding
  have hembs : MeasurableEmbedding (pe n).symm := (pe n).symm.toHomeomorph.measurableEmbedding
  -- transport of `F`
  set F' : E (n + n) → ℂ := fun w => F ((pe n).symm w) with hF'def
  have hL2 : L2Loc Ω' F' := by
    intro K hKΩ hKc
    have hK'c : IsCompact ((pe n).symm '' K) := hKc.image (pe n).symm.continuous
    have hK'Ω : (pe n).symm '' K ⊆ Ω := by
      rintro _ ⟨w, hw, rfl⟩; exact hKΩ hw
    have h1 := hF.1 _ hK'Ω hK'c
    have hmp := pe_symm_measurePreserving.restrict_preimage_emb hembs ((pe n).symm '' K)
    rw [(pe n).symm.injective.preimage_image] at hmp
    exact h1.comp_measurePreserving hmp
  have hf0 : L2Loc Ω' (fun _ : E (n + n) => (0 : ℂ)) := fun K _ _ => MemLp.zero
  have hvws : VeryWeakSol S Ω' F' (fun _ => 0) := by
    refine ⟨hL2, ?_⟩
    intro φ' hφ' hφ'c hφ's
    simp only [zero_mul, integral_zero]
    set φ : P n → ℂ := φ' ∘ (pe n) with hφdef
    have hφeq : φ' = φ ∘ (pe n).symm := by
      funext w; simp [hφdef]
    have hT : TestOn Ω φ := testTransport (Ω := Ω) hφ' hφ'c hφ's
    obtain ⟨hφ, hφc, hφs⟩ := hT
    have hs1 : ∀ p ∈ tsupport φ, p.1 ∈ (U₁ : Set (E n)) := fun p hp => (hsub (hφs hp)).1
    have hs2 : ∀ p ∈ tsupport φ, p.2 ∈ (U₂ : Set (E n)) := fun p hp => (hsub (hφs hp)).2
    -- pointwise identity
    have hpt : ∀ p, S.appT φ' (pe n p) = inX N₁.appT φ p + inY N₂.appT φ p := by
      intro p
      by_cases hp : p ∈ tsupport φ
      · rw [hφeq]
        exact sum_appT_main N₁ N₂ hU₁ hU₂ ha₁ hb₁ ha₂ hb₂ hφ (hs1 p hp) (hs2 p hp)
      · obtain ⟨z1, z2, z3⟩ := sum_appT_zero N₁ N₂ (notMem_tsupport_iff_eventuallyEq.mp hp)
        rw [hφeq, z1, z2, z3]; simp
    -- the two equations
    set ψ₁ : P n → ℂ := fun p => (κ₁ p.1)⁻¹ * φ p with hψ₁
    set ψ₂ : P n → ℂ := fun p => (κ₂ p.2)⁻¹ * φ p with hψ₂
    have hψ₁t : TestOn Ω ψ₁ := by
      have hO : IsOpen (Prod.fst ⁻¹' (U₁ : Set (E n)) : Set (P n)) := hU₁.preimage continuous_fst
      refine ⟨contDiff_inv_mul (κ := fun p : P n => κ₁ p.1) hO
        (hκ₁.comp contDiff_fst.contDiffOn (fun q hq => hq)) (fun q hq => hκ₁0 _ hq) hφ
        (fun p hp => hs1 p hp), hφc.mul_left, ?_⟩
      exact (tsupport_mul_subset_right).trans hφs
    have hψ₂t : TestOn Ω ψ₂ := by
      have hO : IsOpen (Prod.snd ⁻¹' (U₂ : Set (E n)) : Set (P n)) := hU₂.preimage continuous_snd
      refine ⟨contDiff_inv_mul (κ := fun p : P n => κ₂ p.2) hO
        (hκ₂.comp contDiff_snd.contDiffOn (fun q hq => hq)) (fun q hq => hκ₂0 _ hq) hφ
        (fun p hp => hs2 p hp), hφc.mul_left, ?_⟩
      exact (tsupport_mul_subset_right).trans hφs
    have eX : ∀ p, inX N₁.appT φ p = inX L₁.appT ψ₁ p := by
      intro p
      simp only [inX]
      rw [hN₁def, Nrm_appT]
    have eY : ∀ p, inY N₂.appT φ p = inY L₂.app ψ₂ p := by
      intro p
      obtain ⟨x, y⟩ := p
      simp only [inY]
      rw [hN₂def, Nrm_appT]
      have hv : ContDiff ℝ ∞ (fun y' : E n => φ (x, y')) :=
        hφ.comp (contDiff_const.prodMk contDiff_id)
      have hvs : tsupport (fun y' : E n => (φ (x, y'))) ⊆ (U₂ : Set (E n)) := fun y' hy' =>
        hs2 _ (tsupport_slice_snd_subset x hy')
      have := Op.appT_Lt L₂ hU₂ h₂.1 h₂.2.1
        (contDiff_inv_mul (κ := κ₂) hU₂ hκ₂ hκ₂0 hv hvs)
        (fun y' hy' => hvs ((tsupport_mul_subset_right) hy')) y
      exact this
    have iX := integrable_inX N₁ hU₁ ha₁ hb₁ hc₁ hF.1 hφ hφc hφs hs1
    have iY := integrable_inY N₂ hU₂ ha₂ hb₂ hc₂ hF.1 hφ hφc hφs hs2
    have e0 := (hF.2 ψ₁ hψ₁t).1
    have e1 := (hF.2 ψ₂ hψ₂t).2
    calc ∫ w, F' w * S.appT φ' w
        = ∫ p, F' (pe n p) * S.appT φ' (pe n p) :=
          (pe_measurePreserving.integral_comp hemb (fun w => F' w * S.appT φ' w)).symm
      _ = ∫ p, (F p * inX N₁.appT φ p + F p * inY N₂.appT φ p) := by
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          simp only [hF'def, ContinuousLinearEquiv.symm_apply_apply, hpt p, mul_add]
      _ = (∫ p, F p * inX N₁.appT φ p) + ∫ p, F p * inY N₂.appT φ p := integral_add iX iY
      _ = 0 := by
          have a1 : ∫ p, F p * inX N₁.appT φ p = ∫ p, F p * inX L₁.appT ψ₁ p := by
            simp only [eX]
          have a2 : ∫ p, F p * inY N₂.appT φ p = ∫ p, F p * inY L₂.app ψ₂ p := by
            simp only [eY]
          rw [a1, a2, e0, e1, add_zero]
  obtain ⟨Du, D2u, hH2, hjet⟩ := interiorH2 (n + n) S ⟨Ω', hΩ'o⟩ hSadm F' (fun _ => 0) hf0 hvws
  -- connectedness and the open subset
  have hΩ'eq : Ω' = (pe n) '' Ω := by
    ext w
    constructor
    · intro hw; exact ⟨(pe n).symm w, hw, by simp⟩
    · rintro ⟨p, hp, rfl⟩; simpa [hΩ'def] using hp
  have hconn : IsConnected Ω' := by
    rw [hΩ'eq]; exact hc.image _ (pe n).continuous.continuousOn
  have hndop : ∀ᵐ x ∂(volume.restrict Ω'), ndOp m S.b S.c F' Du D2u x = 0 := by
    filter_upwards [hjet, ae_restrict_mem hΩ'o.measurableSet] with x hx hxΩ
    have e : ∀ i k, S.a x i k = ((m x i k : ℝ) : ℂ) := fun i k => by
      rw [ham x hxΩ]; rfl
    simp only [Op.jet, e] at hx
    exact hx
  have hV'o : IsOpen ((pe n).symm ⁻¹' V) := hV.preimage (pe n).symm.continuous
  have hV'ne : ((pe n).symm ⁻¹' V).Nonempty := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨pe n v, by simpa using hv⟩
  have hV'Ω : (pe n).symm ⁻¹' V ⊆ Ω' := Set.preimage_mono hVΩ
  have h0' : F' =ᵐ[volume.restrict ((pe n).symm ⁻¹' V)] 0 := by
    have hmp := pe_symm_measurePreserving.restrict_preimage_emb hembs V
    exact hmp.quasiMeasurePreserving.ae_eq_comp h0
  have hres := weakUCP (n + n) ⟨Ω', hΩ'o⟩ hconn m S.b S.c hm hSb hSc F' Du D2u hH2 hndop
    _ hV'o hV'ne hV'Ω h0'
  have hmp := pe_measurePreserving.restrict_preimage_emb hemb Ω'
  have hpre : (pe n) ⁻¹' Ω' = Ω := by
    ext p; simp [hΩ'def]
  rw [hpre] at hmp
  have := hmp.quasiMeasurePreserving.ae_eq_comp hres
  filter_upwards [this] with p hp
  simpa [hF'def] using hp

end LocalCalderon.Thm21
