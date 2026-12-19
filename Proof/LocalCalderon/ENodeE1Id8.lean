module
public import Proof.LocalCalderon.ENodeE1Id7
public import Proof.LocalCalderon.ENodeE1Kernel
import Mathlib

/-! # E1: the identity `A_{2,y}ᵀ(θH') - B_yᵀG = R₂`

For tests `φ` on the inner tube, `∫ θH' A₂φ = ∫ G B(θφ) + ∫ F₂ φ` (`e12_ident8`), and
`∫ G Bφ = ∫ G B(θφ) + ∫_{y ∈ Y°} G B((1-θ)φ)` (`e12_split_B`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
  LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

theorem e12_pd_zero_of_ev {f : P n → ℂ} {p : P n} (h : f =ᶠ[𝓝 p] 0) (s : Fin n ⊕ Fin n) :
    pd f s p = 0 := (e12_pd_ev_zero h s).self_of_nhds

theorem e12_pd2_zero_of_ev {f : P n → ℂ} {p : P n} (h : f =ᶠ[𝓝 p] 0) (s t : Fin n ⊕ Fin n) :
    pd (pd f t) s p = 0 := e12_pd_zero_of_ev (e12_pd_ev_zero h t) s

theorem e12_inY_app_zero (L : Op n) {ψ : P n → ℂ} (hψ : ContDiff ℝ ∞ ψ) {p : P n}
    (h : ψ =ᶠ[𝓝 p] 0) : inY L.app ψ p = 0 := by
  rw [e12_inY_app L hψ p]
  simp [e12J, e12_pd_zero_of_ev h, e12_pd2_zero_of_ev h, h.self_of_nhds]

/-- `B_y` in product coordinates. -/
theorem e12_inYB (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ}
    {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) {ψ : P n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (p : P n) :
    inY S.B ψ p = -(∑ i, ∑ k, c2 p.2 i k * pd (pd ψ (Sum.inr k)) (Sum.inr i) p) +
      ∑ i, c1 p.2 i * pd ψ (Sum.inr i) p + c0 p.2 * ψ p := by
  rcases p with ⟨x, y⟩
  have hφp : ContDiffAt ℝ 2 ψ (x, y) := hψ.contDiffAt.of_le (by simp)
  have hsl : ContDiff ℝ ∞ (fun y' => ψ (x, y')) := hψ.comp (contDiff_const.prodMk contDiff_id)
  show S.B (fun y' => ψ (x, y')) y = _
  rw [hB.1 _ hsl y]
  simp only [d2_slice_snd hφp, d1_slice_snd (hφp.differentiableAt (by norm_num))]

theorem e12_inYB_zero (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) {ψ : P n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) {p : P n} (h : ψ =ᶠ[𝓝 p] 0) : inY S.B ψ p = 0 := by
  rw [e12_inYB S hB hψ p]
  simp [e12_pd_zero_of_ev h, e12_pd2_zero_of_ev h, h.self_of_nhds]

theorem e12_inYB_add (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) {φ ψ : P n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (p : P n) :
    inY S.B φ p = inY S.B ψ p + inY S.B (fun q => φ q - ψ q) p := by
  have hd : ContDiff ℝ ∞ (fun q => φ q - ψ q) := hφ.sub hψ
  rw [e12_inYB S hB hφ p, e12_inYB S hB hψ p, e12_inYB S hB hd p]
  have h1 : ∀ s, pd (fun q => φ q - ψ q) s p = pd φ s p - pd ψ s p := fun s => by
    unfold pd
    rw [show (fun q => φ q - ψ q) = φ - ψ from rfl,
      fderiv_sub (hφ.differentiable (by simp) p) (hψ.differentiable (by simp) p)]
    rfl
  have h2 : ∀ s t, pd (pd (fun q => φ q - ψ q) t) s p = pd (pd φ t) s p - pd (pd ψ t) s p := by
    intro s t
    have hev : pd (fun q => φ q - ψ q) t = fun q => pd φ t q - pd ψ t q := by
      funext q
      unfold pd
      rw [show (fun q => φ q - ψ q) = φ - ψ from rfl,
        fderiv_sub (hφ.differentiable (by simp) q) (hψ.differentiable (by simp) q)]
      rfl
    rw [hev]
    unfold pd
    have hdφ : ContDiff ℝ ∞ (fun q => fderiv ℝ φ q (dirv t)) :=
      (hφ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hdψ : ContDiff ℝ ∞ (fun q => fderiv ℝ ψ q (dirv t)) :=
      (hψ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    rw [show (fun q => fderiv ℝ φ q (dirv t) - fderiv ℝ ψ q (dirv t)) =
        (fun q => fderiv ℝ φ q (dirv t)) - (fun q => fderiv ℝ ψ q (dirv t)) from rfl,
      fderiv_sub (hdφ.differentiable (by simp) p) (hdψ.differentiable (by simp) p)]
    rfl
  simp only [h1, h2, mul_sub, Finset.sum_sub_distrib]
  ring

theorem e12_pd_contDiff {ψ : P n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (s : Fin n ⊕ Fin n) :
    ContDiff ℝ ∞ (pd ψ s) := by
  unfold pd; exact (hψ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem e12_pd_tsupport {ψ : P n → ℂ} (s : Fin n ⊕ Fin n) : tsupport (pd ψ s) ⊆ tsupport ψ := by
  unfold pd; exact tsupport_fderiv_apply_subset ℝ _

theorem e12_pd_hasCompactSupport {ψ : P n → ℂ} (hψ : HasCompactSupport ψ) (s : Fin n ⊕ Fin n) :
    HasCompactSupport (pd ψ s) := by
  unfold pd; exact hψ.fderiv_apply (𝕜 := ℝ) _

/-- `G Bψ` is integrable for tests `ψ` on `Ω × Ω` (the diagonal included). -/
theorem e12_G_inYB_integrable (hn : 2 ≤ n) (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) {ψ : P n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n))) :
    Integrable (fun p => S.G p * inY S.B ψ p) := by
  have hT : ∀ (c : E n → ℂ), L2Loc (S.C.Ω : Set (E n)) c → ∀ g : P n → ℂ, ContDiff ℝ ∞ g →
      HasCompactSupport g → tsupport g ⊆ tsupport ψ →
      Integrable (fun p => S.G p * (c p.2 * g p)) := fun c hc g hg hgc hgs =>
    e12_G_mul_integrable hn S.adm₁ S.green hc hg.continuous hgc (hgs.trans hψs)
  have e : (fun p => S.G p * inY S.B ψ p) = fun p =>
      -(∑ i, ∑ k, S.G p * (c2 p.2 i k * pd (pd ψ (Sum.inr k)) (Sum.inr i) p)) +
        ∑ i, S.G p * (c1 p.2 i * pd ψ (Sum.inr i) p) + S.G p * (c0 p.2 * ψ p) := by
    funext p
    rw [e12_inYB S hB hψ p]
    simp only [mul_add, mul_neg, Finset.mul_sum]
  rw [e]
  refine ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_).neg.add
    (integrable_finsetSum _ fun i _ => ?_)).add ?_
  · exact hT _ (hB.2.1 i k) _ (e12_pd_contDiff (e12_pd_contDiff hψ _) _)
      (e12_pd_hasCompactSupport (e12_pd_hasCompactSupport hψc _) _)
      ((e12_pd_tsupport _).trans (e12_pd_tsupport _))
  · exact hT _ (hB.2.2.1 i) _ (e12_pd_contDiff hψ _) (e12_pd_hasCompactSupport hψc _)
      (e12_pd_tsupport _)
  · exact hT _ hB.2.2.2.1 _ hψ hψc subset_rfl

/-- Splitting `B_yᵀG` with the cutoff. -/
theorem e12_split_B (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s : ℝ}
    (hreg : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) (e12Z S.C)) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) {φ : P n → ℂ}
    (hφ : TestOn S.C.innerTube φ) :
    ∫ p, S.G p * inY S.B φ p =
      (∫ p, S.G p * inY S.B (fun q => e12Th S.C θ₀ m s q * φ q) p) +
        ∫ p in {p : P n | p.2 ∈ interior S.C.Y},
          S.G p * inY S.B (fun q => (1 - (S.C.cut θ₀ m s q : ℂ)) * φ q) p := by
  have hV := e12_innerTube_sub S.C
  have hψ : ContDiff ℝ ∞ (fun q => e12Th S.C θ₀ m s q * φ q) :=
    e12_contDiff_mul (e12_Vs_open S.C) (e12_Th_contDiffOn S.C hreg) hφ.1 (hφ.2.2.trans hV)
  have hχ : ContDiff ℝ ∞ (fun q => (1 - (S.C.cut θ₀ m s q : ℂ)) * φ q) := by
    have : (fun q => (1 - (S.C.cut θ₀ m s q : ℂ)) * φ q) =
        fun q => φ q - e12Th S.C θ₀ m s q * φ q := by
      funext q; simp only [e12Th]; ring
    rw [this]; exact hφ.1.sub hψ
  have hsub : tsupport φ ⊆ (S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n)) :=
    hφ.2.2.trans (hV.trans (e12_Vs_sub S.C))
  have hψs : tsupport (fun q => e12Th S.C θ₀ m s q * φ q) ⊆ tsupport φ :=
    tsupport_mul_subset_right
  have hχs : tsupport (fun q => (1 - (S.C.cut θ₀ m s q : ℂ)) * φ q) ⊆ tsupport φ :=
    tsupport_mul_subset_right
  have i1 := e12_G_inYB_integrable hn S hB hψ hφ.2.1.mul_left (hψs.trans hsub)
  have i2 := e12_G_inYB_integrable hn S hB hχ hφ.2.1.mul_left (hχs.trans hsub)
  have hzero : ∀ p, p ∉ {p : P n | p.2 ∈ interior S.C.Y} →
      S.G p * inY S.B (fun q => (1 - (S.C.cut θ₀ m s q : ℂ)) * φ q) p = 0 := by
    intro p hp
    have hpφ : p ∉ tsupport (fun q => (1 - (S.C.cut θ₀ m s q : ℂ)) * φ q) := fun h =>
      hp (hφ.2.2 (hχs h)).1
    rw [e12_inYB_zero S hB hχ (notMem_tsupport_iff_eventuallyEq.mp hpφ), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_add i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  rw [e12_inYB_add S hB hφ.1 hψ p, mul_add]
  congr 3
  funext q; simp only [e12Th]; ring

/-- The `y`-commutator error `F₂`. -/
def e12F2 (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (H' : P n → ℂ)
    (DH : P n → P n →L[ℝ] ℂ) : P n → ℂ :=
  e12F (fun q => S.L₂.a q.2) (fun q => S.L₂.b q.2) Sum.inr (e12Th S.C θ₀ m s) H' DH

theorem e12_L2_coeff (S : Setting n) :
    (∀ i k, ContDiffOn ℝ ∞ (fun p : P n => S.L₂.a p.2 i k) (e12Vs S.C)) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun p : P n => S.L₂.b p.2 i) (e12Vs S.C)) :=
  ⟨fun i k => (S.adm₂.1 i k).comp contDiff_snd.contDiffOn fun _ hp =>
      S.C.Y_sub_Ω (interior_subset hp.2),
    fun i => (S.adm₂.2.1 i).comp contDiff_snd.contDiffOn fun _ hp =>
      S.C.Y_sub_Ω (interior_subset hp.2)⟩

/-- The slices of a function supported in `X` are supported in the slices of `X`. -/
theorem e12_tsupport_slice_snd {ψ : P n → ℂ} (x : E n) :
    tsupport (fun y => ψ (x, y)) ⊆ {y | (x, y) ∈ tsupport ψ} := by
  refine closure_minimal (fun y hy => subset_tsupport ψ hy) ?_
  exact (isClosed_tsupport ψ).preimage (continuous_const.prodMk continuous_id)

/-- **Identity (8)** before masking. -/
theorem e12_ident8 (S : Setting n) {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hreg : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) (e12Z S.C)) {N : Set (P n)} {H' : P n → ℂ}
    (hext : S.ExtAt m s N H') {DH : P n → P n →L[ℝ] ℂ}
    (hD : TauCeti.HasWeakFDerivOn volume ⟨N ∩ e12Vs S.C, hext.1.inter (e12_Vs_open S.C)⟩ H' DH)
    (hL : ∀ Q ⊆ N ∩ e12Vs S.C, IsCompact Q →
      MemLp H' 2 (volume.restrict Q) ∧ MemLp DH 2 (volume.restrict Q))
    (hWO : WeakMixed S.L₁ S.L₂ S.B (N ∩ e12Vs S.C) S.G H')
    {φ : P n → ℂ} (hφ : TestOn S.C.innerTube φ) :
    Integrable (fun p => S.Kker θ₀ m s H' p * inY S.L₂.app φ p) ∧
    ∫ p, S.Kker θ₀ m s H' p * inY S.L₂.app φ p =
      (∫ p, S.G p * inY S.B (fun q => e12Th S.C θ₀ m s q * φ q) p) +
        ∫ p, e12F2 S θ₀ m s H' DH p * φ p := by
  have hO : IsOpen (N ∩ e12Vs S.C) := hext.1.inter (e12_Vs_open S.C)
  have hBO : e12Bd S.C m s ⊆ N ∩ e12Vs S.C := fun p hp =>
    ⟨hext.2.1 (e12_Bd_props S.C hs hsmall hp).1, e12_Bd_sub_Vs S.C hs hsmall hp⟩
  obtain ⟨ha, hb⟩ := e12_L2_coeff S
  have hψ : ContDiff ℝ ∞ (fun q => e12Th S.C θ₀ m s q * φ q) :=
    e12_contDiff_mul (e12_Vs_open S.C) (e12_Th_contDiffOn S.C hreg) hφ.1
      (hφ.2.2.trans (e12_innerTube_sub S.C))
  have hψs : tsupport (fun q => e12Th S.C θ₀ m s q * φ q) ⊆ N ∩ e12Vs S.C := fun p hp =>
    ⟨hext.2.1 (e12_tsupport_Thφ hθ S.C hs hsmall hφ.2.2 hp).1,
      (e12_tsupport_Thφ hθ S.C hs hsmall hφ.2.2 hp).2⟩
  have hψc : HasCompactSupport (fun q => e12Th S.C θ₀ m s q * φ q) := hφ.2.1.mul_left
  -- `A₂` agrees with the transpose of `Lt A₂` on these tests
  have hLt := Lt_admissible S.C.Ω.isOpen S.adm₂
  have hconv : ∀ p, inY S.L₂.app (fun q => e12Th S.C θ₀ m s q * φ q) p =
      inY (Lt S.L₂).appT (fun q => e12Th S.C θ₀ m s q * φ q) p := by
    intro p
    show S.L₂.app _ p.2 = (Lt S.L₂).appT _ p.2
    refine (Op.appT_Lt S.L₂ S.C.Ω.isOpen S.adm₂.1 S.adm₂.2.1
      (v := fun y => e12Th S.C θ₀ m s (p.1, y) * φ (p.1, y))
      (hψ.comp (contDiff_const.prodMk contDiff_id)) ?_ p.2).symm
    intro y hy
    have := hψs (e12_tsupport_slice_snd p.1 hy)
    exact S.C.Y_sub_Ω (interior_subset this.2.2)
  have hint : Integrable (fun p => H' p * inY S.L₂.app (fun q => e12Th S.C θ₀ m s q * φ q) p) := by
    simp only [hconv]
    exact PU.integrable_inY (Lt S.L₂) S.C.Ω.isOpen hLt.1 hLt.2.1 hLt.2.2.1
      (fun Q hQ hQc => (hL Q hQ hQc).1) hψ hψc hψs fun p hp =>
        S.C.Y_sub_Ω (interior_subset (hψs hp).2.2)
  have hW := (hWO.2 _ ⟨hψ, hψc, hψs⟩).2
  have key := e12_ident hO (e12_Vs_open S.C) hBO ha hb (T := inY S.L₂.app)
    (c := fun q => S.L₂.c q.2)
    (fun ψ hψ p _ => e12_inY_app S.L₂ hψ p)
    (fun ψ hψ p h => e12_inY_app_zero S.L₂ hψ h)
    (e12_Th_contDiffOn S.C hreg) (fun p hp hpD => e12_Th_loc hθ S.C hs hsmall hp hpD)
    hD (e12_locInt_of_l2 hO fun Q hQ hQc => (hL Q hQ hQc).1)
    (e12_locInt_apply hO fun Q hQ hQc => (hL Q hQ hQc).2) hφ.1 hφ.2.1
    (hφ.2.2.trans (e12_innerTube_sub S.C)) hint
  rw [hW] at key
  exact key

end LocalCalderon.Thm21.E12
