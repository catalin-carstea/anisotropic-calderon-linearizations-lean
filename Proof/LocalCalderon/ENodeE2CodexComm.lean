module

public import Proof.LocalCalderon.ENodeE2CodexGerms
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.E2Codex

open Set MeasureTheory Filter TopologicalSpace
open LocalCalderon.Thm21.E12 LocalCalderon.Thm21.Geom
open scoped ENNReal ContDiff Topology

variable {n : ℕ}

def commBulk (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ)
    (R₁ R₂ F : P n → ℂ) (p : P n) : ℂ :=
  R₂ p * inX S.L₁.appT F p -
    S.G p * inY S.B (fun q => (1 - (S.C.cut θ₀ m s q : ℂ)) * inX S.L₁.appT F q) p -
    R₁ p * inY S.L₂.app F p

def commDiag (S : Setting n) (F : P n → ℂ) (x : E n) : ℂ :=
  inY S.B F (x, x)

theorem tensor_cut_smooth (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s : ℝ}
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {ψ φ : E n → ℂ} (hφ : Cross.TestFn (interior S.C.Y) φ) (x : E n) :
    ContDiff ℝ ∞ (fun y => (1 - (S.C.cut θ₀ m s (x, y) : ℂ)) *
      inX S.L₁.appT (fun p => ψ p.1 * φ p.2) (x, y)) := by
  have hF : ContDiff ℝ ∞ (fun y => e3F S.C θ₀ m s φ (x, y)) :=
    (e3F_contDiff S.C θ₀ m s hcut hφ.1 hφ.2.2).comp (contDiff_const.prodMk contDiff_id)
  simp_rw [Cross.inX_tensor (Cross.goodOp_appT S.adm₁ S.C.Ω.isOpen).cmul ψ φ]
  convert hF.mul (contDiff_const (c := S.L₁.appT ψ x)) using 1
  funext y
  simp only [e3F]
  ring

theorem tensor_integrands (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) {ψ φ : E n → ℂ}
    (hψ : Cross.TestFn (S.C.Ω : Set (E n)) ψ) (hφ : Cross.TestFn (interior S.C.Y) φ) :
    Integrable (commBulk S θ₀ m s R₁ R₂ (fun p => ψ p.1 * φ p.2)) ∧
    Integrable (commDiag S (fun p => ψ p.1 * φ p.2)) ∧
    (∫ p, commBulk S θ₀ m s R₁ R₂ (fun p => ψ p.1 * φ p.2) p) =
      S.R2pair θ₀ m s R₂ (fun p => S.L₁.appT ψ p.1 * φ p.2) -
        (∫ p, R₁ p * (ψ p.1 * S.L₂.app φ p.2)) ∧
    (∫ x, commDiag S (fun p => ψ p.1 * φ p.2) x) = ∫ x, ψ x * S.B φ x := by
  let a := S.L₁.appT ψ
  let b := S.L₂.app φ
  let Q := tsupport φ
  let β := e3β S θ₀ m s φ
  let Z := filledBand S.C m s Q
  have hQΩ : Q ⊆ S.C.Ω := hφ.2.2.trans (interior_subset.trans S.C.Y_sub_Ω)
  have hφΩ : Cross.TestFn (S.C.Ω : Set (E n)) φ := ⟨hφ.1, hφ.2.1, hQΩ⟩
  have hZc : IsCompact Z := filledBand_compact S.C hsmall hφ.2.1 (hφ.2.2.trans interior_subset)
  have hZT : Z ⊆ S.C.innerTube := filledBand_subset S.C hsmall hφ.2.2
  obtain ⟨K, hK, hKΩ, hfar⟩ := e12_far S.C
  have hZA : Z ⊆ K ×ˢ Q := fun p hp =>
    ⟨hfar p.2 (interior_subset (hZT hp).1) p.1
      ((hZT hp).2.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith [S.C.R_pos])).2 (by linarith [S.C.R_pos]))),
      hp.1⟩
  have gT := Cross.goodOp_appT S.adm₁ S.C.Ω.isOpen
  have gB := Cross.goodOp_app S.adm₂ S.C.Ω.isOpen
  obtain ⟨Mφ, hMφ⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  obtain ⟨Mb, hMb⟩ := gB.bdd φ hφΩ
  have hψK := e3_memLp_contOn hψ.1.continuous.continuousOn hK (subset_univ K)
  have haL := e3_memLp_cpt gT hψ hK
  have i₁ : Integrable (fun p => R₁ p * (ψ p.1 * b p.2)) :=
    e3_integrable_prod hφ.2.1 hZA (hE.2.2.1 Z hZT hZc) (gB.meas φ hφΩ) hMb
      (fun p hR hb => ⟨by
        by_contra hy
        exact hb (gB.zero φ hφΩ p.2 hy), (hE.1 p hR).2.2.2⟩) hψK
  have i₂ : Integrable (fun p => R₂ p * (a p.1 * φ p.2)) :=
    e3_integrable_prod hφ.2.1 hZA (hE.2.2.2.1 Z hZT hZc)
      hφ.1.continuous.aestronglyMeasurable (ae_of_all _ hMφ)
      (fun p hR hb => ⟨subset_tsupport _ hb, (hE.2.1 p hR).2.2.2⟩) haL
  have hfar' : ∀ y ∈ S.C.Y, ∀ x, S.C.ed y x < ENNReal.ofReal (2 * S.C.R) → x ∈ K := by
    intro y hy x hx
    rw [S.C.enode_ed_symm] at hx
    exact hfar y hy x hx
  obtain ⟨hβ0, ⟨M, hM, hβM⟩, hβm⟩ :=
    e3_beta_smooth S hB θ₀ m s hcut hsmall hK hKΩ hfar' hφ.1 hφ.2.1 hφ.2.2
  have hβsupp : ∀ p : P n, β p ≠ 0 → p.1 ∈ K ∧ p.2 ∈ Q := by
    intro p hp
    have he : p ∈ e3Z S.C m s K Q := by
      by_contra hn
      exact hp (hβ0 p hn)
    exact he.1
  have iβ : Integrable (fun p => S.G p * (a p.1 * β p)) :=
    e3_int_Gab hn S hB hK hKΩ hφ.2.1 hQΩ hβsupp hM hβM hβm (gT.meas ψ hψ) haL
  have hβfull :
      (∫ p in {p : P n | p.2 ∈ interior S.C.Y}, S.G p * (a p.1 * β p)) =
        ∫ p, S.G p * (a p.1 * β p) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
      have hβp : β p = 0 := by by_contra hn; exact hp (hφ.2.2 (hβsupp p hn).2)
      simp [hβp])
  have hX : inX S.L₁.appT (fun p => ψ p.1 * φ p.2) = fun p => a p.1 * φ p.2 := by
    funext p
    rw [Cross.inX_tensor gT.cmul ψ φ p, mul_comm]
  have hY : inY S.L₂.app (fun p => ψ p.1 * φ p.2) = fun p => ψ p.1 * b p.2 :=
    funext (Cross.inY_tensor gB.cmul ψ φ)
  have hβexpr :
      inY S.B (fun p => (1 - (S.C.cut θ₀ m s p : ℂ)) * (a p.1 * φ p.2)) =
        fun p => a p.1 * β p := funext (e3_inY_beta S hB θ₀ m s hcut hφ.1 hφ.2.2 a)
  have hd : commDiag S (fun p => ψ p.1 * φ p.2) = fun x => ψ x * S.B φ x :=
    funext fun x => e3_B_cmul S hB hφ.1 (ψ x) x
  have hb : commBulk S θ₀ m s R₁ R₂ (fun p => ψ p.1 * φ p.2) =
      (fun p => R₂ p * (a p.1 * φ p.2)) - (fun p => S.G p * (a p.1 * β p)) -
        (fun p => R₁ p * (ψ p.1 * b p.2)) := by
    unfold commBulk
    rw [hX, hY, hβexpr]
    rfl
  obtain ⟨hf0, hf⟩ := e3_Bphi S hB hφ.1 hφ.2.1 hQΩ
  have hi : Integrable (commDiag S (fun p => ψ p.1 * φ p.2)) := by
    rw [hd]
    obtain ⟨Mψ, hMψ⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
    let : IsFiniteMeasure ((volume : Measure (E n)).restrict Q) :=
      isFiniteMeasure_restrict.2 hφ.2.1.measure_lt_top.ne
    have hfI : IntegrableOn (S.B φ) Q := hf.integrable (by norm_num)
    have hf' := hfI.integrable_of_forall_notMem_eq_zero hf0
    exact hf'.bdd_mul hψ.1.continuous.aestronglyMeasurable (ae_of_all _ hMψ)
  refine ⟨hb ▸ (i₂.sub iβ).sub i₁, hi, ?_, congrArg _ hd⟩
  unfold Setting.R2pair
  rw [hb, hβexpr, hβfull]
  have he := integral_sub (i₂.sub iβ) i₁
  simp only [Pi.sub_apply] at he
  rw [integral_sub i₂ iβ] at he
  exact he

theorem commutation_all (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    (hK : L2LocOn S.C.innerTube (S.Kker θ₀ m s H))
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) {ψ φ : E n → ℂ}
    (hψ : Cross.TestFn (S.C.Ω : Set (E n)) ψ) (hφ : Cross.TestFn (interior S.C.Y) φ) :
    S.R2pair θ₀ m s R₂ (fun p => S.L₁.appT ψ p.1 * φ p.2) -
      (∫ p, R₁ p * (ψ p.1 * S.L₂.app φ p.2)) = -∫ x, ψ x * S.B φ x := by
  classical
  let Q := tsupport φ
  let F : P n → ℂ := fun p => ψ p.1 * φ p.2
  let Z := filledBand S.C m s Q
  have hZc : IsCompact Z := filledBand_compact S.C hsmall hφ.2.1
    (hφ.2.2.trans interior_subset)
  have hZT : Z ⊆ S.C.innerTube := filledBand_subset S.C hsmall hφ.2.2
  obtain ⟨l, hl⟩ := exists_tensor_partition (e12_innerTube_open S.C) hZc hZT
  let r (i : Fin l.length) := (l.get i).mulTensor hψ.1 hφ.1
  let T (i : Fin l.length) := (r i).eval
  let J : Finset (Fin l.length) := Finset.univ
  let V : P n → ℂ := fun p => ∑ i ∈ J, T i p
  have hVnear (p : P n) (hp : p ∈ Z) : V =ᶠ[𝓝 p] F := by
    filter_upwards [hl p hp] with q hq
    change evalList l q = 1 at hq
    have hsum : V q = evalList (l.map fun t => t.mulTensor hψ.1 hφ.1) q := by
      conv_rhs => rw [← List.ofFn_get l]
      simp only [evalList, List.map_ofFn, List.sum_ofFn, Function.comp_apply, V, J, T, r]
    rw [hsum, evalList_mulTensor, hq]
    simp [F]
  have hright (i : Fin l.length) : tsupport (r i).right ⊆ Q := tsupport_mul_subset_right
  have hleft (i : Fin l.length) : tsupport (r i).left ⊆ tsupport ψ := tsupport_mul_subset_right
  have hψi (i : Fin l.length) : Cross.TestFn (S.C.Ω : Set (E n)) (r i).left :=
    ⟨(r i).testA.1, (r i).testA.2.1, (hleft i).trans hψ.2.2⟩
  have hφi (i : Fin l.length) : Cross.TestFn (interior S.C.Y) (r i).right :=
    ⟨(r i).testB.1, (r i).testB.2.1, (hright i).trans hφ.2.2⟩
  have hTi (i : Fin l.length) :
      TestOn ((S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n))) (T i) :=
    Cross.testOn_tensor (hψi i) ⟨(hφi i).1, (hφi i).2.1,
      (hφi i).2.2.trans (interior_subset.trans S.C.Y_sub_Ω)⟩
  have hVs (p : P n) (hp : p.2 ∉ Q) : V =ᶠ[𝓝 p] F := by
    have hv : ∀ᶠ q in 𝓝 p, q.2 ∉ Q :=
      ((isClosed_tsupport φ).isOpen_compl.preimage continuous_snd).mem_nhds hp
    filter_upwards [hv] with q hq
    change q.2 ∉ Q at hq
    have hi (i : Fin l.length) : T i q = 0 := by
      have hzero : (r i).right q.2 = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hy => hq (hright i hy))
      simp [T, RectTest.eval, hzero]
    simp [V, F, hi, image_eq_zero_of_notMem_tsupport hq]
  let C (p : P n) : ℂ := 1 - (S.C.cut θ₀ m s p : ℂ)
  have hX (p : P n) : inX S.L₁.appT V p = ∑ i ∈ J, inX S.L₁.appT (T i) p :=
    GK.inX_finsum S.adm₁ J (fun i _ => hTi i) p
  have hY (p : P n) : inY S.L₂.app V p = ∑ i ∈ J, inY S.L₂.app (T i) p :=
    GK.inY_finsum J (fun i _ => hTi i) p
  have hcutSum (x : E n) :
      (fun y => C (x, y) * inX S.L₁.appT V (x, y)) =
        fun y => ∑ i ∈ J, C (x, y) * inX S.L₁.appT (T i) (x, y) := by
    funext y
    rw [hX, Finset.mul_sum]
  have hcutTi (i : Fin l.length) (x : E n) :
      ContDiff ℝ ∞ (fun y => C (x, y) * inX S.L₁.appT (T i) (x, y)) :=
    tensor_cut_smooth S hcut (hφi i) x
  have hcutV (x : E n) :
      ContDiff ℝ ∞ (fun y => C (x, y) * inX S.L₁.appT V (x, y)) := by
    rw [hcutSum]
    exact ContDiff.sum (fun i _ => hcutTi i x)
  have hcutF (x : E n) :
      ContDiff ℝ ∞ (fun y => C (x, y) * inX S.L₁.appT F (x, y)) :=
    tensor_cut_smooth S hcut hφ x
  have hBcut (p : P n) :
      inY S.B (fun q => C q * inX S.L₁.appT V q) p =
        ∑ i ∈ J, inY S.B (fun q => C q * inX S.L₁.appT (T i) q) p := by
    unfold inY
    rw [hcutSum]
    exact B_finsum S hB J (fun i _ => hcutTi i p.1) p.2
  have hVF : ContDiff ℝ ∞ V := ContDiff.sum (fun i _ => (r i).contDiff)
  have hFF : ContDiff ℝ ∞ F := (Cross.testOn_tensor hψ hφ).1
  have hVdiag (x : E n) : commDiag S V x = ∑ i ∈ J, commDiag S (T i) x :=
    B_finsum S hB J (fun i _ => (hTi i).1.comp (contDiff_const.prodMk contDiff_id)) x
  have hVbulk (p : P n) :
      commBulk S θ₀ m s R₁ R₂ V p = ∑ i ∈ J, commBulk S θ₀ m s R₁ R₂ (T i) p := by
    unfold commBulk
    rw [hX, hY, hBcut]
    simp only [Finset.mul_sum, Finset.sum_sub_distrib]
    rfl
  have hDiag : commDiag S V = commDiag S F := by
    funext x
    have he : V =ᶠ[𝓝 (x, x)] F := by
      by_cases hx : x ∈ Q
      · refine hVnear (x, x) ⟨hx, ?_⟩
        rw [S.C.enode_ed_self (S.C.Y_sub_Ω (interior_subset (hφ.2.2 hx)))]
        exact bot_le
      · exact hVs (x, x) hx
    exact B_germ S hB (hVF.comp (contDiff_const.prodMk contDiff_id))
      (hFF.comp (contDiff_const.prodMk contDiff_id)) he
  have hBulk : commBulk S θ₀ m s R₁ R₂ V = commBulk S θ₀ m s R₁ R₂ F := by
    funext p
    have hbf (h : V =ᶠ[𝓝 p] F) :
        commBulk S θ₀ m s R₁ R₂ V p = commBulk S θ₀ m s R₁ R₂ F p := by
      unfold commBulk
      rw [(inX_germ (appT_germ S.L₁) h).self_of_nhds, (inY_germ (app_germ S.L₂) h).self_of_nhds,
        beta_germ S hB (hcutV p.1) (hcutF p.1) h]
    by_cases hy : p.2 ∈ Q
    · by_cases hd : S.C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * S.C.r m s p.2)
      · exact hbf (hVnear p ⟨hy, hd⟩)
      · have hr₁ : R₁ p = 0 := by
          by_contra hn
          exact hd (hE.1 p hn).2.2.2
        have hr₂ : R₂ p = 0 := by
          by_contra hn
          exact hd (hE.2.1 p hn).2.2.2
        have hce : C =ᶠ[𝓝 p] 0 := by
          filter_upwards [e12_gt_ev S.C m s hsmall (hφ.2.2 hy) (lt_of_not_ge hd)] with q hq
          simp [C, e12_cut_one S.C hq.2.le]
        have hEq :
            (fun q => C q * inX S.L₁.appT V q) =ᶠ[𝓝 p] (fun q => C q * inX S.L₁.appT F q) := by
          filter_upwards [hce] with q hq
          change C q = 0 at hq
          simp [hq]
        unfold commBulk
        rw [B_germ S hB (hcutV p.1) (hcutF p.1) hEq, hr₁, hr₂]
        simp only [zero_mul]
        rfl
    · exact hbf (hVs p hy)
  have hI (i : Fin l.length) := tensor_integrands hn S hE hsmall hcut hB (hψi i) (hφi i)
  have hC (i : Fin l.length) :
      (∫ p, commBulk S θ₀ m s R₁ R₂ (T i) p) = -∫ x, commDiag S (T i) x := by
    let A := (r i).A ∩ (S.C.Ω : Set (E n))
    let B := (r i).B ∩ interior S.C.Y
    have hA : Cross.TestFn A (r i).left :=
      ⟨(hψi i).1, (hψi i).2.1, fun x hx => ⟨(r i).testA.2.2 hx, (hψi i).2.2 hx⟩⟩
    have hB' : Cross.TestFn B (r i).right :=
      ⟨(hφi i).1, (hφi i).2.1, fun x hx => ⟨(r i).testB.2.2 hx, (hφi i).2.2 hx⟩⟩
    have ht := commutation_rectangle hn S hE hK hcut hB
      ((prod_mono inter_subset_left inter_subset_left).trans (r i).sub)
      inter_subset_right inter_subset_right ((r i).openA.inter S.C.Ω.isOpen)
      ((r i).openB.inter isOpen_interior) hA hB'
    exact (hI i).2.2.1.trans (ht.trans (congrArg Neg.neg (hI i).2.2.2.symm))
  have hF := tensor_integrands hn S hE hsmall hcut hB hψ hφ
  have he : (∫ p, commBulk S θ₀ m s R₁ R₂ F p) = -∫ x, commDiag S F x := by
    rw [← hBulk, ← hDiag]
    simp_rw [hVbulk, hVdiag]
    rw [integral_finsetSum J (f := fun i => commBulk S θ₀ m s R₁ R₂ (T i)) (fun i _ => (hI i).1),
      integral_finsetSum J (f := fun i => commDiag S (T i)) (fun i _ => (hI i).2.1), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => hC i)
  exact hF.2.2.1.symm.trans (he.trans (congrArg Neg.neg hF.2.2.2))

#print axioms commutation_all

end LocalCalderon.Thm21.E2Codex
