module

public import Proof.LocalCalderon.ENodeSetupIIIClip
public import Proof.LocalCalderon.ENodeSetupIIISetting
public import Proof.LocalCalderon.ENodeSetupIIITransition
public import Proof.LocalCalderon.CollarF2OrderedClosing
import Proof.LocalCalderon.ENodeSetupIIIFactorJets
import Proof.LocalCalderon.GlobalPatchG3Alg
import Mathlib
import Proof.LocalCalderon.ENodeGlueTubeGeometry

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory TopologicalSpace Filter
open scoped ContDiff ENNReal
open C8 PU

variable {n : ℕ}

theorem mag_density_smooth_nonzero {U : Opens (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g) :
    ContDiffOn ℝ ∞ (fun x => (Jg g x : ℂ)) U ∧
      ∀ x ∈ U, (Jg g x : ℂ) ≠ 0 := by
  refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_Jg hg), fun x hx => ?_⟩
  exact_mod_cast (Real.sqrt_pos.mpr (hg.2 x hx).det_pos).ne'

theorem mag_normalized_principal {U : Opens (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g) (A : E n → Fin n → ℂ) (q : E n → ℂ) :
    ∀ x ∈ U, (Nrm (fun x => (Jg g x : ℂ)) (magOp g A q)).a x = cplx (g x)⁻¹ := by
  intro x hx
  have hn := (mag_density_smooth_nonzero hg).2 x hx
  ext i k
  simp [Nrm, magOp, Dg, cplx, Matrix.smul_apply, hn]

theorem mag_normalized_admissible {U : Opens (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g) {A : E n → Fin n → ℂ}
    (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U)
    {q : E n → ℂ} (hq : LInfLoc (U : Set (E n)) q) :
    (Nrm (fun x => (Jg g x : ℂ)) (magOp g A q)).Admissible U := by
  obtain ⟨hJ, hJ0⟩ := mag_density_smooth_nonzero hg
  have hinv := hJ.inv hJ0
  have hL := Global.GP.magOp_admissible U.isOpen hg hA hq
  refine ⟨fun i k => ?_, fun i => ?_, ?_, fun _ => 1, fun x => (g x)⁻¹,
    contDiffOn_const, fun _ _ => one_ne_zero,
    ⟨fun i k => Global.GP.contDiffOn_inv_entry hg i k, fun x hx => (hg.2 x hx).inv⟩,
    fun x hx => by rw [one_smul, mag_normalized_principal hg A q x hx]⟩
  · change ContDiffOn ℝ ∞ (fun x => (fun x => (Jg g x : ℂ))⁻¹ x * (magOp g A q).a x i k) U
    exact hinv.mul (hL.1 i k)
  · exact hinv.mul (hL.2.1 i)
  · exact LInfLoc.cmul hL.2.2.1 hinv.continuousOn

/-- Both density-normalized operators inherit the coefficient bounds from their
root representatives before the dilation is chosen. -/
theorem mag_normalized_uniform_bounds {U : Opens (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g)
    {A : Fin 2 → E n → Fin n → ℂ} (hA : ∀ j i, ContDiffOn ℝ ∞ (fun x => A j x i) U)
    {q : Fin 2 → E n → ℂ} (hq : ∀ j, LInfLoc (U : Set (E n)) (q j))
    {Q : Set (E n)} (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    ∃ K ≥ (0 : ℝ), ∀ a r, 0 < r → r ≤ 1 → ∀ (V : Opens (E n)),
      (V : Set (E n)) ⊆ GB.affine a r ⁻¹' Q →
      let gd := metricAtScale g (a,r)
      let Ad := fun j x i => (r : ℂ) * A j (GB.affine a r x) i
      let qd := fun j x => (r : ℂ)^2 * q j (GB.affine a r x)
      let N₁ := Nrm (fun x => (Jg gd x : ℂ)) (magOp gd (Ad 0) (qd 0))
      let N₂ := Nrm (fun x => (Jg gd x : ℂ)) (Lt (magOp gd (Ad 1) (qd 1)))
      (∀ x ∈ V, ∀ i, ‖N₁.b x i‖ ≤ K ∧ ‖N₂.b x i‖ ≤ K) ∧
      (∀ᵐ x ∂(volume.restrict V), ‖N₁.c x‖ ≤ K ∧ ‖N₂.c x‖ ≤ K) := by
  let A' : Fin 2 → E n → Fin n → ℂ := fun j => if j = 0 then A 0 else fun x i => -A 1 x i
  have hA' (j i) : ContDiffOn ℝ ∞ (fun x => A' j x i) U := by
    fin_cases j
    · exact hA 0 i
    · exact (hA 1 i).neg
  let L := fun j => Nrm (fun x => (Jg g x : ℂ)) (magOp g (A' j) (q j))
  have hadm (j) : (L j).Admissible U := mag_normalized_admissible hg (hA' j) (hq j)
  obtain ⟨B₁, hB₁, hJ₁⟩ := coeff_jets_atScale (hadm 0) hQ hQU
  obtain ⟨B₂, _, hJ₂⟩ := coeff_jets_atScale (hadm 1) hQ hQU
  obtain ⟨C₁, _, hC₁⟩ := coeff_c_atScale (hadm 0) hQ hQU
  obtain ⟨C₂, _, hC₂⟩ := coeff_c_atScale (hadm 1) hQ hQU
  let K := max (max B₁ B₂) (max C₁ C₂)
  have hB₁K : B₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hB₂K : B₂ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hC₁K : C₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂K : C₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hB₁.trans hB₁K, fun a r hr hr1 V hV => ?_⟩
  let gd := metricAtScale g (a,r)
  let Ad := fun j x i => (r : ℂ) * A j (GB.affine a r x) i
  let qd := fun j x => (r : ℂ)^2 * q j (GB.affine a r x)
  let N₁ := Nrm (fun x => (Jg gd x : ℂ)) (magOp gd (Ad 0) (qd 0))
  let N₂ := Nrm (fun x => (Jg gd x : ℂ)) (Lt (magOp gd (Ad 1) (qd 1)))
  have hVM : MapsTo (GB.affine a r) V U := fun x hx => hQU (hV hx)
  have hgd : SmoothElliptic V gd := by
    have h := smoothElliptic_metricAtScale hg a r
    exact ⟨fun i k => (h.1 i k).mono hVM, fun x hx => h.2 x (hVM hx)⟩
  have hAd : ∀ i, ContDiffOn ℝ ∞ (fun x => Ad 1 x i) V :=
    fun i => contDiffOn_const.mul ((hA 1 i).comp (GB.affine_contDiff a r).contDiffOn hVM)
  have hcoeff (j : Fin 2) (x : E n) (hx : x ∈ V) :
      let NA := Nrm (fun x => (Jg gd x : ℂ))
        (magOp gd (fun z i => (r : ℂ) * A' j (GB.affine a r z) i) (qd j))
      NA.b x = (opAtScale (L j) a r).b x ∧ NA.c x = (opAtScale (L j) a r).c x := by
    obtain ⟨_, hb, hc⟩ := magOp_atScale hg (hA' j) (q j) a r (hVM hx)
    dsimp only
    simp only [Nrm, gd, show (fun z => Jg (metricAtScale g (a,r)) z) =
      (fun z => Jg g (GB.affine a r z)) from rfl, hb, hc, qd, opAtScale, L]
    constructor
    · ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · ring
  have hNeg : (fun z i => (r : ℂ) * A' 1 (GB.affine a r z) i) =
      fun z i => -Ad 1 z i := by
    funext z i
    simp [A', Ad]
  have he₁ (x) (hx : x ∈ V) :
      N₁.b x = (opAtScale (L 0) a r).b x ∧ N₁.c x = (opAtScale (L 0) a r).c x := by
    simpa only [N₁, Ad, A', ite_eq_left rfl] using hcoeff 0 x hx
  have he₂ (x) (hx : x ∈ V) :
      N₂.b x = (opAtScale (L 1) a r).b x ∧ N₂.c x = (opAtScale (L 1) a r).c x := by
    have h := hcoeff 1 x hx
    dsimp only at h
    rw [hNeg] at h
    have hb := funext fun i => Global.GP.Lt_magOp_b V.isOpen hgd (Ad 1) (qd 1) hx i
    have hc := Global.GP.Lt_magOp_c V.isOpen hgd hAd (qd 1) hx
    simpa only [N₂, Nrm, hb, hc] using h
  change (∀ x ∈ V, ∀ i, ‖N₁.b x i‖ ≤ K ∧ ‖N₂.b x i‖ ≤ K) ∧
    (∀ᵐ x ∂(volume.restrict V), ‖N₁.c x‖ ≤ K ∧ ‖N₂.c x‖ ≤ K)
  constructor
  · intro x hx i
    rw [(he₁ x hx).1, (he₂ x hx).1]
    exact ⟨(hJ₁ a r hr hr1 x (hV hx) i i).2.2.1.trans hB₁K,
      (hJ₂ a r hr hr1 x (hV hx) i i).2.2.1.trans hB₂K⟩
  · have hν : volume.restrict (V : Set (E n)) ≤ volume.restrict (GB.affine a r ⁻¹' Q) :=
      Measure.restrict_mono hV le_rfl
    filter_upwards [ae_mono hν (hC₁ a r hr hr1), ae_mono hν (hC₂ a r hr hr1), ae_restrict_mem V.isOpen.measurableSet]
      with x hx₁ hx₂ hx
    rw [(he₁ x hx).2, (he₂ x hx).2]
    exact ⟨hx₁.trans hC₁K, hx₂.trans hC₂K⟩

/-- Case (iii) trace witnesses for the actual Green source. The clipped normalized
operators satisfy the pointwise bounds and retain admissibility for weak jet arguments. -/
theorem Setting.caseIII_traceRest_weak (S : Setting n) (hn : 2 ≤ n) {m : ℕ} {A Kc CG : ℝ}
    (hY : IsConnected (interior S.C.Y))
    (hA : 2 * S.C.Cdepth / (S.C.c₀ * S.C.dstar m) < A) (hCone : S.ExtendsTo (S.cone A))
    (hVan : S.Van) (hG : S.C.GreenBd CG S.G) (hCG : 0 ≤ CG) (hKc : 0 ≤ Kc)
    {gd : MetricField n} (hgd : SmoothElliptic S.C.Ω gd) {f : E n → ℂ}
    (hsrc : ∀ p, S.src p = S.G p * ((Jg gd p.2 : ℂ) * f p.2))
    (hpr : ∀ j x, x ∈ S.C.Ω → S.C.gm j x = gd x)
    (h₁ : ∀ x ∈ S.C.Ω, S.L₁.a x = (Jg gd x : ℂ) • cplx (gd x)⁻¹)
    (h₂ : ∀ x ∈ S.C.Ω, S.L₂.a x = (Jg gd x : ℂ) • cplx (gd x)⁻¹)
    (hb : ∀ x ∈ S.C.Ω, ∀ i,
      ‖(Nrm (fun x => (Jg gd x : ℂ)) S.L₁).b x i‖ ≤ Kc ∧
      ‖(Nrm (fun x => (Jg gd x : ℂ)) (Lt S.L₂)).b x i‖ ≤ Kc)
    (hc : ∀ᵐ x ∂(volume.restrict S.C.Ω),
      ‖(Nrm (fun x => (Jg gd x : ℂ)) S.L₁).c x‖ ≤ Kc ∧
      ‖(Nrm (fun x => (Jg gd x : ℂ)) (Lt S.L₂)).c x‖ ≤ Kc) :
    ∃ CF : ℝ, ∃ L₁n L₂n : Op n, S.C.NormOp 0 Kc L₁n ∧ S.C.NormOp 1 Kc L₂n ∧
      L₁n.Admissible S.C.Ω ∧ L₂n.Admissible S.C.Ω ∧
      ∀ (N : Set (P n)) (H' : P n → ℂ), S.UnionExt m N H' →
      ∃ DH D2H Cprep, ∀ s ∈ Ioc (0 : ℝ) 1,
        S.C.TraceRest m s (n - 2 * alphaN n) CF Cprep L₁n L₂n
          H' (fun p => S.G p * f p.2) DH D2H f ∧
        Trace.TraceKernelJets S.C m s L₁n L₂n H' (fun p => S.G p * f p.2) DH D2H := by
  let κ := fun x => (Jg gd x : ℂ)
  obtain ⟨hκ, hκ0⟩ := mag_density_smooth_nonzero hgd
  let N₁ := Nrm κ S.L₁
  let N₂ := Nrm κ (Lt S.L₂)
  have h₁' : ∀ x ∈ S.C.Ω, N₁.a x = cplx (gd x)⁻¹ := by
    intro x hx
    change (κ x)⁻¹ • S.L₁.a x = _
    rw [h₁ x hx, smul_smul, inv_mul_cancel₀ (hκ0 x hx), one_smul]
  have h₂' : ∀ x ∈ S.C.Ω, N₂.a x = cplx (gd x)⁻¹ := by
    intro x hx
    change (κ x)⁻¹ • S.L₂.a x = _
    rw [h₂ x hx, smul_smul, inv_mul_cancel₀ (hκ0 x hx), one_smul]
  have normalized_adm (L : Op n) (hL : L.Admissible S.C.Ω)
      (hp : ∀ x ∈ S.C.Ω, (Nrm κ L).a x = cplx (gd x)⁻¹) :
      (Nrm κ L).Admissible S.C.Ω := by
    have hinv := hκ.inv hκ0
    refine ⟨fun i k => ?_, fun i => ?_, ?_, fun _ => 1, fun x => (gd x)⁻¹,
      contDiffOn_const, fun _ _ => one_ne_zero,
      ⟨fun i k => Global.GP.contDiffOn_inv_entry hgd i k, fun x hx => (hgd.2 x hx).inv⟩,
      fun x hx => by rw [one_smul, hp x hx]⟩
    · exact hinv.mul (hL.1 i k)
    · exact hinv.mul (hL.2.1 i)
    · exact LInfLoc.cmul hL.2.2.1 hinv.continuousOn
  have ha₁ := normalized_adm S.L₁ S.adm₁ h₁'
  have ha₂ := normalized_adm (Lt S.L₂) (Lt_admissible S.C.Ω.isOpen S.adm₂) h₂'
  have hc₁ : ∀ᵐ x ∂(volume.restrict S.C.Ω), ‖N₁.c x‖ ≤ Kc := hc.mono fun _ h => h.1
  have hc₂ : ∀ᵐ x ∂(volume.restrict S.C.Ω), ‖N₂.c x‖ ≤ Kc := hc.mono fun _ h => h.2
  obtain ⟨CF, _, hF⟩ := S.C.caseIII_trace_source_bound hn hG hCG
  have hfident (p : P n) (hp : p.2 ∈ S.C.Ω) :
      S.src p * (κ p.2)⁻¹ = S.G p * f p.2 := by
    rw [hsrc]
    change (S.G p * (κ p.2 * f p.2)) * (κ p.2)⁻¹ = _
    calc
      _ = (κ p.2 * (κ p.2)⁻¹) * (S.G p * f p.2) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hκ0 _ hp), one_mul]
  refine ⟨CF, boundZeroth N₁ Kc, boundZeroth N₂ Kc, ?_, ?_,
    boundZeroth_admissible ha₁ hc₁, boundZeroth_admissible ha₂ hc₂, ?_⟩
  · exact S.C.normOp_boundZeroth hKc (fun x hx => by rw [hpr 0 x hx, h₁' x hx])
      (fun x hx i => (hb x hx i).1)
  · exact S.C.normOp_boundZeroth hKc (fun x hx => by rw [hpr 1 x hx, h₂' x hx])
      (fun x hx i => (hb x hx i).2)
  · intro N H' hU
    have hbound : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ᵐ p ∂(volume.restrict (S.C.Tube m s)),
        ‖S.src p * (κ p.2)⁻¹‖ ≤ CF * S.C.d p.1 p.2 ^ (-(n - 2 * alphaN n)) * ‖f p.2‖ := by
      intro s hs
      filter_upwards [ae_restrict_mem (S.C.enode_tube_open m s).measurableSet] with p hp
      rw [hfident p (S.C.Y_sub_Ω (interior_subset hp.1))]
      exact hF f m s hs.1 p hp
    obtain ⟨DH, D2H, Cprep, ht⟩ :=
      S.traceRest_of_unionExt_and_cone hn hY hA hCone hVan hU hκ hκ hκ0 hκ0 hbound
    refine ⟨DH, D2H, Cprep, fun s hs => ?_⟩
    obtain ⟨hReg, hTest, hSrc, hVan, hMass⟩ := S.C.traceRest_boundZeroth hc₁ hc₂ (ht s hs)
    have hrest : S.C.TraceRest m s (n - 2 * alphaN n) CF Cprep
        (boundZeroth N₁ Kc) (boundZeroth N₂ Kc) H' (fun p => S.G p * f p.2) DH D2H f := by
      refine ⟨hReg, ?_, ?_, hVan, hMass⟩
      · intro φ hφ
        refine ⟨(hTest φ hφ).1, (hTest φ hφ).2.trans ?_⟩
        apply integral_congr_ae
        filter_upwards with p
        by_cases hp : p ∈ tsupport φ
        · rw [hfident p (S.C.Y_sub_Ω (interior_subset (hφ.2.2 hp).1))]
        · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero, mul_zero]
      · filter_upwards [hSrc, ae_restrict_mem (S.C.enode_tube_open m s).measurableSet]
          with p hp hpT
        rwa [hfident p (S.C.Y_sub_Ω (interior_subset hpT.1))] at hp

    let T : Opens (P n) := ⟨S.C.Tube m s, S.C.enode_tube_open m s⟩
    have hT : (T : Set (P n)) ⊆ C8.Src.UU S.C.Ω := by
      intro p hp
      have hpN := hU.2.1 (mem_iUnion₂.mpr ⟨s, hs, hp⟩)
      exact ⟨⟨hp.2.1, S.C.Y_sub_Ω (interior_subset hp.1)⟩, hU.2.2.1 hpN⟩
    have hFL : L2LocOn T (fun p => S.G p * f p.2) := by
      intro Q hQT hQ
      have hQΩ : ∀ p ∈ Q, p.2 ∈ S.C.Ω := fun p hp => (hT (hQT hp)).1.2
      have hoff := S.src_l2 Q (hQT.trans hT) hQ
      have hcont : ContinuousOn (fun p : P n => (κ p.2)⁻¹) Q :=
        (hκ.inv hκ0).continuousOn.comp continuous_snd.continuousOn hQΩ
      obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hcont
      refine MemLp.of_le_mul (g := S.src) (c := |C|) hoff ?_ ?_
      · apply (hoff.aestronglyMeasurable.mul (hcont.aestronglyMeasurable hQ.measurableSet)).congr
        filter_upwards [ae_restrict_mem hQ.measurableSet] with p hp
        exact hfident p (hQΩ p hp)
      · filter_upwards [ae_restrict_mem hQ.measurableSet] with p hp
        rw [← hfident p (hQΩ p hp), norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hC p hp).trans (le_abs_self _)) (norm_nonneg _)
    have hInv : SmoothElliptic S.C.Ω (fun x => (gd x)⁻¹) :=
      ⟨fun i k => Global.GP.contDiffOn_inv_entry hgd i k, fun x hx => (hgd.2 x hx).inv⟩
    obtain ⟨O, hTO, hLp, hDH, hD2H⟩ := hReg
    exact ⟨hrest, hFL, genuine_factor_jets (boundZeroth_admissible ha₁ hc₁)
      (boundZeroth_admissible ha₂ hc₂) hInv hInv h₁' h₂'
      (fun p hp => (hT hp).1) (fun Q hQT hQ => hLp Q (hQT.trans hTO) hQ)
      (hDH.mono hTO) (hD2H.mono hTO) hFL hrest.2.1⟩

/-- The established trace setup with the original transition interface. -/
theorem Setting.caseIII_traceRest (S : Setting n) (hn : 2 ≤ n) {m : ℕ} {A Kc CG : ℝ}
    (hY : IsConnected (interior S.C.Y))
    (hA : 2 * S.C.Cdepth / (S.C.c₀ * S.C.dstar m) < A) (hCone : S.ExtendsTo (S.cone A))
    (hVan : S.Van) (hG : S.C.GreenBd CG S.G) (hCG : 0 ≤ CG) (hKc : 0 ≤ Kc)
    {gd : MetricField n} (hgd : SmoothElliptic S.C.Ω gd) {f : E n → ℂ}
    (hsrc : ∀ p, S.src p = S.G p * ((Jg gd p.2 : ℂ) * f p.2))
    (hpr : ∀ j x, x ∈ S.C.Ω → S.C.gm j x = gd x)
    (h₁ : ∀ x ∈ S.C.Ω, S.L₁.a x = (Jg gd x : ℂ) • cplx (gd x)⁻¹)
    (h₂ : ∀ x ∈ S.C.Ω, S.L₂.a x = (Jg gd x : ℂ) • cplx (gd x)⁻¹)
    (hb : ∀ x ∈ S.C.Ω, ∀ i,
      ‖(Nrm (fun x => (Jg gd x : ℂ)) S.L₁).b x i‖ ≤ Kc ∧
      ‖(Nrm (fun x => (Jg gd x : ℂ)) (Lt S.L₂)).b x i‖ ≤ Kc)
    (hc : ∀ᵐ x ∂(volume.restrict S.C.Ω),
      ‖(Nrm (fun x => (Jg gd x : ℂ)) S.L₁).c x‖ ≤ Kc ∧
      ‖(Nrm (fun x => (Jg gd x : ℂ)) (Lt S.L₂)).c x‖ ≤ Kc) :
    ∃ CF : ℝ, ∃ L₁n L₂n : Op n, S.C.NormOp 0 Kc L₁n ∧ S.C.NormOp 1 Kc L₂n ∧
      L₁n.Admissible S.C.Ω ∧ L₂n.Admissible S.C.Ω ∧
      ∀ (N : Set (P n)) (H' : P n → ℂ), S.UnionExt m N H' →
      ∃ DH D2H Cprep, ∀ s ∈ Ioc (0 : ℝ) 1,
        S.C.TraceRest m s (n - 2 * alphaN n) CF Cprep L₁n L₂n
          H' (fun p => S.G p * f p.2) DH D2H f := by
  obtain ⟨CF, L₁n, L₂n, h₁n, h₂n, ha₁, ha₂, hRest⟩ :=
    S.caseIII_traceRest_weak hn hY hA hCone hVan hG hCG hKc hgd hsrc hpr h₁ h₂ hb hc
  refine ⟨CF, L₁n, L₂n, h₁n, h₂n, ha₁, ha₂, fun N H' hU => ?_⟩
  obtain ⟨DH, D2H, Cprep, ht⟩ := hRest N H' hU
  exact ⟨DH, D2H, Cprep, fun s hs => (ht s hs).1⟩

end LocalCalderon.Thm21.Geom
