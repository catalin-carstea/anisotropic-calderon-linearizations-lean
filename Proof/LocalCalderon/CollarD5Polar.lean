module

public import Proof.LocalCalderon.CollarD5NormalChart
import Proof.LocalCalderon.CollarD1CoreAsm1
import Mathlib

/-! Polar coordinates with intrinsic distance as the radial coordinate. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter LocalCalderon.Thm21 D4X D4Local D1 Construct
open scoped Topology ENNReal
variable {n : ℕ}

abbrev UnitDirections (n : ℕ) := Metric.sphere (0 : E n) 1

def Collar.polarDomain (C : Collar n) (a : ℝ) :
    Set ((E n × UnitDirections n) × ℝ) :=
  (interior C.Y ×ˢ univ) ×ˢ Ioo 0 a

theorem Collar.polarDomain_open (C : Collar n) (a : ℝ) : IsOpen (C.polarDomain a) :=
  (isOpen_interior.prod isOpen_univ).prod isOpen_Ioo

theorem velocity_norm_pos {C : Collar n} {y : E n} (hy : y ∈ interior C.Y)
    {v : E n} (hv : v ≠ 0) : 0 < gNorm C.g y v := by
  have hyΩ := C.Ωc_sub ((C.Y_def ▸ interior_subset hy) : _ ∧ _ ∧ _).1
  have hpd := cc_gam_posDef C 0 hyΩ
  apply Real.sqrt_pos.mpr
  change 0 < gInner (C.gam 0) y v.ofLp v.ofLp
  rw [PG.gInner_eq]
  exact hpd.dotProduct_mulVec_pos (fun h => hv (WithLp.ofLp_injective 2 h))

theorem gNorm_smul_nonneg (g : MetricField n) (y v : E n) {t : ℝ} (ht : 0 ≤ t) :
    gNorm g y (t • v) = t * gNorm g y v := by
  unfold gNorm
  rw [gIn_smul_vectors, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]

def velocityPolar (C : Collar n) (a : ℝ) (w : C.velocityDomain a) : C.polarDomain a :=
  have hw : ‖w.val.2‖ ≠ 0 := norm_ne_zero_iff.mpr w.property.2.1
  ⟨((w.val.1, ⟨‖w.val.2‖⁻¹ • w.val.2, by
    rw [_root_.Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hw⟩), gNorm C.g w.val.1 w.val.2),
    ⟨⟨w.property.1, mem_univ _⟩, velocity_norm_pos w.property.1 w.property.2.1, w.property.2.2⟩⟩

def polarVelocity (C : Collar n) (a : ℝ) (q : C.polarDomain a) : C.velocityDomain a :=
  have hy : q.val.1.1 ∈ interior C.Y := q.property.1.1
  have hu : (q.val.1.2 : E n) ≠ 0 := _root_.Metric.ne_of_mem_sphere q.val.1.2.property one_ne_zero
  have ht : 0 < q.val.2 / gNorm C.g q.val.1.1 q.val.1.2 := div_pos q.property.2.1 (velocity_norm_pos hy hu)
  ⟨(q.val.1.1, (q.val.2 / gNorm C.g q.val.1.1 q.val.1.2) • (q.val.1.2 : E n)), by
    refine ⟨hy, smul_ne_zero ht.ne' hu, ?_⟩
    rw [gNorm_smul_nonneg _ _ _ ht.le, div_mul_cancel₀ _ (velocity_norm_pos hy hu).ne']
    exact q.property.2.2⟩

theorem continuous_velocityPolar (C : Collar n) (a : ℝ) :
    Continuous (velocityPolar C a) := by
  have hv : Continuous (fun w : C.velocityDomain a => w.val.2) := continuous_snd.comp continuous_subtypeVal
  have hy : Continuous (fun w : C.velocityDomain a => w.val.1) := continuous_fst.comp continuous_subtypeVal
  have hr : Continuous (fun w : C.velocityDomain a => gNorm C.g w.val.1 w.val.2) :=
    continuousOn_iff_continuous_domRestrict.1
      (C.enode_speed_continuousOn continuous_fst.continuousOn continuous_snd.continuousOn
        (fun w hw => C.Ωc_sub ((C.Y_def ▸ interior_subset hw.1) : _ ∧ _ ∧ _).1))
  have hu := (hv.norm.inv₀ (fun w => norm_ne_zero_iff.mpr w.property.2.1)).smul hv
  exact ((hy.prodMk (hu.subtype_mk _)).prodMk hr).subtype_mk _

theorem continuous_polarVelocity (C : Collar n) (a : ℝ) :
    Continuous (polarVelocity C a) := by
  let Z := (E n × UnitDirections n) × ℝ
  let Q := C.polarDomain a
  change Continuous (polarVelocity C a : Q → C.velocityDomain a)
  have hq : Continuous (Subtype.val : Q → Z) := continuous_subtypeVal
  have hY : Continuous (Prod.fst : Z → E n × UnitDirections n) := continuous_fst
  have hY' : Continuous (Prod.fst : E n × UnitDirections n → E n) := continuous_fst
  have hU : Continuous (Prod.snd : E n × UnitDirections n → UnitDirections n) := continuous_snd
  have hy : Continuous (fun q : Q => q.val.1.1) := hY'.comp (hY.comp hq)
  have ht : Continuous (fun q : Q => q.val.2) := continuous_snd.comp hq
  have hu0 : Continuous (fun u : UnitDirections n => (u : E n)) := continuous_subtypeVal
  have hv : Continuous (fun q : Q => (q.val.1.2 : E n)) := hu0.comp (hU.comp (hY.comp hq))
  let O : Set (E n × E n) := interior C.Y ×ˢ univ
  have hN : ContinuousOn (fun w : E n × E n => gNorm C.g w.1 w.2) O :=
    C.enode_speed_continuousOn continuous_fst.continuousOn continuous_snd.continuousOn
      (fun w hw => C.Ωc_sub ((C.Y_def ▸ interior_subset hw.1) : _ ∧ _ ∧ _).1)
  let v : Q → E n × E n := fun q => (q.val.1.1, q.val.1.2)
  have hvc : Continuous v := hy.prodMk hv
  have hvm : ∀ q, v q ∈ O := fun q => ⟨q.property.1.1, mem_univ _⟩
  have hN' : Continuous ((fun w : E n × E n => gNorm C.g w.1 w.2) ∘ v) :=
    hN.comp_continuous hvc hvm
  have hne (q : C.polarDomain a) : gNorm C.g q.val.1.1 q.val.1.2 ≠ 0 :=
    (velocity_norm_pos q.property.1.1
      (_root_.Metric.ne_of_mem_sphere q.val.1.2.property one_ne_zero)).ne'
  apply continuous_induced_rng.mpr
  change Continuous (fun q : C.polarDomain a =>
    (q.val.1.1, (q.val.2 / gNorm C.g q.val.1.1 q.val.1.2) • (q.val.1.2 : E n)))
  have hN'' : Continuous (fun q : Q => gNorm C.g q.val.1.1 q.val.1.2) := hN'
  exact hy.prodMk ((ht.div hN'' hne).smul hv)

/-- Intrinsic polar coordinates on the physical velocity domain. -/
def velocity_polar_homeomorph (C : Collar n) (a : ℝ) :
    C.velocityDomain a ≃ₜ C.polarDomain a where
  toFun := velocityPolar C a
  invFun := polarVelocity C a
  continuous_toFun := continuous_velocityPolar C a
  continuous_invFun := continuous_polarVelocity C a
  left_inv w := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    change (gNorm C.g w.val.1 w.val.2 / gNorm C.g w.val.1 (‖w.val.2‖⁻¹ • w.val.2)) •
      (‖w.val.2‖⁻¹ • w.val.2) = w.val.2
    have hw := velocity_norm_pos w.property.1 w.property.2.1
    have hnorm := norm_ne_zero_iff.mpr w.property.2.1
    rw [gNorm_smul_nonneg _ _ _ (by positivity), smul_smul]
    have hs : gNorm C.g w.val.1 w.val.2 / (‖w.val.2‖⁻¹ * gNorm C.g w.val.1 w.val.2) *
        ‖w.val.2‖⁻¹ = 1 := by field_simp [hw.ne', hnorm]
    rw [hs, one_smul]
  right_inv q := by
    let y := q.val.1.1
    let u : E n := q.val.1.2
    let t := q.val.2
    let d := t / gNorm C.g y u
    have hy : y ∈ interior C.Y := q.property.1.1
    have hu : u ≠ 0 := _root_.Metric.ne_of_mem_sphere q.val.1.2.property one_ne_zero
    have hd : 0 < d := div_pos q.property.2.1 (velocity_norm_pos hy hu)
    have hnu : ‖u‖ = 1 := by
      have h := q.val.1.2.property
      change dist u 0 = 1 at h
      simpa only [dist_zero_right] using h
    apply Subtype.ext
    apply Prod.ext
    · refine Prod.ext ?_ ?_
      · rfl
      apply Subtype.ext
      change ‖d • u‖⁻¹ • (d • u) = u
      rw [norm_smul, Real.norm_of_nonneg hd.le, hnu, mul_one, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    · change gNorm C.g y (d • u) = t
      rw [gNorm_smul_nonneg _ _ _ hd.le, show d = t / gNorm C.g y u from rfl,
        div_mul_cancel₀ _ (velocity_norm_pos hy hu).ne']

private def open_partial_of_subtype_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Nonempty Y] {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V) (H : U ≃ₜ V) :
    OpenPartialHomeomorph X Y := by
  classical
  exact {
    toFun x := if h : x ∈ U then (H ⟨x, h⟩).val else Classical.arbitrary Y
    invFun y := if h : y ∈ V then (H.symm ⟨y, h⟩).val else Classical.arbitrary X
    source := U
    target := V
    map_source' := by intro x hx; simpa only [dite_eq_left hx] using (H ⟨x, hx⟩).property
    map_target' := by intro y hy; simpa only [dite_eq_left hy] using (H.symm ⟨y, hy⟩).property
    left_inv' := by
      intro x hx
      simp only [dite_eq_left hx, dite_eq_left (H ⟨x, hx⟩).property, H.symm_apply_apply]
    right_inv' := by
      intro y hy
      simp only [dite_eq_left hy, dite_eq_left (H.symm ⟨y, hy⟩).property, H.apply_symm_apply]
    continuousOn_toFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert continuous_subtypeVal.comp H.continuous using 1
      funext x
      exact dite_eq_left x.property
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert continuous_subtypeVal.comp H.symm.continuous using 1
      funext x
      exact dite_eq_left x.property
    open_source := hU
    open_target := hV
  }

/-- The radial coordinate of the collar chart is the intrinsic separation. -/
theorem collar_polar_chart (hn : 2 ≤ n) (K : ℕ → ℝ) (hK : 0 < K 0) :
    ∃ a > (0 : ℝ), ∀ C : Collar n, C.Bounded K → a < 2 * C.R ∧
      ∃ e : OpenPartialHomeomorph (P n) ((E n × UnitDirections n) × ℝ),
        e.source = C.logDomain a ∧ e.target = C.polarDomain a ∧
        (∀ p ∈ e.source, (e p).1.1 = p.2 ∧ (e p).2 = C.d p.1 p.2) ∧
        ∀ p ∈ e.source, ((e p).1.2 : E n) = ‖C.velocityLog p‖⁻¹ • C.velocityLog p := by
  classical
  have : Nonempty (UnitDirections n) := ⟨⟨axis ⟨0, by omega⟩, by
    rw [_root_.Metric.mem_sphere, dist_zero_right]
    exact norm_axis _⟩⟩
  obtain ⟨a, ha, hA⟩ := velocity_chart (n := n) K hK
  refine ⟨a, ha, fun C hC => ?_⟩
  obtain ⟨haR, e, es, et, hval⟩ := hA C hC
  let f := open_partial_of_subtype_homeomorph (C.velocityDomain_open a) (C.polarDomain_open a)
    (velocity_polar_homeomorph C a)
  let ef := e.trans' f et
  refine ⟨haR, ef, (OpenPartialHomeomorph.trans'_source e f et).trans es,
    OpenPartialHomeomorph.trans'_target e f et, ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ e.source := by rwa [← OpenPartialHomeomorph.trans'_source e f et]
    have hpD := es ▸ hp'
    have ht : e p ∈ C.velocityDomain a := et ▸ e.map_source hp'
    have he : ef p = ((velocity_polar_homeomorph C a) ⟨e p, ht⟩).val := by
      change (if h : e p ∈ C.velocityDomain a then _ else _) = _
      rw [dite_eq_left ht]
      rfl
    rw [he]
    have hs : C.ed p.1 p.2 < ENNReal.ofReal (2 * C.R) :=
      hpD.2.2.trans_le (ENNReal.ofReal_le_ofReal haR.le)
    have hg := velocityLog_norm hC (interior_subset hpD.1) hpD.2.1 hs
    change (e p).1 = p.2 ∧ gNorm C.g (e p).1 (e p).2 = C.d p.1 p.2
    rw [hval]
    exact ⟨rfl, hg⟩
  · intro p hp
    have hp' : p ∈ e.source := by rwa [← OpenPartialHomeomorph.trans'_source e f et]
    have ht : e p ∈ C.velocityDomain a := et ▸ e.map_source hp'
    have he : ef p = ((velocity_polar_homeomorph C a) ⟨e p, ht⟩).val := by
      change (if h : e p ∈ C.velocityDomain a then _ else _) = _
      rw [dite_eq_left ht]
      rfl
    rw [he]
    change ‖(e p).2‖⁻¹ • (e p).2 = _
    rw [hval]

end LocalCalderon.Thm21.Geom
