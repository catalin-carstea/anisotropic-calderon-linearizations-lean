module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.InteriorH2Calc
import Mathlib

/-! Node A2 support: the formal transpose of an operator with smooth coefficients is again an
operator `Lt L`, expanded in nondivergence form. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PU
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21.IH
open scoped ContDiff Topology

variable {n : ℕ}

theorem d2_eq (u : E n → ℂ) (i k : Fin n) (x : E n) : d2 u i k x = d1 (d1 u k) i x := rfl

theorem differentiableAt_d1 {f : E n → ℂ} {x : E n} (h : ContDiffAt ℝ 2 f x) (k : Fin n) :
    DifferentiableAt ℝ (d1 f k) x :=
  ((h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

theorem contDiffAt_d1 {f : E n → ℂ} {x : E n} {m : ℕ} (h : ContDiffAt ℝ (m + 1 : ℕ) f x) (k : Fin n) :
    ContDiffAt ℝ m (d1 f k) x :=
  ((h.fderiv_right (m := m) (by norm_cast)).clm_apply contDiffAt_const)

theorem d2_mul {f g : E n → ℂ} {x : E n} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (i k : Fin n) :
    d2 (fun z => f z * g z) i k x =
      d2 f i k x * g x + d1 f k x * d1 g i x + d1 f i x * d1 g k x + f x * d2 g i k x := by
  have hev : ∀ᶠ z in nhds x, ContDiffAt ℝ 2 f z ∧ ContDiffAt ℝ 2 g z :=
    (hf.eventually (by simp)).and (hg.eventually (by simp))
  have h1 : d1 (fun z => f z * g z) k =ᶠ[nhds x] fun z => d1 f k z * g z + f z * d1 g k z := by
    filter_upwards [hev] with z hz
    exact d1_mul (hz.1.differentiableAt (by norm_num)) (hz.2.differentiableAt (by norm_num)) k
  have hf1 := hf.differentiableAt (by norm_num)
  have hg1 := hg.differentiableAt (by norm_num)
  have hfd := differentiableAt_d1 hf k
  have hgd := differentiableAt_d1 hg k
  rw [d2_eq]
  show fderiv ℝ (d1 (fun z => f z * g z) k) x (axis i) = _
  rw [h1.fderiv_eq]
  change d1 (fun z => d1 f k z * g z + f z * d1 g k z) i x = _
  rw [d1_add (f := fun z => d1 f k z * g z) (g := fun z => f z * d1 g k z) (hfd.mul hg1)
    (hf1.mul hgd), d1_mul hfd hg1, d1_mul hf1 hgd]
  simp only [d2_eq]
  ring

theorem d2_eq_fderiv {u : E n → ℂ} {x : E n} (h : ContDiffAt ℝ 2 u x) (i k : Fin n) :
    d2 u i k x = fderiv ℝ (fderiv ℝ u) x (axis i) (axis k) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (axis k) x)).fderiv
  unfold d2
  rw [this]; simp

theorem d2_symm {f : E n → ℂ} {x : E n} (hf : ContDiffAt ℝ 2 f x) (i k : Fin n) :
    d2 f i k x = d2 f k i x := by
  have hs : IsSymmSndFDerivAt ℝ f x :=
    hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  rw [d2_eq_fderiv hf, d2_eq_fderiv hf]
  exact hs (axis i) (axis k)

theorem Op.app_eq_d (L : Op n) {u : E n → ℂ} {x : E n} (hu : ContDiffAt ℝ 2 u x) :
    L.app u x = -(∑ i, ∑ k, L.a x i k * d2 u i k x) + ∑ i, L.b x i * d1 u i x + L.c x * u x := by
  simp only [Op.app, Op.jet, d2_eq_fderiv hu]
  rfl

/-- The operator whose action `Lt L` on smooth functions is the formal transpose of `L`. -/
def Lt (L : Op n) : Op n where
  a := L.a
  b x k := -(∑ i, (d1 (fun z => L.a z i k) i x + d1 (fun z => L.a z k i) i x)) - L.b x k
  c x := L.c x - ∑ i, ∑ k, d2 (fun z => L.a z i k) i k x - ∑ i, d1 (fun z => L.b z i) i x


theorem Op.appT_eq (L : Op n) {U : Set (E n)} (hU : IsOpen U)
    (ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => L.a x i k) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => L.b x i) U) {v : E n → ℂ} {x : E n}
    (hv : ContDiffAt ℝ 2 v x) (hx : x ∈ U) : L.appT v x = (Lt L).app v x := by
  have haik : ∀ i k, ContDiffAt ℝ 2 (fun z => L.a z i k) x := fun i k =>
    ((ha i k).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hbi : ∀ i, ContDiffAt ℝ 2 (fun z => L.b z i) x := fun i =>
    ((hb i).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hv1 := hv.differentiableAt (by norm_num)
  have e1 : ∑ i, ∑ k, d2 (fun z => L.a z i k * v z) i k x =
      ∑ i, ∑ k, (d2 (fun z => L.a z i k) i k x * v x +
        d1 (fun z => L.a z i k) k x * d1 v i x + d1 (fun z => L.a z i k) i x * d1 v k x +
        L.a x i k * d2 v i k x) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => d2_mul (haik i k) hv i k
  have e2 : ∑ i, d1 (fun z => L.b z i * v z) i x =
      ∑ i, (d1 (fun z => L.b z i) i x * v x + L.b x i * d1 v i x) :=
    Finset.sum_congr rfl fun i _ => d1_mul ((hbi i).differentiableAt (by norm_num)) hv1 i
  rw [Op.appT, e1, e2, Op.app_eq_d _ hv]
  simp only [Lt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    add_mul, sub_mul, neg_mul, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i k => d1 (fun z => L.a z i k) i x * d1 v k x)]
  ring


theorem d1_finsum {ι : Type*} (s : Finset ι) {f : ι → E n → ℂ} {x : E n}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) (i : Fin n) :
    d1 (fun z => ∑ j ∈ s, f j z) i x = ∑ j ∈ s, d1 (f j) i x := by
  unfold d1
  rw [fderiv_fun_sum hf]; simp

theorem d1_neg' {f : E n → ℂ} {x : E n} (i : Fin n) :
    d1 (fun z => -f z) i x = -d1 f i x := by
  unfold d1
  rw [fderiv_fun_neg]; simp

theorem contDiffOn_d1 {U : Set (E n)} (hU : IsOpen U) {f : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (k : Fin n) : ContDiffOn ℝ ∞ (d1 f k) U := by
  unfold d1
  exact (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem lInfLoc_of_continuousOn {U : Set (E n)} {g : E n → ℂ} (hg : ContinuousOn g U) :
    LInfLoc U g := by
  intro K hKU hKc
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hc' := hg.mono hKU
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hc'
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  exact MemLp.of_bound (hc'.aestronglyMeasurable hKm) C
    ((ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx => hC x hx))

theorem LInfLoc.add' {U : Set (E n)} {f g : E n → ℂ} (hf : LInfLoc U f) (hg : LInfLoc U g) :
    LInfLoc U (fun x => f x + g x) := fun K hK hKc => (hf K hK hKc).add (hg K hK hKc)

theorem LInfLoc.sub' {U : Set (E n)} {f g : E n → ℂ} (hf : LInfLoc U f) (hg : LInfLoc U g) :
    LInfLoc U (fun x => f x - g x) := fun K hK hKc => (hf K hK hKc).sub (hg K hK hKc)

theorem LInfLoc.cmul {U : Set (E n)} {f g : E n → ℂ} (hf : LInfLoc U f)
    (hg : ContinuousOn g U) : LInfLoc U (fun x => g x * f x) := by
  intro K hKU hKc
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hc' := hg.mono hKU
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hc'
  have h1 : MemLp (fun x => ((|C| : ℝ) : ℂ) * f x) ⊤ (volume.restrict K) :=
    (hf K hKU hKc).const_mul _
  refine h1.of_le ((hc'.aestronglyMeasurable hKm).mul (hf K hKU hKc).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (((hC x hx).trans (le_abs_self C)).trans_eq (abs_abs C).symm) (norm_nonneg _)


theorem Lt_Lt_coeff (L : Op n) {U : Set (E n)} (hU : IsOpen U)
    (ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => L.a x i k) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => L.b x i) U) {x : E n} (hx : x ∈ U) :
    (Lt (Lt L)).b x = L.b x ∧ (Lt (Lt L)).c x = L.c x := by
  have haik : ∀ i k, ContDiffAt ℝ 2 (fun z => L.a z i k) x := fun i k =>
    ((ha i k).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  constructor
  · funext k
    simp only [Lt]
    ring
  · have hβ : ∀ i, d1 (fun z => (Lt L).b z i) i x =
        -(∑ j, (d2 (fun z => L.a z j i) i j x + d2 (fun z => L.a z i j) i j x)) -
          d1 (fun z => L.b z i) i x := by
      intro i
      have hd1 : ∀ j, DifferentiableAt ℝ (d1 (fun z => L.a z j i) j) x := fun j =>
        differentiableAt_d1 (haik j i) j
      have hd2 : ∀ j, DifferentiableAt ℝ (d1 (fun z => L.a z i j) j) x := fun j =>
        differentiableAt_d1 (haik i j) j
      have hbi : DifferentiableAt ℝ (fun z => L.b z i) x :=
        ((hb i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      have hs : DifferentiableAt ℝ (fun z => ∑ j, (d1 (fun w => L.a w j i) j z +
          d1 (fun w => L.a w i j) j z)) x :=
        DifferentiableAt.fun_sum fun j _ => (hd1 j).add (hd2 j)
      have e1 := d1_sub (f := fun z => -(∑ j, (d1 (fun w => L.a w j i) j z +
        d1 (fun w => L.a w i j) j z))) (g := fun z => L.b z i) (x := x) hs.neg hbi i
      have e2 := d1_neg' (f := fun z => ∑ j, (d1 (fun w => L.a w j i) j z +
        d1 (fun w => L.a w i j) j z)) (x := x) i
      have e3 := d1_finsum (Finset.univ : Finset (Fin n)) (f := fun j z => d1 (fun w => L.a w j i) j z +
        d1 (fun w => L.a w i j) j z) (x := x) (fun j _ => (hd1 j).add (hd2 j)) i
      have e4 : ∀ j, d1 (fun z => d1 (fun w => L.a w j i) j z + d1 (fun w => L.a w i j) j z) i x =
          d2 (fun z => L.a z j i) i j x + d2 (fun z => L.a z i j) i j x := fun j =>
        d1_add (hd1 j) (hd2 j) i
      beta_reduce at e1 e2 e3
      show d1 (fun z => -(∑ j, (d1 (fun w => L.a w j i) j z + d1 (fun w => L.a w i j) j z)) -
        L.b z i) i x = _
      rw [e1, e2, e3]
      simp only [e4]
    have hc : (Lt (Lt L)).c x = (Lt L).c x - ∑ i, ∑ k, d2 (fun z => (Lt L).a z i k) i k x -
        ∑ i, d1 (fun z => (Lt L).b z i) i x := rfl
    rw [hc, Finset.sum_congr rfl (fun i _ => hβ i)]
    simp only [Lt]
    have hsym : ∑ i, ∑ j, d2 (fun z => L.a z j i) i j x = ∑ i, ∑ j, d2 (fun z => L.a z i j) i j x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => d2_symm (haik j i) i j
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    linear_combination hsym

theorem d1_eq_zero_of_eventuallyEq {u : E n → ℂ} {x : E n} (h : u =ᶠ[nhds x] 0) (i : Fin n) :
    d1 u i x = 0 := by
  unfold d1; rw [h.fderiv_eq]; simp

theorem d2_eq_zero_of_eventuallyEq {u : E n → ℂ} {x : E n} (h : u =ᶠ[nhds x] 0) (i k : Fin n) :
    d2 u i k x = 0 := by
  have h2 : (fun z => fderiv ℝ u z (axis k)) =ᶠ[nhds x] 0 := by
    filter_upwards [h.eventuallyEq_nhds] with z hz
    simp [hz.fderiv_eq]
  unfold d2; rw [h2.fderiv_eq]; simp

theorem app_appT_zero' (L : Op n) {v : E n → ℂ} {x : E n} (hv : v =ᶠ[nhds x] 0) :
    L.app v x = 0 ∧ L.appT v x = 0 := by
  have h1 : fderiv ℝ v =ᶠ[nhds x] 0 := by
    filter_upwards [hv.eventuallyEq_nhds] with z hz
    simp [hz.fderiv_eq]
  have h2 : fderiv ℝ (fderiv ℝ v) x = 0 := by rw [h1.fderiv_eq]; simp
  constructor
  · simp [Op.app, Op.jet, h2, hv.eq_of_nhds, h1.eq_of_nhds]
  · have hz : ∀ i k, (fun z => L.a z i k * v z) =ᶠ[nhds x] 0 := fun i k => by
      filter_upwards [hv] with z hz; simp [hz]
    have hz' : ∀ i, (fun z => L.b z i * v z) =ᶠ[nhds x] 0 := fun i => by
      filter_upwards [hv] with z hz; simp [hz]
    simp [Op.appT, d2_eq_zero_of_eventuallyEq (hz _ _), d1_eq_zero_of_eventuallyEq (hz' _),
      hv.eq_of_nhds]

theorem app_appT_zero (L : Op n) {v : E n → ℂ} {x : E n} (hx : x ∉ tsupport v) :
    L.app v x = 0 ∧ L.appT v x = 0 :=
  app_appT_zero' L (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem Op.appT_Lt (L : Op n) {U : Set (E n)} (hU : IsOpen U)
    (ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => L.a x i k) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => L.b x i) U) {v : E n → ℂ} (hv : ContDiff ℝ ∞ v)
    (hs : tsupport v ⊆ U) (x : E n) : (Lt L).appT v x = L.app v x := by
  by_cases hx : x ∈ U
  · have hb' : ∀ i, ContDiffOn ℝ ∞ (fun x => (Lt L).b x i) U := by
      intro i
      have h1 : ∀ j, ContDiffOn ℝ ∞ (fun z => d1 (fun w => L.a w j i) j z) U :=
        fun j => contDiffOn_d1 hU (ha j i) j
      have h2 : ∀ j, ContDiffOn ℝ ∞ (fun z => d1 (fun w => L.a w i j) j z) U :=
        fun j => contDiffOn_d1 hU (ha i j) j
      exact (ContDiffOn.sum fun j _ => (h1 j).add (h2 j)).neg.sub (hb i)
    have hv2 : ContDiffAt ℝ 2 v x := hv.contDiffAt.of_le (by simp)
    rw [Op.appT_eq (Lt L) hU ha hb' hv2 hx, Op.app_eq_d _ hv2, Op.app_eq_d _ hv2]
    obtain ⟨hb2, hc2⟩ := Lt_Lt_coeff L hU ha hb hx
    rw [hb2, hc2]
    rfl
  · have hx' : x ∉ tsupport v := fun h => hx (hs h)
    rw [(app_appT_zero _ hx').2, (app_appT_zero _ hx').1]


theorem Lt_admissible {L : Op n} {U : Set (E n)} (hU : IsOpen U) (hL : L.Admissible U) :
    (Lt L).Admissible U := by
  obtain ⟨ha, hb, hc, κ, m, hκ, hκ0, hm, ham⟩ := hL
  refine ⟨ha, ?_, ?_, κ, m, hκ, hκ0, hm, ham⟩
  · intro i
    have h1 : ∀ j, ContDiffOn ℝ ∞ (fun z => d1 (fun w => L.a w j i) j z) U :=
      fun j => contDiffOn_d1 hU (ha j i) j
    have h2 : ∀ j, ContDiffOn ℝ ∞ (fun z => d1 (fun w => L.a w i j) j z) U :=
      fun j => contDiffOn_d1 hU (ha i j) j
    exact (ContDiffOn.sum fun j _ => (h1 j).add (h2 j)).neg.sub (hb i)
  · have hX : ContinuousOn (fun x => ∑ i, ∑ k, d2 (fun z => L.a z i k) i k x) U :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ =>
        (contDiffOn_d1 hU (contDiffOn_d1 hU (ha i k) k) i).continuousOn
    have hY : ContinuousOn (fun x => ∑ i, d1 (fun z => L.b z i) i x) U :=
      continuousOn_finsetSum _ fun i _ => (contDiffOn_d1 hU (hb i) i).continuousOn
    exact LInfLoc.sub' (LInfLoc.sub' hc (lInfLoc_of_continuousOn hX)) (lInfLoc_of_continuousOn hY)

/-- Division of an operator by a multiplier. -/
def Nrm (κ : E n → ℂ) (L : Op n) : Op n where
  a x := (κ x)⁻¹ • L.a x
  b x k := (κ x)⁻¹ * L.b x k
  c x := (κ x)⁻¹ * L.c x

theorem Nrm_appT (κ : E n → ℂ) (L : Op n) (v : E n → ℂ) :
    (Nrm κ L).appT v = L.appT (fun z => (κ z)⁻¹ * v z) := by
  funext x
  have h1 : ∀ i k, (fun z => ((Nrm κ L).a z) i k * v z) =
      fun z => L.a z i k * ((κ z)⁻¹ * v z) := fun i k => by
    funext z; simp only [Nrm, Matrix.smul_apply, smul_eq_mul]; ring
  have h2 : ∀ i, (fun z => (Nrm κ L).b z i * v z) = fun z => L.b z i * ((κ z)⁻¹ * v z) :=
    fun i => by funext z; simp only [Nrm]; ring
  simp only [Op.appT, h1, h2]
  simp only [Nrm]
  ring

theorem Nrm_data {L : Op n} {U : Set (E n)} (hL : L.Admissible U) :
    ∃ κ : E n → ℂ, ContDiffOn ℝ ∞ κ U ∧ (∀ x ∈ U, κ x ≠ 0) ∧
      (∀ i k, ContDiffOn ℝ ∞ (fun x => (Nrm κ L).a x i k) U) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun x => (Nrm κ L).b x i) U) ∧ LInfLoc U (Nrm κ L).c ∧
      ∃ m : E n → Matrix (Fin n) (Fin n) ℝ, SmoothElliptic U m ∧
        ∀ x ∈ U, (Nrm κ L).a x = cplx (m x) := by
  obtain ⟨ha, hb, hc, κ, m, hκ, hκ0, hm, ham⟩ := hL
  refine ⟨κ, hκ, hκ0, ?_, ?_, ?_, m, hm, ?_⟩
  · intro i k
    have := (hκ.inv hκ0).mul (ha i k)
    simpa [Nrm, Matrix.smul_apply] using this
  · intro i
    exact (hκ.inv hκ0).mul (hb i)
  · exact LInfLoc.cmul hc (hκ.inv hκ0).continuousOn
  · intro x hx
    simp only [Nrm, ham x hx, smul_smul, inv_mul_cancel₀ (hκ0 x hx), one_smul]

theorem contDiff_inv_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    (hU : IsOpen U) {κ : X → ℂ} (hκ : ContDiffOn ℝ ∞ κ U) (hκ0 : ∀ x ∈ U, κ x ≠ 0)
    {v : X → ℂ} (hv : ContDiff ℝ ∞ v) (hs : tsupport v ⊆ U) :
    ContDiff ℝ ∞ (fun z => (κ z)⁻¹ * v z) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact ((hκ.inv hκ0).contDiffAt (hU.mem_nhds hx)).mul hv.contDiffAt
  · have : v =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (this.mono fun z hz => by have hz' : v z = 0 := hz; simp [hz'])

end LocalCalderon.Thm21.PU
