module

public import Proof.LocalCalderon.PropGermC4Bridge
import Mathlib

/-! Strictness of the weights `ψᵢ` of `prop_germ`: the cone condition at a point gives `StrictAt`
there (`strictAt_of_cone`), and `StrictAt` persists in a neighbourhood (`strictAt_nhds`). The
openness uses the penalized quadratic form `Φ(x,u) = H(w,w) + H(e,e)|w|² + ⟨u,e⟩²`, `w = u - ⟨u,e⟩e`,
which is positive for `u ≠ 0` iff `StrictAt` holds, and is jointly continuous. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PG
open Set Filter Topology Matrix
open scoped ContDiff

variable {n : ℕ}

theorem gInner_comm {g : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n} (hG : (g x).PosDef)
    (v w : Fin n → ℝ) : gInner g x v w = gInner g x w v := by
  rw [gInner_eq, gInner_eq]
  have hs : (g x)ᵀ = g x := by simpa using hG.isHermitian.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]

theorem gInner_smul_left (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (c : ℝ) (v w : Fin n → ℝ) :
    gInner g x (c • v) w = c * gInner g x v w := by
  rw [gInner_eq, gInner_eq, smul_dotProduct, smul_eq_mul]

theorem gInner_smul_right (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (c : ℝ) (v w : Fin n → ℝ) :
    gInner g x v (c • w) = c * gInner g x v w := by
  rw [gInner_eq, gInner_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem gInner_sub_left (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (u v w : Fin n → ℝ) :
    gInner g x (u - v) w = gInner g x u w - gInner g x v w := by
  rw [gInner_eq, gInner_eq, gInner_eq, sub_dotProduct]

theorem gInner_sub_right (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (u v w : Fin n → ℝ) :
    gInner g x u (v - w) = gInner g x u v - gInner g x u w := by
  rw [gInner_eq, gInner_eq, gInner_eq, Matrix.mulVec_sub, dotProduct_sub]

theorem gInner_zero_left (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (w : Fin n → ℝ) :
    gInner g x 0 w = 0 := by rw [gInner_eq]; simp

theorem gInner_zero_right (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (w : Fin n → ℝ) :
    gInner g x w 0 = 0 := by rw [gInner_eq]; simp

theorem gInner_pos {g : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n} (hG : (g x).PosDef)
    {w : Fin n → ℝ} (hw : w ≠ 0) : 0 < gInner g x w w := by
  rw [gInner_eq]; simpa using hG.dotProduct_mulVec_pos hw

theorem qf_smul_smul (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (u v : Fin n → ℝ) :
    qf P (c • u) (c • v) = c ^ 2 * qf P u v := by
  rw [qf_eq, qf_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

theorem qf_sub_left (P : Matrix (Fin n) (Fin n) ℝ) (u v w : Fin n → ℝ) :
    qf P (u - v) w = qf P u w - qf P v w := by
  rw [qf_eq, qf_eq, qf_eq, sub_dotProduct]

theorem qf_sub_right (P : Matrix (Fin n) (Fin n) ℝ) (u v w : Fin n → ℝ) :
    qf P u (v - w) = qf P u v - qf P u w := by
  rw [qf_eq, qf_eq, qf_eq, Matrix.mulVec_sub, dotProduct_sub]

theorem qf_zero_left (P : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) : qf P 0 w = 0 := by
  rw [qf_eq]; simp

theorem qf_zero_right (P : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) : qf P w 0 = 0 := by
  rw [qf_eq]; simp

/-! The data of `StrictAt`, named. -/

/-- The covariant Hessian matrix. -/
def hessM (g : E n → Matrix (Fin n) (Fin n) ℝ) (ψ : E n → ℝ) (x : E n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => d2 ψ i j x - ∑ k, christoffel g x k i j * d1 ψ k x

theorem covHess_eq (g : E n → Matrix (Fin n) (Fin n) ℝ) (ψ : E n → ℝ) (x : E n) (v w : Fin n → ℝ) :
    covHess g ψ x v w = qf (hessM g ψ x) v w := rfl

def Nn (g : E n → Matrix (Fin n) (Fin n) ℝ) (ψ : E n → ℝ) (x : E n) : ℝ :=
  Real.sqrt (gInner g x (gradVec g ψ x) (gradVec g ψ x))

def eV (g : E n → Matrix (Fin n) (Fin n) ℝ) (ψ : E n → ℝ) (x : E n) : Fin n → ℝ :=
  (Nn g ψ x)⁻¹ • gradVec g ψ x

theorem gradVec_eq (g : E n → Matrix (Fin n) (Fin n) ℝ) (ψ : E n → ℝ) (x : E n) :
    gradVec g ψ x = grF g x (fun l => d1 ψ l x) := rfl

theorem strictAt_iff (g : E n → Matrix (Fin n) (Fin n) ℝ) (ψ : E n → ℝ) (x : E n) :
    StrictAt g ψ x ↔ fderiv ℝ ψ x ≠ 0 ∧ ∀ v : Fin n → ℝ, gInner g x v (eV g ψ x) = 0 →
      gInner g x v v = 1 → 0 < covHess g ψ x (eV g ψ x) (eV g ψ x) + covHess g ψ x v v := Iff.rfl

theorem exists_ne_of_fderiv {ψ : E n → ℝ} {x : E n} (h : ∃ i, d1 ψ i x ≠ 0) : fderiv ℝ ψ x ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  intro h0
  apply hi
  unfold d1
  rw [h0]; rfl

/-- The penalized form. -/
def Phi (g : E n → Matrix (Fin n) (Fin n) ℝ) (ψ : E n → ℝ) (x : E n) (u : Fin n → ℝ) : ℝ :=
  covHess g ψ x (u - gInner g x u (eV g ψ x) • eV g ψ x) (u - gInner g x u (eV g ψ x) • eV g ψ x) +
    covHess g ψ x (eV g ψ x) (eV g ψ x) *
      gInner g x (u - gInner g x u (eV g ψ x) • eV g ψ x) (u - gInner g x u (eV g ψ x) • eV g ψ x) +
    gInner g x u (eV g ψ x) ^ 2

theorem eV_norm {g : E n → Matrix (Fin n) (Fin n) ℝ} {ψ : E n → ℝ} {x : E n} (hG : (g x).PosDef)
    (hr : ∃ i, d1 ψ i x ≠ 0) : gInner g x (eV g ψ x) (eV g ψ x) = 1 := by
  have hp := gInner_gr_pos hG hr
  have hN : 0 < Nn g ψ x := Real.sqrt_pos.2 hp
  have hN2 : Nn g ψ x ^ 2 = gInner g x (gradVec g ψ x) (gradVec g ψ x) :=
    Real.sq_sqrt hp.le
  unfold eV
  rw [gInner_smul_left, gInner_smul_right, ← mul_assoc, ← hN2]
  field_simp

theorem phi_smul {g : E n → Matrix (Fin n) (Fin n) ℝ} {ψ : E n → ℝ} {x : E n} (t : ℝ)
    (u : Fin n → ℝ) : Phi g ψ x (t • u) = t ^ 2 * Phi g ψ x u := by
  unfold Phi
  have h1 : t • u - gInner g x (t • u) (eV g ψ x) • eV g ψ x =
      t • (u - gInner g x u (eV g ψ x) • eV g ψ x) := by
    rw [gInner_smul_left, smul_sub, smul_smul]
  rw [h1, covHess_eq, covHess_eq, covHess_eq, qf_smul_smul, gInner_smul_left, gInner_smul_right,
    gInner_smul_left]
  ring

theorem phi_pos {g : E n → Matrix (Fin n) (Fin n) ℝ} {ψ : E n → ℝ} {x : E n} (hG : (g x).PosDef)
    (hr : ∃ i, d1 ψ i x ≠ 0)
    (hs : ∀ v : Fin n → ℝ, gInner g x v (eV g ψ x) = 0 → gInner g x v v = 1 →
      0 < covHess g ψ x (eV g ψ x) (eV g ψ x) + covHess g ψ x v v)
    {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < Phi g ψ x u := by
  have hee := eV_norm hG hr
  set e := eV g ψ x with he
  set s := gInner g x u e with hsd
  set w := u - s • e with hw
  have hwe : gInner g x w e = 0 := by
    rw [hw, gInner_sub_left, gInner_smul_left, hee]; simp [hsd]
  unfold Phi
  rw [← he, ← hsd, ← hw]
  by_cases hw0 : w = 0
  · have hs0 : s ≠ 0 := by
      intro h0
      apply hu
      have : u = s • e + w := by rw [hw]; abel
      rw [this, h0, hw0]; simp
    rw [hw0]
    simp only [covHess_eq, qf_zero_left, qf_zero_right, gInner_zero_left, gInner_zero_right]
    simpa using pow_pos (abs_pos.2 hs0) 2 |>.trans_eq' (by simp)
  · have hww := gInner_pos hG hw0
    set t := Real.sqrt (gInner g x w w) with ht
    have htp : 0 < t := Real.sqrt_pos.2 hww
    have ht2 : t ^ 2 = gInner g x w w := Real.sq_sqrt hww.le
    have h := hs (t⁻¹ • w) (by rw [gInner_smul_left, hwe]; simp) (by
      rw [gInner_smul_left, gInner_smul_right, ← mul_assoc, ← ht2]; field_simp)
    rw [covHess_eq, covHess_eq, qf_smul_smul] at h
    have hww' : covHess g ψ x w w + covHess g ψ x e e * gInner g x w w =
        t ^ 2 * (covHess g ψ x e e + t⁻¹ ^ 2 * covHess g ψ x w w) := by
      rw [covHess_eq, covHess_eq, ← ht2]; field_simp; ring
    have : 0 < covHess g ψ x w w + covHess g ψ x e e * gInner g x w w := by
      rw [hww']; exact mul_pos (pow_pos htp 2) (by rw [covHess_eq]; exact h)
    nlinarith [sq_nonneg s]

theorem strictAt_of_phi {g : E n → Matrix (Fin n) (Fin n) ℝ} {ψ : E n → ℝ} {x : E n}
    (hr : ∃ i, d1 ψ i x ≠ 0) (hphi : ∀ u : Fin n → ℝ, u ≠ 0 → 0 < Phi g ψ x u) :
    StrictAt g ψ x := by
  refine (strictAt_iff g ψ x).2 ⟨exists_ne_of_fderiv hr, fun v h0 h1 => ?_⟩
  have hv : v ≠ 0 := by
    intro h; rw [h, gInner_zero_left] at h1; exact zero_ne_one h1
  have := hphi v hv
  unfold Phi at this
  rw [h0] at this
  simp [h1] at this
  linarith

theorem continuousAt_inv_matrix {g : E n → Matrix (Fin n) (Fin n) ℝ} {x₀ : E n}
    (hG : (g x₀).PosDef) (hgc : ∀ i j, ContinuousAt (fun x => g x i j) x₀) (k l : Fin n) :
    ContinuousAt (fun x => (g x)⁻¹ k l) x₀ := by
  have hg : ContinuousAt g x₀ :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => hgc i j
  have hdet : (g x₀).det ≠ 0 := hG.det_pos.ne'
  have h1 : ContinuousAt Ring.inverse (g x₀).det := by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet
  have h2 : ContinuousAt (fun x => (g x)⁻¹) x₀ := (continuousAt_matrix_inv (g x₀) h1).comp hg
  exact continuousAt_pi.1 (continuousAt_pi.1 h2 k) l

theorem contDiff_d1_top' {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (k : Fin n) :
    ContDiff ℝ ∞ (d1 f k) := by
  unfold d1
  exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem continuousAt_phi {g : E n → Matrix (Fin n) (Fin n) ℝ} {ψ : E n → ℝ} {x₀ : E n}
    (hψ : ContDiff ℝ ∞ ψ) (hG : (g x₀).PosDef) (hgc : ∀ i j, ContinuousAt (fun x => g x i j) x₀)
    (hΓ : ∀ k i j, ContinuousAt (fun x => christoffel g x k i j) x₀) (hr : ∃ i, d1 ψ i x₀ ≠ 0)
    (u : Fin n → ℝ) :
    ContinuousAt (fun p : E n × (Fin n → ℝ) => Phi g ψ p.1 p.2) (x₀, u) := by
  have hr1 : ∀ k, Continuous (d1 ψ k) := fun k => (contDiff_d1_top' hψ k).continuous
  have hr2 : ∀ i j, Continuous (d2 ψ i j) := fun i j =>
    (contDiff_d1_top' (contDiff_d1_top' hψ j) i).continuous
  have hgrad : ∀ k, ContinuousAt (fun x => gradVec g ψ x k) x₀ := by
    intro k
    have := continuousAt_inv_matrix hG hgc
    unfold gradVec
    have h3 : ∀ l, ContinuousAt (fun x => (g x)⁻¹ k l) x₀ := this k
    fun_prop
  have hN : ContinuousAt (fun x => Nn g ψ x) x₀ := by
    unfold Nn gInner
    fun_prop
  have hNpos : Nn g ψ x₀ ≠ 0 := (Real.sqrt_pos.2 (gInner_gr_pos hG hr)).ne'
  have hNi : ContinuousAt (fun x => (Nn g ψ x)⁻¹) x₀ := hN.inv₀ hNpos
  have hA : ∀ i j, ContinuousAt (fun p : E n × (Fin n → ℝ) => g p.1 i j) (x₀, u) := fun i j =>
    (hgc i j).comp (x := (x₀, u)) (f := Prod.fst) continuousAt_fst
  have hB : ∀ k i j, ContinuousAt (fun p : E n × (Fin n → ℝ) => christoffel g p.1 k i j) (x₀, u) :=
    fun k i j => (hΓ k i j).comp (x := (x₀, u)) (f := Prod.fst) continuousAt_fst
  have hC : ∀ k, ContinuousAt (fun p : E n × (Fin n → ℝ) => gradVec g ψ p.1 k) (x₀, u) := fun k =>
    (hgrad k).comp (x := (x₀, u)) (f := Prod.fst) continuousAt_fst
  have hD : ContinuousAt (fun p : E n × (Fin n → ℝ) => (Nn g ψ p.1)⁻¹) (x₀, u) :=
    hNi.comp (x := (x₀, u)) (f := Prod.fst) continuousAt_fst
  have hE : ∀ k, ContinuousAt (fun p : E n × (Fin n → ℝ) => d1 ψ k p.1) (x₀, u) := fun k =>
    ((hr1 k).comp continuous_fst).continuousAt
  have hF : ∀ i j, ContinuousAt (fun p : E n × (Fin n → ℝ) => d2 ψ i j p.1) (x₀, u) := fun i j =>
    ((hr2 i j).comp continuous_fst).continuousAt
  unfold Phi covHess gInner eV
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

theorem strictAt_nhds {g : E n → Matrix (Fin n) (Fin n) ℝ} {ψ : E n → ℝ} {x₀ : E n}
    (hψ : ContDiff ℝ ∞ ψ) (hG : (g x₀).PosDef) (hgc : ∀ i j, ContinuousAt (fun x => g x i j) x₀)
    (hΓ : ∀ k i j, ContinuousAt (fun x => christoffel g x k i j) x₀) (hr : ∃ i, d1 ψ i x₀ ≠ 0)
    (hs : StrictAt g ψ x₀) : ∀ᶠ x in 𝓝 x₀, StrictAt g ψ x := by
  have h0 : ∀ u : Fin n → ℝ, u ≠ 0 → 0 < Phi g ψ x₀ u := fun u hu =>
    phi_pos hG hr ((strictAt_iff g ψ x₀).1 hs).2 hu
  have htube : ∀ᶠ x in 𝓝 x₀, ∀ u ∈ Metric.sphere (0 : Fin n → ℝ) 1, 0 < Phi g ψ x u := by
    refine (isCompact_sphere (0 : Fin n → ℝ) 1).eventually_forall_of_forall_eventually fun u hu => ?_
    have hu0 : u ≠ 0 := by
      rintro rfl; simp at hu
    exact (continuousAt_phi hψ hG hgc hΓ hr u).eventually (lt_mem_nhds (h0 u hu0))
  obtain ⟨i₀, hi₀⟩ := hr
  have hnz : ∀ᶠ x in 𝓝 x₀, d1 ψ i₀ x ≠ 0 :=
    (contDiff_d1_top' hψ i₀).continuous.continuousAt.eventually_ne hi₀
  filter_upwards [htube, hnz] with x hx hxr
  refine strictAt_of_phi ⟨i₀, hxr⟩ fun u hu => ?_
  have hnorm : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hmem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    simpa [Metric.mem_sphere, norm_smul, hnorm.ne'] using inv_mul_cancel₀ hnorm.ne'
  have := hx _ hmem
  have hu' : u = ‖u‖ • (‖u‖⁻¹ • u) := by rw [smul_inv_smul₀ hnorm.ne']
  rw [hu', phi_smul]
  exact mul_pos (pow_pos hnorm 2) this

theorem strictAt_of_cone {g : E n → Matrix (Fin n) (Fin n) ℝ} {ψ : E n → ℝ} {x : E n}
    (hG : (g x).PosDef) (hr : ∃ i, d1 ψ i x ≠ 0) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ i j, hessM g ψ x i j = P i j)
    (hcone : ∀ v : Fin n → ℝ, gInner g x v (aF g x (fun l => d1 ψ l x)) = 0 →
      gInner g x v v = gInner g x (aF g x (fun l => d1 ψ l x)) (aF g x (fun l => d1 ψ l x)) →
      0 < qf P (aF g x (fun l => d1 ψ l x)) (aF g x (fun l => d1 ψ l x)) +
        qf P v v) : StrictAt g ψ x := by
  have hPe : hessM g ψ x = P := by ext i j; exact hP i j
  refine (strictAt_iff g ψ x).2 ⟨exists_ne_of_fderiv hr, fun v h0 h1 => ?_⟩
  have hee := eV_norm hG hr
  have hp := gInner_gr_pos hG hr
  have hN : 0 < Nn g ψ x := Real.sqrt_pos.2 hp
  have hN2 : Nn g ψ x ^ 2 = gInner g x (gradVec g ψ x) (gradVec g ψ x) := Real.sq_sqrt hp.le
  have ha : aF g x (fun l => d1 ψ l x) = (Nn g ψ x)⁻¹ • eV g ψ x := by
    unfold aF eV
    rw [smul_smul, ← gradVec_eq, ← hN2, ← inv_pow, pow_two]
  rw [ha] at hcone
  have := hcone ((Nn g ψ x)⁻¹ • v) (by
      rw [gInner_smul_left, gInner_smul_right, h0]; simp) (by
      rw [gInner_smul_left, gInner_smul_right, gInner_smul_left, gInner_smul_right, hee, h1])
  rw [qf_smul_smul, qf_smul_smul] at this
  rw [covHess_eq, covHess_eq, hPe]
  have h2 : 0 < (Nn g ψ x)⁻¹ ^ 2 * (qf P (eV g ψ x) (eV g ψ x) + qf P v v) := by linarith
  exact pos_of_mul_pos_right h2 (by positivity)

end LocalCalderon.Thm21.PG
