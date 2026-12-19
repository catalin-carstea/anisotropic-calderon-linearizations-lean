module

public import Proof.LocalCalderon.CollarDefs
import Mathlib

/-! # D2′: `radius_bounds` (TeX 850–854) -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace D1

theorem d1_comp {u : E n → ℝ} {f : ℝ → ℝ} {x : E n} (hu : DifferentiableAt ℝ u x)
    (hf : DifferentiableAt ℝ f (u x)) (k : Fin n) :
    d1 (fun z => f (u z)) k x = deriv f (u x) * d1 u k x := by
  unfold d1
  have := (hf.hasDerivAt.comp_hasFDerivAt x hu.hasFDerivAt).fderiv
  rw [show (fun z => f (u z)) = f ∘ u from rfl, this]
  simp

theorem d2_comp {u : E n → ℝ} {f : ℝ → ℝ} {x : E n} (hu : ContDiffAt ℝ 2 u x)
    (hf : ContDiff ℝ 2 f) (i j : Fin n) :
    d2 (fun z => f (u z)) i j x =
      deriv (deriv f) (u x) * d1 u i x * d1 u j x + deriv f (u x) * d2 u i j x := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf' : Differentiable ℝ (deriv f) :=
    (hf.iterate_deriv' 1 1).differentiable (by norm_num)
  have hev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 u z := hu.eventually (by simp)
  have hev' : (fun z => fderiv ℝ (fun z => f (u z)) z (axis j)) =ᶠ[𝓝 x]
      fun z => deriv f (u z) * fderiv ℝ u z (axis j) := by
    filter_upwards [hev] with z hz
    have h := d1_comp (u := u) (f := f) (x := z) (hz.differentiableAt (by norm_num))
      (hdf _) j
    simpa [d1] using h
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hfu : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  have hA : HasFDerivAt (fun z => fderiv ℝ u z (axis j))
      ((fderiv ℝ (fun z => fderiv ℝ u z (axis j)) x)) x := by
    refine DifferentiableAt.hasFDerivAt ?_
    exact (hfu.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
  have hB : HasFDerivAt (fun z => deriv f (u z))
      ((deriv (deriv f) (u x)) • fderiv ℝ u x) x :=
    (hdf' (u x)).hasDerivAt.comp_hasFDerivAt x hu1.hasFDerivAt
  unfold d2
  rw [hev'.fderiv_eq]
  have hM := (hB.mul hA).fderiv
  have hM' : fderiv ℝ (fun z => deriv f (u z) * (fderiv ℝ u z) (axis j)) x =
      fderiv ℝ ((fun z => deriv f (u z)) * fun z => (fderiv ℝ u z) (axis j)) x := rfl
  rw [hM', hM]
  simp [d1, mul_comm, mul_left_comm, add_comm]

theorem covHess_comp {g : MetricField n} {u : E n → ℝ} {f : ℝ → ℝ} {x : E n}
    (hu : ContDiffAt ℝ 2 u x) (hf : ContDiff ℝ 2 f) (v : Fin n → ℝ) :
    covHess g (fun z => f (u z)) x v v =
      deriv f (u x) * covHess g u x v v +
        deriv (deriv f) (u x) * (∑ i, d1 u i x * v i) ^ 2 := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ f (u x) :=
    (hf.differentiable (by norm_num)) (u x)
  have h : ∀ i j, (d2 (fun z => f (u z)) i j x -
        ∑ k, christoffel g x k i j * d1 (fun z => f (u z)) k x) * v i * v j =
      deriv f (u x) * ((d2 u i j x - ∑ k, christoffel g x k i j * d1 u k x) * v i * v j) +
        deriv (deriv f) (u x) * ((d1 u i x * v i) * (d1 u j x * v j)) := by
    intro i j
    rw [d2_comp hu hf]
    simp only [d1_comp hu1 hdf]
    have hk : ∑ k, christoffel g x k i j * (deriv f (u x) * d1 u k x) =
        deriv f (u x) * ∑ k, christoffel g x k i j * d1 u k x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hk]; ring
  unfold covHess
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  rw [sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]

theorem gInner_eq (g : MetricField n) (x : E n) (v w : Fin n → ℝ) :
    gInner g x v w = v ⬝ᵥ (g x *ᵥ w) := by
  unfold gInner
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gInner_symm (g : MetricField n) (x : E n) (hs : (g x).transpose = g x)
    (v w : Fin n → ℝ) : gInner g x v w = gInner g x w v := by
  rw [gInner_eq, gInner_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs,
    dotProduct_comm]

theorem gInner_sub_left (g : MetricField n) (x : E n) (u u' v : Fin n → ℝ) :
    gInner g x (u - u') v = gInner g x u v - gInner g x u' v := by
  simp [gInner_eq, sub_dotProduct]

theorem gInner_sub_right (g : MetricField n) (x : E n) (u v v' : Fin n → ℝ) :
    gInner g x u (v - v') = gInner g x u v - gInner g x u v' := by
  simp [gInner_eq, dotProduct_sub, Matrix.mulVec_sub]

theorem gInner_smul_left (g : MetricField n) (x : E n) (c : ℝ) (u v : Fin n → ℝ) :
    gInner g x (c • u) v = c * gInner g x u v := by
  simp [gInner_eq, smul_dotProduct]

theorem gInner_smul_right (g : MetricField n) (x : E n) (c : ℝ) (u v : Fin n → ℝ) :
    gInner g x u (c • v) = c * gInner g x u v := by
  simp [gInner_eq, dotProduct_smul, Matrix.mulVec_smul]

/-- Bessel inequality for a `g`-orthonormal pair. -/
theorem bessel (g : MetricField n) (x : E n) (hP : (g x).PosDef) (p : Fin n → ℝ)
    (e₁ e₂ : Fin n → ℝ) (h11 : gInner g x e₁ e₁ = 1) (h22 : gInner g x e₂ e₂ = 1)
    (h12 : gInner g x e₁ e₂ = 0) :
    (∑ i, p i * e₁ i) ^ 2 + (∑ i, p i * e₂ i) ^ 2 ≤
      gInner g x (fun k => ∑ l, (g x)⁻¹ k l * p l) (fun k => ∑ l, (g x)⁻¹ k l * p l) := by
  have hT : (g x).transpose = g x := hP.isHermitian
  have hS := gInner_symm g x hT
  set A := g x with hA
  set w : Fin n → ℝ := fun k => ∑ l, A⁻¹ k l * p l with hw
  have hwv : w = A⁻¹ *ᵥ p := by funext k; simp [hw, Matrix.mulVec, dotProduct]
  have hAw : A *ᵥ w = p := by
    rw [hwv, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hP.isUnit),
      Matrix.one_mulVec]
  have ha : ∀ e : Fin n → ℝ, gInner g x w e = ∑ i, p i * e i := by
    intro e
    rw [hS, gInner_eq, hAw]
    simp [dotProduct, mul_comm]
  have ha' : ∀ e : Fin n → ℝ, gInner g x e w = ∑ i, p i * e i := fun e => by
    rw [hS]; exact ha e
  set a₁ := ∑ i, p i * e₁ i
  set a₂ := ∑ i, p i * e₂ i
  have hq : 0 ≤ gInner g x (w - a₁ • e₁ - a₂ • e₂) (w - a₁ • e₁ - a₂ • e₂) := by
    rw [gInner_eq]
    simpa using hP.posSemidef.dotProduct_mulVec_nonneg (w - a₁ • e₁ - a₂ • e₂)
  have h21 : gInner g x e₂ e₁ = 0 := by rw [hS]; exact h12
  simp only [gInner_sub_left, gInner_sub_right, gInner_smul_left, gInner_smul_right] at hq
  simp only [ha e₁, ha e₂, ha' e₁, ha' e₂, h11, h22, h12, h21] at hq
  nlinarith [hq]

/-- The one-variable profile `u ↦ log r_s(u - t₀)`. -/
def fprof (m : ℕ) (s t₀ u : ℝ) : ℝ := m * Real.log (wS s (u - t₀))

theorem contDiff_wS {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (wS s) := by
  unfold wS
  exact contDiff_const.mul ((contDiff_const.add ((contDiff_id.div_const s).exp)).log
    (fun x => by positivity))

theorem contDiff_fprof (m : ℕ) {s : ℝ} (hs : 0 < s) (t₀ : ℝ) : ContDiff ℝ ∞ (fprof m s t₀) := by
  unfold fprof
  exact contDiff_const.mul (((contDiff_wS hs).comp (contDiff_id.sub contDiff_const)).log
    (fun x => (RadiusAux.wS_pos s _ hs).ne'))

theorem hasDerivAt_fprof (m : ℕ) {s : ℝ} (hs : 0 < s) (t₀ u : ℝ) :
    HasDerivAt (fprof m s t₀) (m * RadiusAux.logSlope s (u - t₀)) u := by
  unfold fprof
  exact ((RadiusAux.hasDerivAt_log_wS s (u - t₀) hs).comp_sub_const u t₀).const_mul (m : ℝ)

theorem deriv_fprof (m : ℕ) {s : ℝ} (hs : 0 < s) (t₀ : ℝ) :
    deriv (fprof m s t₀) = fun u => m * RadiusAux.logSlope s (u - t₀) :=
  funext fun u => (hasDerivAt_fprof m hs t₀ u).deriv

theorem hasDerivAt_deriv_fprof (m : ℕ) {s : ℝ} (hs : 0 < s) (t₀ u : ℝ) :
    HasDerivAt (deriv (fprof m s t₀)) (m * RadiusAux.logSlopeDerivative s (u - t₀)) u := by
  rw [deriv_fprof m hs t₀]
  exact ((RadiusAux.hasDerivAt_logSlope s (u - t₀) hs).comp_sub_const u t₀).const_mul (m : ℝ)

theorem vr_eq (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) :
    C.vr m s = fun z => fprof m s C.t₀ (C.ψ z) := by
  funext z
  simp [Collar.vr, Collar.r, Collar.t, rS, hs.ne', Real.log_pow, fprof]

theorem β_eq (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (x : E n) :
    C.β m s x = m * RadiusAux.logSlope s (C.ψ x - C.t₀) := by
  unfold Collar.β
  have h := RadiusAux.logSlope_mul_wS s (C.t x) hs
  have hw := RadiusAux.wS_pos s (C.t x) hs
  simp only [Collar.t] at h hw ⊢
  rw [mul_div_assoc, ← h]
  field_simp

theorem contDiffAt_ψ (C : Collar n) {x : E n} (hx : x ∈ C.Ωc) : ContDiffAt ℝ ∞ C.ψ x :=
  C.ψ_smooth.contDiffAt (C.Ωc.isOpen.mem_nhds hx)

theorem posDef_g (C : Collar n) {x : E n} (hx : x ∈ C.Ωc) : (C.g x).PosDef := by
  have h := C.gm_posDef 0 x (C.Ωc_sub hx)
  exact h.smul (Real.exp_pos _)

theorem trace_le (C : Collar n) (m : ℕ) (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) {x : E n}
    (hx : x ∈ C.Ωc) (e₁ e₂ : E n) (h11 : gIn C.g x e₁ e₁ = 1) (h22 : gIn C.g x e₂ e₂ = 1)
    (h12 : gIn C.g x e₁ e₂ = 0) :
    covHess C.g (C.vr m s) x (fun i => e₁ i) (fun i => e₁ i) +
        covHess C.g (C.vr m s) x (fun i => e₂ i) (fun i => e₂ i) ≤ -C.cstar * C.β m s x := by
  have hu : ContDiffAt ℝ 2 C.ψ x := (contDiffAt_ψ C hx).of_le (by norm_cast)
  have hf := (contDiff_fprof m hs C.t₀).of_le (by norm_cast : ((2 : ℕ∞ω)) ≤ (⊤ : ℕ∞))
  rw [vr_eq C m hs]
  rw [D1.covHess_comp hu hf, D1.covHess_comp hu hf]
  have hb : deriv (fprof m s C.t₀) (C.ψ x) = C.β m s x := by
    rw [deriv_fprof m hs, β_eq C m hs]
  have hb2 : deriv (deriv (fprof m s C.t₀)) (C.ψ x) ≤ 0 := by
    rw [(hasDerivAt_deriv_fprof m hs C.t₀ (C.ψ x)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m)
      (RadiusAux.logSlopeDerivative_neg s _ hs).le
  rw [hb]
  have hβpos : 0 < C.β m s x := by
    rw [β_eq C m hs]
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    exact mul_pos this (RadiusAux.logSlope_pos s _ hs)
  have hcv1 := C.convex x hx (fun i => e₁ i)
  have hcv2 := C.convex x hx (fun i => e₂ i)
  have hq1 : gInner (fun z => Real.exp (-2 * (C.ε * z C.vert)) • C.gm 0 z) x
      (fun i => e₁ i) (fun i => e₁ i) = 1 := h11
  have hq2 : gInner (fun z => Real.exp (-2 * (C.ε * z C.vert)) • C.gm 0 z) x
      (fun i => e₂ i) (fun i => e₂ i) = 1 := h22
  have hq12 : gInner (fun z => Real.exp (-2 * (C.ε * z C.vert)) • C.gm 0 z) x
      (fun i => e₁ i) (fun i => e₂ i) = 0 := h12
  have hbes := D1.bessel C.g x (posDef_g C hx) (fun l => d1 C.ψ l x) (fun i => e₁ i)
    (fun i => e₂ i) h11 h22 h12
  have heik : gInner C.g x (fun k => ∑ l, (C.g x)⁻¹ k l * d1 C.ψ l x)
      (fun k => ∑ l, (C.g x)⁻¹ k l * d1 C.ψ l x) = 1 := C.eikonal x hx
  rw [heik] at hbes
  rw [hq1] at hcv1
  rw [hq2] at hcv2
  have hcv1' : covHess C.g C.ψ x (fun i => e₁ i) (fun i => e₁ i) ≤
      -C.cstar * (1 - (∑ i, d1 C.ψ i x * e₁ i) ^ 2) := hcv1
  have hcv2' : covHess C.g C.ψ x (fun i => e₂ i) (fun i => e₂ i) ≤
      -C.cstar * (1 - (∑ i, d1 C.ψ i x * e₂ i) ^ 2) := hcv2
  clear hcv1 hcv2
  set S₁ := ∑ i, d1 C.ψ i x * e₁ i
  set S₂ := ∑ i, d1 C.ψ i x * e₂ i
  set c2 := deriv (deriv (fprof m s C.t₀)) (C.ψ x)
  set β := C.β m s x
  have hc := C.cstar_pos
  have hS : S₁ ^ 2 + S₂ ^ 2 ≤ 1 := hbes
  have h1 := mul_le_mul_of_nonneg_left hcv1' hβpos.le
  have h2 := mul_le_mul_of_nonneg_left hcv2' hβpos.le
  have h3 : c2 * S₁ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb2 (sq_nonneg _)
  have h4 : c2 * S₂ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb2 (sq_nonneg _)
  have h5 : 0 ≤ C.cstar * β * (1 - (S₁ ^ 2 + S₂ ^ 2)) :=
    mul_nonneg (mul_pos hc hβpos).le (by linarith)
  nlinarith [h1, h2, h3, h4, h5]

/-- Uniform constants for the jets of `log w_δ`. -/
def CW (i : ℕ) : ℝ :=
  if h : 1 ≤ i then Classical.choose (RadiusAux.exists_uniform_log_wS_jet_bound i h) else 0

theorem CW_nonneg (i : ℕ) : 0 ≤ CW i := by
  unfold CW
  split_ifs with h
  · exact (Classical.choose_spec (RadiusAux.exists_uniform_log_wS_jet_bound i h)).1.le
  · exact le_refl _

theorem CW_spec {i : ℕ} (hi : 1 ≤ i) (δ t : ℝ) (hδ : 0 < δ) :
    |iteratedDeriv i (fun s => Real.log (wS δ s)) t| ≤ CW i * RadiusAux.logSlope δ t ^ i := by
  unfold CW
  simp only [hi, ↓reduceDIte]
  exact (Classical.choose_spec (RadiusAux.exists_uniform_log_wS_jet_bound i hi)).2 δ t hδ

theorem iteratedDeriv_fprof_le (m : ℕ) (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) (t₀ a : ℝ) {i : ℕ}
    (hi : 1 ≤ i) :
    |iteratedDeriv i (fprof m s t₀) a| ≤
      CW i * ((m : ℝ) * RadiusAux.logSlope s (a - t₀)) ^ i := by
  have hfe : fprof m s t₀ = fun u => (m : ℝ) * (fun v => Real.log (wS s v)) (u - t₀) := by
    funext u; rfl
  have e := congrFun (iteratedDeriv_comp_sub_const i (fun v => Real.log (wS s v)) t₀) a
  rw [hfe, iteratedDeriv_const_mul_field, e, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  have h1 := mul_le_mul_of_nonneg_left (CW_spec hi s (a - t₀) hs) (Nat.cast_nonneg (α := ℝ) m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmi : (m : ℝ) ≤ (m : ℝ) ^ i := le_self_pow₀ hm1 (by omega)
  have hls : 0 ≤ RadiusAux.logSlope s (a - t₀) ^ i :=
    pow_nonneg (RadiusAux.logSlope_pos s _ hs).le i
  calc (m : ℝ) * |iteratedDeriv i (fun v => Real.log (wS s v)) (a - t₀)|
      ≤ (m : ℝ) * (CW i * RadiusAux.logSlope s (a - t₀) ^ i) := h1
    _ = CW i * ((m : ℝ) * RadiusAux.logSlope s (a - t₀) ^ i) := by ring
    _ ≤ CW i * ((m : ℝ) ^ i * RadiusAux.logSlope s (a - t₀) ^ i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmi hls) (CW_nonneg i)
    _ = CW i * ((m : ℝ) * RadiusAux.logSlope s (a - t₀)) ^ i := by rw [mul_pow]

theorem scaled_bound (m : ℕ) (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) (t₀ a c : ℝ) (hc0 : 0 < c)
    (hc : c = (m : ℝ) * RadiusAux.logSlope s (a - t₀)) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun u => -(fprof m s t₀ a) + fprof m s t₀ (a + c⁻¹ * u)) 0‖ ≤ CW i := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
    iteratedDeriv_const_add (by omega)]
  have h1 : (fun u => fprof m s t₀ (a + c⁻¹ * u)) =
      fun u => (fun v => fprof m s t₀ (a + v)) (c⁻¹ * u) := rfl
  have hcd : ContDiff ℝ (i : ℕ∞ω) (fun v => fprof m s t₀ (a + v)) :=
    ((contDiff_fprof m hs t₀).comp (contDiff_const.add contDiff_id)).of_le
      (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))
  rw [h1, iteratedDeriv_comp_const_mul hcd, iteratedDeriv_comp_const_add i (fprof m s t₀) a]
  simp only [mul_zero, add_zero, abs_mul, abs_pow, abs_inv, abs_of_pos hc0]
  have h2 := iteratedDeriv_fprof_le m hm hs t₀ a hi
  rw [← hc] at h2
  have hcpos : 0 < c ^ i := pow_pos hc0 i
  calc (c⁻¹) ^ i * |iteratedDeriv i (fprof m s t₀) a| ≤ (c⁻¹) ^ i * (CW i * c ^ i) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = CW i := by rw [inv_pow]; field_simp

/-- Lower bound of `β` on `t ≤ 1/16`. -/
theorem β_lower (C : Collar n) (m : ℕ) (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {x : E n}
    (ht : C.t x ≤ 1 / 16) :
    1 / (1 + Real.log (1 + Real.exp (1 / 16))) ≤ C.β m s x := by
  rw [β_eq C m hs]
  have h := RadiusAux.logSlope_uniform_lower_bound s (C.ψ x - C.t₀) (1 / 16) hs hs1 ht
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < 1 / (1 + Real.log (1 + Real.exp (1 / 16))) := by
    have := RadiusAux.log_exp_add_one_pos (1 / 16 : ℝ)
    positivity
  nlinarith

theorem jet_bound (K : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j) :
    ∃ Cj : ℝ, ∀ m : ℕ, 2 ≤ m → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ x ∈ C.Ωc, C.t x ≤ 1 / 16 → ‖iteratedFDeriv ℝ j (C.vr m s) x‖ ≤ Cj * C.β m s x ^ j := by
  set c₁ : ℝ := 1 / (1 + Real.log (1 + Real.exp (1 / 16))) with hc₁
  have hc₁pos : 0 < c₁ := by
    have := RadiusAux.log_exp_add_one_pos (1 / 16 : ℝ)
    rw [hc₁]; positivity
  set Cmax : ℝ := ∑ i ∈ Finset.range (j + 1), CW i with hCmax
  set M : ℝ := 1 + ∑ i ∈ Finset.range (j + 1), |K i| / c₁ ^ (i - 1) with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i ∈ Finset.range (j + 1), |K i| / c₁ ^ (i - 1) :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  have hCmax0 : ∀ i ∈ Finset.range (j + 1), CW i ≤ Cmax :=
    fun i hi => Finset.single_le_sum (f := CW) (fun i _ => CW_nonneg i) hi
  have hKM : ∀ i ∈ Finset.range (j + 1), |K i| / c₁ ^ (i - 1) ≤ M - 1 := by
    intro i hi
    have := Finset.single_le_sum (f := fun i => |K i| / c₁ ^ (i - 1))
      (fun i _ => by positivity) hi
    linarith
  refine ⟨(j.factorial : ℝ) * Cmax * M ^ j, ?_⟩
  intro m hm s hs C hB x hx htx
  have hsp : 0 < s := hs.1
  have hm1 : 1 ≤ m := by omega
  set c := C.β m s x with hc
  have hcge : c₁ ≤ c := β_lower C m hm1 hsp hs.2 htx
  have hc0 : 0 < c := lt_of_lt_of_le hc₁pos hcge
  have hcls : c = (m : ℝ) * RadiusAux.logSlope s (C.ψ x - C.t₀) := β_eq C m hsp x
  set a := C.ψ x with ha
  set h := fprof m s C.t₀ with hh
  let g : ℝ → ℝ := fun u => -(h a) + h (a + c⁻¹ * u)
  let F : E n → ℝ := fun z => c * (C.ψ z - a)
  have hgF : g ∘ F = fun z => C.vr m s z + (-(h a)) := by
    funext z
    simp only [Function.comp, g, F]
    rw [vr_eq C m hsp]
    have : a + c⁻¹ * (c * (C.ψ z - a)) = C.ψ z := by field_simp; ring
    rw [this, add_comm]
  have hg : ContDiffOn ℝ ∞ g Set.univ := by
    refine ContDiff.contDiffOn ?_
    exact contDiff_const.add ((contDiff_fprof m hsp C.t₀).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have hF : ContDiffOn ℝ ∞ F (C.Ωc : Set (E n)) :=
    contDiffOn_const.mul (C.ψ_smooth.sub contDiffOn_const)
  have hψx : ContDiffAt ℝ ∞ C.ψ x := contDiffAt_ψ C hx
  have hmain := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := g) (f := F) (n := j)
    (s := (C.Ωc : Set (E n))) (t := Set.univ) (x := x) (N := ∞) hg hF
    (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)) uniqueDiffOn_univ C.Ωc.isOpen.uniqueDiffOn
    (fun z _ => Set.mem_univ _) hx (C := Cmax) (D := c * M) ?_ ?_
  · rw [iteratedFDerivWithin_of_isOpen j C.Ωc.isOpen hx, hgF,
      iteratedFDeriv_add_const_apply hj] at hmain
    calc ‖iteratedFDeriv ℝ j (C.vr m s) x‖ ≤ (j.factorial : ℝ) * Cmax * (c * M) ^ j := hmain
      _ = (j.factorial : ℝ) * Cmax * M ^ j * c ^ j := by rw [mul_pow]; ring
  · intro i hi
    rw [iteratedFDerivWithin_univ]
    have hFx : F x = 0 := by simp [F, ha]
    rw [hFx]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [norm_iteratedFDeriv_zero, g]
      simp
      exact Finset.sum_nonneg fun i _ => CW_nonneg i
    · exact (scaled_bound m hm1 hsp C.t₀ a c hc0 (by rw [hcls, ha]) hipos).trans
        (hCmax0 i (Finset.mem_range.mpr (by omega)))
  · intro i hi1 hij
    rw [iteratedFDerivWithin_of_isOpen i C.Ωc.isOpen hx]
    have hFe : F = fun z => c • (C.ψ z - a) := by funext z; simp [F]
    have h0 : ContDiffAt ℝ (i : ℕ∞ω) C.ψ x :=
      hψx.of_le (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))
    have hdiff : ContDiffAt ℝ (i : ℕ∞ω) (fun z => C.ψ z - a) x :=
      h0.sub contDiffAt_const
    rw [hFe, iteratedFDeriv_const_smul_apply' hdiff, iteratedFDeriv_sub_const_apply hi1,
      norm_smul, Real.norm_of_nonneg hc0.le]
    have hKi := hB.2.2.1 i x hx
    have hi' : i ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
    have h3 := hKM i hi'
    have hcpow : c₁ ^ (i - 1) ≤ c ^ (i - 1) := pow_le_pow_left₀ hc₁pos.le hcge _
    have hp1 : 0 < c₁ ^ (i - 1) := pow_pos hc₁pos _
    have h4 : ‖iteratedFDeriv ℝ i C.ψ x‖ ≤ (M - 1) * c₁ ^ (i - 1) := by
      have := (div_le_iff₀ hp1).mp h3
      exact hKi.trans (le_trans (le_abs_self _) this)
    have hMi : M ≤ M ^ i := le_self_pow₀ hM1 (by omega)
    have hexp : c ^ i = c * c ^ (i - 1) := by
      rw [← pow_succ' c (i - 1)]; congr 1; omega
    calc c * ‖iteratedFDeriv ℝ i C.ψ x‖ ≤ c * ((M - 1) * c ^ (i - 1)) := by
          apply mul_le_mul_of_nonneg_left _ hc0.le
          calc ‖iteratedFDeriv ℝ i C.ψ x‖ ≤ (M - 1) * c₁ ^ (i - 1) := h4
            _ ≤ (M - 1) * c ^ (i - 1) :=
              mul_le_mul_of_nonneg_left hcpow (by linarith)
      _ ≤ (c * M) ^ i := by
          rw [mul_pow, hexp]
          have : 0 ≤ c * c ^ (i - 1) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hMi this, sq_nonneg (M - 1)]

end D1

/-- **D2′** (radius_bounds), TeX 850–854: for a `g`-orthonormal pair the trace of `Hess_g ϱ`
is `≤ -c_* β`, and `|∂^j ϱ| ≤ C_j β^j` with `C_j` depending only on `K, j`; on the band
`{x ∈ Ωc, |t| < 1/16}` (reader correction 3). -/
theorem radius_bounds (K : ℕ → ℝ) :
    ∀ j, ∃ Cj : ℝ, ∀ m : ℕ, 2 ≤ m → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ x ∈ C.Band,
        (∀ e₁ e₂ : E n, gIn C.g x e₁ e₁ = 1 → gIn C.g x e₂ e₂ = 1 → gIn C.g x e₁ e₂ = 0 →
          covHess C.g (C.vr m s) x (fun i => e₁ i) (fun i => e₁ i) +
            covHess C.g (C.vr m s) x (fun i => e₂ i) (fun i => e₂ i) ≤ -C.cstar * C.β m s x) ∧
        (1 ≤ j → ‖iteratedFDeriv ℝ j (C.vr m s) x‖ ≤ Cj * C.β m s x ^ j) := by
  intro j
  by_cases hj : 1 ≤ j
  · obtain ⟨Cj, hCj⟩ := D1.jet_bound (n := n) K j hj
    refine ⟨Cj, fun m hm s hs C hB x hx => ⟨?_, fun _ => ?_⟩⟩
    · intro e₁ e₂ h11 h22 h12
      exact D1.trace_le C m hm hs.1 hx.1 e₁ e₂ h11 h22 h12
    · exact hCj m hm s hs C hB x hx.1 (le_of_lt (abs_lt.mp hx.2).2)
  · refine ⟨0, fun m hm s hs C hB x hx => ⟨?_, fun h => absurd h hj⟩⟩
    intro e₁ e₂ h11 h22 h12
    exact D1.trace_le C m hm hs.1 hx.1 e₁ e₂ h11 h22 h12

end LocalCalderon.Thm21.Geom
