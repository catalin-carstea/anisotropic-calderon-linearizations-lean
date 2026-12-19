module

public import Proof.LocalCalderon.CollarD1CoreChart
import Mathlib

/-! # D1 core: eikonal and convexity of the inverse time of the characteristic chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal Matrix
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
set_option linter.unusedVariables false

/-- Second derivative of a function vanishing on a paraboloid. -/
theorem second_deriv_on_surface {n : ℕ} (vert : Fin n) (δ : ℝ) (ψ : E n → ℝ)
    (hψ : ContDiffAt ℝ 2 ψ 0)
    (hz : ∀ u : E n, u vert = 0 → ∀ᶠ t in 𝓝 (0 : ℝ), ψ (collarSurface vert δ (t • u)) = 0)
    (hd : fderiv ℝ ψ 0 (axis vert) = 1) (u : E n) (hu : u vert = 0) :
    fderiv ℝ (fderiv ℝ ψ) 0 u u = 2 * δ * ‖u‖ ^ 2 := by
  let γ : ℝ → E n := fun t => t • u - (δ * ‖u‖ ^ 2 * t ^ 2) • axis vert
  let γ' : ℝ → E n := fun t => u - (2 * δ * ‖u‖ ^ 2 * t) • axis vert
  let γ'' : E n := -(2 * δ * ‖u‖ ^ 2) • axis vert
  have hγ : ∀ t, collarSurface vert δ (t • u) = γ t := by
    intro t
    simp [collarSurface, collarTangential, hu, γ, norm_smul, mul_pow, sq_abs]
    ring_nf
  have hγd : ∀ t, HasDerivAt γ (γ' t) t := by
    intro t
    have h1 := (hasDerivAt_id t).smul_const u
    have h2 := ((hasDerivAt_pow 2 t).const_mul (δ * ‖u‖ ^ 2)).smul_const (axis vert : E n)
    have := h1.sub h2
    simp only [id, one_smul] at this
    convert this using 1
    simp [γ']
    ring_nf
  have hγd' : HasDerivAt γ' γ'' 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * δ * ‖u‖ ^ 2)).smul_const (axis vert : E n)
    have := (hasDerivAt_const (0 : ℝ) u).sub h1
    have e1 : γ' = (fun _ : ℝ => u) - fun y => (2 * δ * ‖u‖ ^ 2 * id y) • axis vert := by
      funext t; simp [γ']
    have e2 : γ'' = 0 - (2 * δ * ‖u‖ ^ 2 * 1) • axis vert := by simp [γ'']
    rw [e1, e2]; exact this
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hγ'0 : γ' 0 = u := by simp [γ']
  have hev : ∀ᶠ z in 𝓝 (0 : E n), ContDiffAt ℝ 2 ψ z := hψ.eventually (by simp)
  have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 ψ (γ t) :=
    (hγd 0).continuousAt.eventually (by rw [hγ0]; exact hev)
  have hz' := hz u hu
  -- first derivative along the curve vanishes near 0
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ ψ (γ t) (γ' t) = 0 := by
    have hzz : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝 t, ψ (γ r) = 0 := by
      filter_upwards [hz'.eventually_nhds] with t ht
      filter_upwards [ht] with r hr; simpa [hγ] using hr
    filter_upwards [hev', hzz] with t ht1 ht2
    have hch := (ht1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγd t)
    have hc : HasDerivAt (fun r => ψ (γ r)) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by filter_upwards [ht2] with r hr; exact hr)
    exact hch.unique hc
  -- second derivative
  have hψ1 : DifferentiableAt ℝ (fderiv ℝ ψ) 0 :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hψ1' : DifferentiableAt ℝ (fderiv ℝ ψ) (γ 0) := by rw [hγ0]; exact hψ1
  have hD : HasDerivAt (fun t => fderiv ℝ ψ (γ t)) ((fderiv ℝ (fderiv ℝ ψ) (γ 0)) (γ' 0)) 0 :=
    hψ1'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hγd 0)
  have hprod := hD.clm_apply hγd'
  have hzero : HasDerivAt (fun t => fderiv ℝ ψ (γ t) (γ' t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by filter_upwards [h1] with t ht; exact ht)
  have := hprod.unique hzero
  rw [hγ0, hγ'0] at this
  simp only [γ'', map_smul, map_neg, hd, smul_eq_mul, mul_one] at this
  linarith


/-- The joint (position, dilation) metric of the characteristic chart. -/
def chartMetric {n : ℕ} (g : MetricField n) (ε : ℝ) (vert : Fin n) (w : E n × ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Real.exp (-2 * (ε * w.1 vert)) • g (w.2 • w.1)

/-- The inverse time of the characteristic chart. -/
def chartPsi {n : ℕ} (e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ)) (vert : Fin n)
    (w : E n × ℝ) : ℝ := (e.symm w).1 vert

/-- Christoffel symbols in the position directions, as a function of position and dilation. -/
def chartChr {n : ℕ} (g : MetricField n) (ε : ℝ) (vert : Fin n) (w : E n × ℝ)
    (k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, (chartMetric g ε vert w)⁻¹ k l *
    (fderiv ℝ (fun w => chartMetric g ε vert w j l) w (axis i, 0) +
      fderiv ℝ (fun w => chartMetric g ε vert w i l) w (axis j, 0) -
      fderiv ℝ (fun w => chartMetric g ε vert w i j) w (axis l, 0))

/-- The perturbed Hessian form, as a function of position and dilation. -/
def chartQ {n : ℕ} (e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ)) (g : MetricField n)
    (ε : ℝ) (vert : Fin n) (c κ : ℝ) (w : E n × ℝ) (i j : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ (chartPsi e vert)) w (axis i, 0) (axis j, 0) -
    (∑ k, chartChr g ε vert w k i j * fderiv ℝ (chartPsi e vert) w (axis k, 0)) +
    c * (chartMetric g ε vert w i j -
      fderiv ℝ (chartPsi e vert) w (axis i, 0) * fderiv ℝ (chartPsi e vert) w (axis j, 0)) -
    κ * (fderiv ℝ (chartPsi e vert) w (axis i, 0) * fderiv ℝ (chartPsi e vert) w (axis j, 0))

section slice
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ : ℝ} {vert : Fin n}
  {H φ : CollarPhase n → ℝ} {O : Set (CollarPhase n)}
  {K : ℝ≥0} {hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ)}
  {e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ)} {ρ η s : ℝ}

theorem chartMetric_contDiffAt (hg : SmoothElliptic I.U g) {w : E n × ℝ}
    (hw : w.2 • w.1 ∈ I.U) (a b : Fin n) :
    ContDiffAt ℝ ∞ (fun w : E n × ℝ => chartMetric g ε vert w a b) w := by
  have hh : ContDiffAt ℝ ∞ (fun z => g z a b) (w.2 • w.1) :=
    (hg.1 a b).contDiffAt (I.U.isOpen.mem_nhds hw)
  have hl : ContDiffAt ℝ ∞ (fun w : E n × ℝ => w.2 • w.1) w := by fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun w : E n × ℝ => g (w.2 • w.1) a b) w := ContDiffAt.comp (g := fun z => g z a b) (f := fun w : E n × ℝ => w.2 • w.1) w hh hl
  have h2 : ContDiffAt ℝ ∞ (fun w : E n × ℝ => Real.exp (-2 * (ε * w.1 vert))) w := by
    fun_prop
  simpa [chartMetric] using h2.mul h1

theorem chartMetric_posDef (hg : SmoothElliptic I.U g) {w : E n × ℝ}
    (hw : w.2 • w.1 ∈ I.U) : (chartMetric g ε vert w).PosDef :=
  (hg.2 _ hw).smul (Real.exp_pos _)

theorem chartPsi_contDiffAt (hR : RawChart g ε δ vert H φ O hK e ρ η s)
    (hS : CollarSetup I g ε vert H φ O) {b : E n × ℝ}
    (hb : b ∈ Metric.ball ((0 : E n), (0 : ℝ)) s) : ContDiffAt ℝ ∞ (chartPsi e vert) b := by
  have h := hR.symm_smoothAt hS hb
  exact (by fun_prop : ContDiff ℝ ∞ (fun p : E n × ℝ => p.1 vert)).contDiffAt.comp b h

/-- The slice identity for the perturbed Hessian form. -/
theorem chart_slice_form (hR : RawChart g ε δ vert H φ O hK e ρ η s)
    (hS : CollarSetup I g ε vert H φ O) (hg : SmoothElliptic I.U g) {x : E n} {lam : ℝ}
    (hb : (x, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s) (c κ : ℝ) (v : Fin n → ℝ) :
    ∑ i, ∑ j, chartQ e g ε vert c κ (x, lam) i j * v i * v j =
      covHess (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z))
          (fun z => (e.symm (z, lam)).1 vert) x v v +
        c * (gInner (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) x v v -
          (∑ i, d1 (fun z => (e.symm (z, lam)).1 vert) i x * v i) ^ 2) -
        κ * (∑ i, d1 (fun z => (e.symm (z, lam)).1 vert) i x * v i) ^ 2 := by
  have hU := (hR.eikonal_at hS hg hb).1
  have hΨ := chartPsi_contDiffAt hR hS hb
  have hΨ2 : ContDiffAt ℝ 2 (chartPsi e vert) (x, lam) := hΨ.of_le (by norm_cast)
  have hΨd : DifferentiableAt ℝ (chartPsi e vert) (x, lam) := hΨ.differentiableAt (by simp)
  have hMd : ∀ a b, DifferentiableAt ℝ (fun w => chartMetric g ε vert w a b) (x, lam) :=
    fun a b => (chartMetric_contDiffAt (ε := ε) (vert := vert) hg (w := (x, lam)) hU a b).differentiableAt
      (by simp)
  have e1 : ∀ k, d1 (fun z => (e.symm (z, lam)).1 vert) k x =
      fderiv ℝ (chartPsi e vert) (x, lam) (axis k, 0) := fun k =>
    fderiv_slice_apply (f := chartPsi e vert) hΨd (axis k)
  have e2 : ∀ i j, d2 (fun z => (e.symm (z, lam)).1 vert) i j x =
      fderiv ℝ (fderiv ℝ (chartPsi e vert)) (x, lam) (axis i, 0) (axis j, 0) := fun i j =>
    fderiv_fderiv_slice (f := chartPsi e vert) hΨ2 (axis j) (axis i)
  have e3 : ∀ a b c, d1 (fun z => (Real.exp (-2 * (ε * z vert)) • g (lam • z)) a b) c x =
      fderiv ℝ (fun w => chartMetric g ε vert w a b) (x, lam) (axis c, 0) := by
    intro a b c
    exact fderiv_slice_apply (f := fun w => chartMetric g ε vert w a b) (hMd a b) (axis c)
  have hchr : ∀ k i j, christoffel (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) x k i j =
      chartChr g ε vert (x, lam) k i j := by
    intro k i j
    unfold christoffel chartChr
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [e3 j l i, e3 i l j, e3 i j l]
    rfl
  have hS : (∑ i, d1 (fun z => (e.symm (z, lam)).1 vert) i x * v i) ^ 2 =
      ∑ i, ∑ j, d1 (fun z => (e.symm (z, lam)).1 vert) i x *
        d1 (fun z => (e.symm (z, lam)).1 vert) j x * v i * v j := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hQ : ∀ i j, chartQ e g ε vert c κ (x, lam) i j * v i * v j =
      (d2 (fun z => (e.symm (z, lam)).1 vert) i j x -
        ∑ k, christoffel (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) x k i j *
          d1 (fun z => (e.symm (z, lam)).1 vert) k x) * v i * v j +
      c * ((Real.exp (-2 * (ε * x vert)) • g (lam • x)) i j * v i * v j -
        d1 (fun z => (e.symm (z, lam)).1 vert) i x *
          d1 (fun z => (e.symm (z, lam)).1 vert) j x * v i * v j) -
      κ * (d1 (fun z => (e.symm (z, lam)).1 vert) i x *
          d1 (fun z => (e.symm (z, lam)).1 vert) j x * v i * v j) := by
    intro i j
    simp only [chartQ, hchr, e1, e2]
    have hm : chartMetric g ε vert (x, lam) i j = (Real.exp (-2 * (ε * x vert)) • g (lam • x)) i j :=
      rfl
    rw [hm]
    ring
  have hexp : ∑ i, ∑ j, chartQ e g ε vert c κ (x, lam) i j * v i * v j =
      ∑ i, ∑ j, ((d2 (fun z => (e.symm (z, lam)).1 vert) i j x -
        ∑ k, christoffel (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) x k i j *
          d1 (fun z => (e.symm (z, lam)).1 vert) k x) * v i * v j +
      c * ((Real.exp (-2 * (ε * x vert)) • g (lam • x)) i j * v i * v j -
        d1 (fun z => (e.symm (z, lam)).1 vert) i x *
          d1 (fun z => (e.symm (z, lam)).1 vert) j x * v i * v j) -
      κ * (d1 (fun z => (e.symm (z, lam)).1 vert) i x *
          d1 (fun z => (e.symm (z, lam)).1 vert) j x * v i * v j)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hQ i j
  rw [hexp, hS]
  simp only [covHess, gInner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

end slice

section base
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ : ℝ} {vert : Fin n}
  {H φ : CollarPhase n → ℝ} {O : Set (CollarPhase n)}
  {K : ℝ≥0} {hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ)}
  {e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ)} {ρ η s : ℝ}

theorem RawChart.surface (hR : RawChart g ε δ vert H φ O hK e ρ η s) {y : E n} {lam : ℝ}
    (hy : (y, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) ρ) (hv : y vert = 0) :
    e (y, lam) = (collarSurface vert δ y, lam) := by
  rw [hR.coe_eq]
  exact collarCharacteristic_on_surface g ε δ vert _ hK y lam hv

theorem RawChart.psi_surface (hR : RawChart g ε δ vert H φ O hK e ρ η s) (u : E n)
    (hu : u vert = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (e.symm (collarSurface vert δ (t • u), 0)).1 vert = 0 := by
  have hc : ContinuousAt (fun t : ℝ => ((t • u, (0 : ℝ)) : E n × ℝ)) 0 := by fun_prop
  have h0 : Metric.ball ((0 : E n), (0 : ℝ)) ρ ∈ 𝓝 (((0 : ℝ) • u, (0 : ℝ)) : E n × ℝ) := by
    simpa using Metric.ball_mem_nhds ((0 : E n), (0 : ℝ)) hR.ρ_pos
  filter_upwards [hc.preimage_mem_nhds h0] with t ht
  have ht' : (t • u, (0 : ℝ)) ∈ Metric.ball ((0 : E n), (0 : ℝ)) ρ := ht
  obtain ⟨-, hsrc, -⟩ := hR.good _ ht'
  have h1 := hR.surface ht' (by simp [hu])
  have h2 := e.left_inv hsrc
  rw [h1] at h2
  rw [h2]; simp [hu]

end base

section coords

theorem sum_axis_apply {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    (∑ i, v i • (axis i : E n)) j = v j := by
  simp [axis, Pi.single_apply]

theorem bil_coords {n : ℕ} (B : E n →L[ℝ] E n →L[ℝ] ℝ) (v : Fin n → ℝ) :
    ∑ i, ∑ j, B (axis i) (axis j) * v i * v j =
      B (∑ i, v i • (axis i : E n)) (∑ j, v j • (axis j : E n)) := by
  have key : ∀ w : E n, B (∑ i, v i • (axis i : E n)) w = ∑ i, v i * B (axis i) w := by
    intro w
    have := map_sum ((ContinuousLinearMap.apply ℝ ℝ w).comp B) (fun i => v i • (axis i : E n))
      Finset.univ
    simpa [map_smul] using this
  rw [key]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem d1_expvert {n : ℕ} (ε : ℝ) (vert : Fin n) (m : ℝ) (c : Fin n) :
    d1 (fun z : E n => Real.exp (-2 * (ε * z vert)) * m) c 0 =
      -2 * ε * (if c = vert then 1 else 0) * m := by
  have hl := (EuclideanSpace.proj (𝕜 := ℝ) vert).hasFDerivAt (x := (0 : E n))
  have h := (((hl.const_mul ε).const_mul (-2)).exp).mul_const m
  rw [show (fun z : E n => Real.exp (-2 * (ε * z vert)) * m) =
    (fun z : E n => Real.exp (-2 * (ε * (EuclideanSpace.proj vert : E n →L[ℝ] ℝ) z)) * m) from rfl]
  unfold d1
  rw [h.fderiv]
  by_cases hc : c = vert
  · subst hc; simp [axis]; ring
  · simp [axis, hc, Ne.symm hc]

end coords

section flat

/-- The metric field at vanishing dilation. -/
def flatM {n : ℕ} (g : MetricField n) (ε : ℝ) (vert : Fin n) : MetricField n :=
  fun z => Real.exp (-2 * (ε * z vert)) • g ((0 : ℝ) • z)

theorem flatM_apply {n : ℕ} {g : MetricField n} (hg0 : g 0 = 1) (ε : ℝ) (vert : Fin n)
    (z : E n) (a b : Fin n) :
    flatM g ε vert z a b = Real.exp (-2 * (ε * z vert)) * (if a = b then 1 else 0) := by
  simp [flatM, hg0, Matrix.one_apply]

theorem flatM_zero {n : ℕ} {g : MetricField n} (hg0 : g 0 = 1) (ε : ℝ) (vert : Fin n) :
    flatM g ε vert 0 = 1 := by
  ext a b
  simp [flatM_apply hg0, Matrix.one_apply]

theorem flatM_d1 {n : ℕ} {g : MetricField n} (hg0 : g 0 = 1) (ε : ℝ) (vert : Fin n)
    (a b c : Fin n) :
    d1 (fun z => flatM g ε vert z a b) c 0 =
      -2 * ε * (if c = vert then 1 else 0) * (if a = b then 1 else 0) := by
  have : (fun z => flatM g ε vert z a b) =
      fun z : E n => Real.exp (-2 * (ε * z vert)) * (if a = b then (1 : ℝ) else 0) :=
    funext fun z => flatM_apply hg0 ε vert z a b
  rw [this]
  exact d1_expvert ε vert _ c

theorem flatM_christoffel {n : ℕ} {g : MetricField n} (hg0 : g 0 = 1) (ε : ℝ) (vert : Fin n)
    (i j : Fin n) :
    christoffel (flatM g ε vert) 0 vert i j =
      ε * (if i = j then 1 else 0) - 2 * ε * (if i = vert then 1 else 0) *
        (if j = vert then 1 else 0) := by
  unfold christoffel
  rw [flatM_zero hg0, inv_one]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, flatM_d1 hg0]
  by_cases h1 : i = j <;> by_cases h2 : i = vert <;> by_cases h3 : j = vert <;>
    simp [h1, h2, h3, eq_comm] <;> subst_vars <;> simp_all <;> ring

end flat

section basequad
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ : ℝ} {vert : Fin n}
  {H φ : CollarPhase n → ℝ} {O : Set (CollarPhase n)}
  {K : ℝ≥0} {hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ)}
  {e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ)} {ρ η s : ℝ}

theorem d2_eq_bil {ψ : E n → ℝ} {x : E n} (h : ContDiffAt ℝ 2 ψ x) (i j : Fin n) :
    d2 ψ i j x = fderiv ℝ (fderiv ℝ ψ) x (axis i) (axis j) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have := (ContinuousLinearMap.apply ℝ ℝ (axis j : E n)).hasFDerivAt.comp x hd.hasFDerivAt
  unfold d2
  have e : (fun z => fderiv ℝ ψ z (axis j)) =
      (ContinuousLinearMap.apply ℝ ℝ (axis j : E n)) ∘ fderiv ℝ ψ := rfl
  rw [e, this.fderiv]
  rfl

theorem chart_d1 (hR : RawChart g ε δ vert H φ O hK e ρ η s)
    (hS : CollarSetup I g ε vert H φ O) {x : E n} {lam : ℝ}
    (hb : (x, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s) (k : Fin n) :
    d1 (fun z => (e.symm (z, lam)).1 vert) k x =
      fderiv ℝ (chartPsi e vert) (x, lam) (axis k, 0) :=
  fderiv_slice_apply (f := chartPsi e vert)
    ((chartPsi_contDiffAt hR hS hb).differentiableAt (by simp)) (axis k)

theorem chart_psi0_contDiffAt (hR : RawChart g ε δ vert H φ O hK e ρ η s)
    (hS : CollarSetup I g ε vert H φ O) :
    ContDiffAt ℝ 2 (fun z : E n => (e.symm (z, (0 : ℝ))).1 vert) 0 := by
  have hb : ((0 : E n), (0 : ℝ)) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s :=
    Metric.mem_ball_self hR.s_pos
  have h := (chartPsi_contDiffAt hR hS hb).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by norm_cast)
  have hl : ContDiffAt ℝ 2 (fun z : E n => (z, (0 : ℝ))) 0 := by fun_prop
  exact ContDiffAt.comp (g := chartPsi e vert) (f := fun z : E n => (z, (0 : ℝ))) (0 : E n) h hl

end basequad

section basequad2
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ : ℝ} {vert : Fin n}
  {H φ : CollarPhase n → ℝ} {O : Set (CollarPhase n)}
  {K : ℝ≥0} {hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ)}
  {e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ)} {ρ η s : ℝ}

theorem chart_Q_base (hR : RawChart g ε δ vert H φ O hK e ρ η s)
    (hS : CollarSetup I g ε vert H φ O) (hg : SmoothElliptic I.U g) (hg0 : g 0 = 1)
    (v : Fin n → ℝ) :
    ∑ i, ∑ j, chartQ e g ε vert ((ε - 2 * δ) / 2) ((ε - 2 * δ) / 2) (0, 0) i j * v i * v j =
      -((ε - 2 * δ) / 2) * ∑ i, v i ^ 2 := by
  set c := (ε - 2 * δ) / 2 with hc
  have hb : ((0 : E n), (0 : ℝ)) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s :=
    Metric.mem_ball_self hR.s_pos
  rw [chart_slice_form hR hS hg hb c c v]
  let ψ₀ : E n → ℝ := fun z => (e.symm (z, (0 : ℝ))).1 vert
  have hψ2 : ContDiffAt ℝ 2 ψ₀ 0 := chart_psi0_contDiffAt hR hS
  have hd1 : ∀ k, d1 ψ₀ k 0 = if k = vert then 1 else 0 := by
    intro k
    rw [show d1 ψ₀ k 0 = _ from chart_d1 hR hS hb k]
    rw [show fderiv ℝ (chartPsi e vert) (0, 0) (axis k, 0) = (axis k : E n) vert from
      hR.dpsi_base hS hg0 (axis k) 0]
    by_cases hk : k = vert
    · subst hk; simp [axis]
    · simp [axis, hk, Ne.symm hk]
  have hnear : ∀ᶠ z in 𝓝 (0 : E n), (z, (0 : ℝ)) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s := by
    have hc' : ContinuousAt (fun z : E n => (z, (0 : ℝ))) 0 := by fun_prop
    exact hc'.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds _ hR.s_pos)
  have heik : ∀ᶠ z in 𝓝 (0 : E n), ∑ i, ∑ j, (flatM g ε vert z)⁻¹ i j * d1 ψ₀ i z * d1 ψ₀ j z = 1 := by
    filter_upwards [hnear] with z hz
    obtain ⟨hU, hE⟩ := hR.eikonal_at hS hg hz
    have hP : (flatM g ε vert z).PosDef :=
      chartMetric_posDef (ε := ε) (vert := vert) hg (w := (z, (0 : ℝ))) hU
    rw [← collar_gradient_contraction (flatM g ε vert) ψ₀ z hP]
    exact hE
  have hMd : ∀ a b, DifferentiableAt ℝ (fun z => flatM g ε vert z a b) 0 := by
    intro a b
    have : (fun z => flatM g ε vert z a b) =
        fun z : E n => Real.exp (-2 * (ε * z vert)) * (if a = b then (1 : ℝ) else 0) :=
      funext fun z => flatM_apply hg0 ε vert z a b
    rw [this]; fun_prop
  have hsym : ∀ᶠ z in 𝓝 (0 : E n), (flatM g ε vert z).transpose = flatM g ε vert z :=
    Filter.Eventually.of_forall fun z => by
      ext a b; simp [Matrix.transpose_apply, flatM_apply hg0, eq_comm]
  have hdet : (flatM g ε vert 0).det ≠ 0 := by rw [flatM_zero hg0]; simp
  have hgrad : ∀ i, gradVec (flatM g ε vert) ψ₀ 0 i = if i = vert then 1 else 0 := by
    intro i
    simp [gradVec, flatM_zero hg0, Matrix.one_apply, hd1]
  have hsumchr : ∀ i j, ∑ k, christoffel (flatM g ε vert) 0 k i j * d1 ψ₀ k 0 =
      christoffel (flatM g ε vert) 0 vert i j := by
    intro i j; simp [hd1]
  have hHk : ∀ k, d2 ψ₀ vert k 0 - christoffel (flatM g ε vert) 0 vert vert k = 0 := by
    intro k
    have := hess_normal_kernel (flatM g ε vert) ψ₀ 0 hMd hdet hsym hψ2 heik k
    simp only [hgrad, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hsumchr] at this
    exact this
  set B := fderiv ℝ (fderiv ℝ ψ₀) 0 with hB
  have hd2 : ∀ i j, d2 ψ₀ i j 0 = B (axis i) (axis j) := d2_eq_bil hψ2
  let Hm : Fin n → Fin n → ℝ := fun i j =>
    B (axis i) (axis j) - christoffel (flatM g ε vert) 0 vert i j
  have hHs : ∀ i j, Hm i j = Hm j i := by
    intro i j
    have h1 := d2_symm_real hψ2 i j
    rw [hd2, hd2] at h1
    simp only [Hm, h1, flatM_christoffel hg0]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
      split_ifs <;> simp_all [eq_comm]
  have hker : ∀ k, ∑ i, (if i = vert then (1 : ℝ) else 0) * Hm i k = 0 := by
    intro k
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have := hHk k
    rw [hd2] at this
    exact this
  have hcov : covHess (flatM g ε vert) ψ₀ 0 v v = ∑ i, ∑ j, Hm i j * v i * v j := by
    unfold covHess
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsumchr, hd2]
  set a := v vert with ha
  let w : Fin n → ℝ := fun i => if i = vert then 0 else v i
  have hvw : ∀ i, v i = w i + a * (if i = vert then 1 else 0) := by
    intro i; by_cases h : i = vert
    · subst h; simp [w, ha]
    · simp [w, h]
  have hsplit := quad_split_kernel (H := Hm) hHs (N := fun i => if i = vert then (1 : ℝ) else 0)
    hker w a
  have hvv : ∑ i, ∑ j, Hm i j * v i * v j = ∑ i, ∑ j, Hm i j * w i * w j := by
    rw [← hsplit]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 := hvw i
    have h2 := hvw j
    rw [← h1, ← h2]
  have hwv : w vert = 0 := by simp [w]
  have hW : ∑ i, ∑ j, Hm i j * w i * w j = (2 * δ - ε) * ∑ i, w i ^ 2 := by
    have h1 : ∑ i, ∑ j, Hm i j * w i * w j = ∑ i, ∑ j, B (axis i) (axis j) * w i * w j -
        ∑ i, ∑ j, christoffel (flatM g ε vert) 0 vert i j * w i * w j := by
      simp only [Hm, sub_mul, Finset.sum_sub_distrib]
    have h2 : ∑ i, ∑ j, B (axis i) (axis j) * w i * w j = 2 * δ * ∑ i, w i ^ 2 := by
      rw [bil_coords B w]
      have hvert : (∑ i, w i • (axis i : E n)) vert = 0 := by rw [sum_axis_apply]; exact hwv
      have hd : fderiv ℝ ψ₀ 0 (axis vert) = 1 := by simpa [d1] using hd1 vert
      rw [second_deriv_on_surface vert δ ψ₀ hψ2 (fun u hu => hR.psi_surface u hu) hd _ hvert]
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [sum_axis_apply, mul_assoc]
    have h3 : ∑ i, ∑ j, christoffel (flatM g ε vert) 0 vert i j * w i * w j =
        ε * ∑ i, w i ^ 2 := by
      simp only [flatM_christoffel hg0]
      simp [sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, hwv, pow_two, Finset.mul_sum,
        mul_assoc]
    rw [h1, h2, h3]; ring
  have hG : gInner (flatM g ε vert) 0 v v = ∑ i, v i ^ 2 := by
    simp [gInner, flatM_zero hg0, Matrix.one_apply, pow_two]
  have hS1 : ∑ i, d1 ψ₀ i 0 * v i = a := by simp [hd1, ha]
  have hsq : ∑ i, v i ^ 2 = ∑ i, w i ^ 2 + a ^ 2 := by
    have : ∀ i, v i ^ 2 = w i ^ 2 + (if i = vert then a ^ 2 else 0) := by
      intro i; by_cases h : i = vert
      · subst h; simp [w, ha]
      · simp [w, h]
    simp [this, Finset.sum_add_distrib]
  change covHess (flatM g ε vert) ψ₀ 0 v v +
      c * (gInner (flatM g ε vert) 0 v v - (∑ i, d1 ψ₀ i 0 * v i) ^ 2) -
      c * (∑ i, d1 ψ₀ i 0 * v i) ^ 2 = _
  rw [hcov, hvv, hW, hG, hS1, hsq]
  have hc2 : 2 * δ - ε = -2 * c := by rw [hc]; ring
  rw [hc2]; ring

end basequad2

section cont
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ : ℝ} {vert : Fin n}
  {H φ : CollarPhase n → ℝ} {O : Set (CollarPhase n)}
  {K : ℝ≥0} {hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ)}
  {e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ)} {ρ η s : ℝ}

theorem chart_Q_continuousAt (hR : RawChart g ε δ vert H φ O hK e ρ η s)
    (hS : CollarSetup I g ε vert H φ O) (hg : SmoothElliptic I.U g) (c κ : ℝ) (i j : Fin n) :
    ContinuousAt (fun w => chartQ e g ε vert c κ w i j) ((0 : E n), (0 : ℝ)) := by
  have hb : ((0 : E n), (0 : ℝ)) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s :=
    Metric.mem_ball_self hR.s_pos
  have hΨ := chartPsi_contDiffAt hR hS hb
  have hD1 : ContinuousAt (fderiv ℝ (chartPsi e vert)) ((0 : E n), (0 : ℝ)) :=
    (hΨ.fderiv_right (m := 0) (by norm_cast)).continuousAt
  have hD2 : ContinuousAt (fderiv ℝ (fderiv ℝ (chartPsi e vert))) ((0 : E n), (0 : ℝ)) :=
    ((hΨ.fderiv_right (m := 1) (by norm_cast)).fderiv_right (m := 0) (by norm_cast)).continuousAt
  have c1 : ∀ k : Fin n, ContinuousAt
      (fun w => fderiv ℝ (chartPsi e vert) w (axis k, 0)) ((0 : E n), (0 : ℝ)) :=
    fun k => hD1.clm_apply continuousAt_const
  have c2 : ∀ a b : Fin n, ContinuousAt
      (fun w => fderiv ℝ (fderiv ℝ (chartPsi e vert)) w (axis a, 0) (axis b, 0))
      ((0 : E n), (0 : ℝ)) :=
    fun a b => (hD2.clm_apply continuousAt_const).clm_apply continuousAt_const
  let U' : Set (E n × ℝ) := {w | w.2 • w.1 ∈ I.U}
  have hU'o : IsOpen U' := I.U.isOpen.preimage (by fun_prop)
  have hbase : ((0 : E n), (0 : ℝ)) ∈ U' := by
    have := hS.hOU _ hS.hq
    simpa [U'] using this
  have hMcd : ∀ a b : Fin n, ∀ w ∈ U', ContDiffAt ℝ ∞ (fun w : E n × ℝ => chartMetric g ε vert w a b) w :=
    fun a b w hw => chartMetric_contDiffAt (ε := ε) (vert := vert) hg hw a b
  have hMc : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun w : E n × ℝ => chartMetric g ε vert w a b) U' :=
    fun a b => fun w hw => (hMcd a b w hw).contDiffWithinAt
  have hdet : ∀ w ∈ U', (chartMetric g ε vert w).det ≠ 0 :=
    fun w hw => (chartMetric_posDef (ε := ε) (vert := vert) hg (w := w) hw).det_pos.ne'
  have cinv : ∀ k l : Fin n, ContinuousAt (fun w => (chartMetric g ε vert w)⁻¹ k l)
      ((0 : E n), (0 : ℝ)) := fun k l =>
    ((contDiffOn_inv_entry hMc hdet k l).contDiffAt (hU'o.mem_nhds hbase)).continuousAt
  have cM : ∀ a b : Fin n, ContinuousAt (fun w => chartMetric g ε vert w a b)
      ((0 : E n), (0 : ℝ)) := fun a b => (hMcd a b _ hbase).continuousAt
  have cdM : ∀ a b k : Fin n, ContinuousAt
      (fun w => fderiv ℝ (fun w => chartMetric g ε vert w a b) w (axis k, 0))
      ((0 : E n), (0 : ℝ)) := fun a b k =>
    ((hMcd a b _ hbase).fderiv_right (m := 0) (by norm_cast)).continuousAt.clm_apply
      continuousAt_const
  unfold chartQ chartChr
  fun_prop

end cont

section convex
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ : ℝ} {vert : Fin n}
  {H φ : CollarPhase n → ℝ} {O : Set (CollarPhase n)}
  {K : ℝ≥0} {hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ)}
  {e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ)} {ρ η s : ℝ}

theorem posDef_transpose {M : Matrix (Fin n) (Fin n) ℝ} (h : M.PosDef) : M.transpose = M := by
  have := h.isHermitian.eq
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this

theorem chart_slice_contDiffAt (hR : RawChart g ε δ vert H φ O hK e ρ η s)
    (hS : CollarSetup I g ε vert H φ O) {x : E n} {lam : ℝ}
    (hb : (x, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s) :
    ContDiffAt ℝ 2 (fun z : E n => (e.symm (z, lam)).1 vert) x := by
  have h := (chartPsi_contDiffAt hR hS hb).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by norm_cast)
  have hl : ContDiffAt ℝ 2 (fun z : E n => (z, lam)) x := by fun_prop
  exact ContDiffAt.comp (g := chartPsi e vert) (f := fun z : E n => (z, lam)) x h hl

theorem chart_convex (hR : RawChart g ε δ vert H φ O hK e ρ η s)
    (hS : CollarSetup I g ε vert H φ O) (hg : SmoothElliptic I.U g) (hg0 : g 0 = 1)
    (hεδ : 2 * δ < ε) :
    ∃ r > 0, r ≤ s ∧ ∀ x lam, (x, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) r →
      ∀ v : Fin n → ℝ,
        covHess (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z))
            (fun z => (e.symm (z, lam)).1 vert) x v v ≤
          -((ε - 2 * δ) / 2) * (gInner (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) x v v -
            (∑ i, d1 (fun z => (e.symm (z, lam)).1 vert) i x * v i) ^ 2) := by
  set c := (ε - 2 * δ) / 2 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  have hev := quad_eventually (Q := fun w i j => chartQ e g ε vert c c w i j)
    (x₀ := ((0 : E n), (0 : ℝ))) (chart_Q_continuousAt hR hS hg c c) hcpos
    (fun v => (chart_Q_base hR hS hg hg0 v).le)
  obtain ⟨r0, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨min r0 s, lt_min hr0 hR.s_pos, min_le_right _ _, fun x lam hxl v => ?_⟩
  have hxs : (x, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s :=
    Metric.ball_subset_ball (min_le_right _ _) hxl
  have hxr : (x, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) r0 :=
    Metric.ball_subset_ball (min_le_left _ _) hxl
  have hQ := hball _ hxr
  obtain ⟨hU, -⟩ := hR.eikonal_at hS hg hxs
  have hP : (chartMetric g ε vert (x, lam)).PosDef := chartMetric_posDef hg hU
  -- the slice data
  let M : MetricField n := fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)
  let ψ : E n → ℝ := fun z => (e.symm (z, lam)).1 vert
  have hl : ContinuousAt (fun z : E n => (z, lam)) x := by fun_prop
  have hnear : ∀ᶠ z in 𝓝 x, (z, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s :=
    hl.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hxs)
  have hMd : ∀ a b, DifferentiableAt ℝ (fun z => M z a b) x := by
    intro a b
    have h1 := (chartMetric_contDiffAt (ε := ε) (vert := vert) hg (w := (x, lam)) hU a b).differentiableAt
      (by simp)
    exact h1.comp x (by fun_prop : DifferentiableAt ℝ (fun z : E n => (z, lam)) x)
  have hsym : ∀ᶠ z in 𝓝 x, (M z).transpose = M z := by
    filter_upwards [hnear] with z hz
    obtain ⟨hUz, -⟩ := hR.eikonal_at hS hg hz
    exact posDef_transpose (chartMetric_posDef (ε := ε) (vert := vert) hg (w := (z, lam)) hUz)
  have heik : ∀ᶠ z in 𝓝 x, ∑ i, ∑ j, (M z)⁻¹ i j * d1 ψ i z * d1 ψ j z = 1 := by
    filter_upwards [hnear] with z hz
    obtain ⟨hUz, hE⟩ := hR.eikonal_at hS hg hz
    have hPz : (M z).PosDef :=
      chartMetric_posDef (ε := ε) (vert := vert) hg (w := (z, lam)) hUz
    rw [← collar_gradient_contraction M ψ z hPz]
    exact hE
  have hψ := chart_slice_contDiffAt hR hS hxs
  have hcon := convex_of_constrained M ψ x hMd hP hsym hψ heik c (fun w hw => by
    have hform := chart_slice_form hR hS hg hxs c c w
    have h1 := hQ w
    have h2 : ∑ i, w i ^ 2 ≥ 0 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hw] at hform
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero] at hform
    nlinarith [hform, h1, h2, hcpos])
  exact hcon v

end convex

end LocalCalderon.Thm21.Geom.Construct
