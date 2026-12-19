module

public import Proof.LocalCalderon.CollarF1Exponential
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.InteriorH2Calc
import Mathlib

/-! Exact conjugation of either normalized complex factor operator. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

def driftComplex (B : E n → Fin n → ℂ) (u : E n → ℂ) (x : E n) : ℂ :=
  ∑ i, B x i * d1 u i x

def normalizedDrift (g : MetricField n) (L : Op n) (x : E n) (i : Fin n) : ℂ :=
  L.b x i - (christoffelTrace g x i : ℂ)

theorem normalized_app_eq {g : MetricField n} {L : Op n} {u : E n → ℂ} {x : E n}
    (hp : L.a x = cplx (g x)⁻¹) (hu : ContDiffAt ℝ 2 u x) :
    L.app u x = -lapComplex g u x + driftComplex (normalizedDrift g L) u x + L.c x * u x := by
  have hd (i : Fin n) : fderiv ℝ u x (axis i) = d1 u i x := rfl
  unfold Op.app Op.jet
  simp only [hp, cplx, Matrix.map_apply, ← PU.d2_eq_fderiv hu, hd, lapComplex,
    driftComplex, normalizedDrift, sub_mul, Finset.sum_sub_distrib]
  ring

theorem driftComplex_mul_expWeight (B : E n → Fin n → ℂ) {b : E n → ℝ}
    {u : E n → ℂ} {x : E n} (hb : ContDiffAt ℝ 2 b x)
    (hu : DifferentiableAt ℝ u x) (c : ℝ) :
    driftComplex B (fun y => expWeight c b y * u y) x =
      expWeight c b x * (driftComplex B u x + (c : ℂ) * driftComplex B (fun y => (b y : ℂ)) x * u x) := by
  have hw : DifferentiableAt ℝ (expWeight c b) x :=
    Complex.ofRealCLM.differentiableAt.comp x ((hb.differentiableAt (by norm_num)).const_mul c).exp
  unfold driftComplex
  simp only [IH.d1_mul hw hu, d1_expWeight (hb.differentiableAt (by norm_num)),
    IH.d1_ofReal (hb.differentiableAt (by norm_num)), mul_add, Finset.sum_add_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs =>
    rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- Conjugation by the conformal power e^{(n-2)b/2}. Here b is the
logarithm of R₁ on the collar. -/
theorem conformal_conjugation {g : MetricField n} {L : Op n} {b : E n → ℝ} {u : E n → ℂ}
    {x : E n} (hG : (g x).PosDef) (hsym : (g x).transpose = g x)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hp : L.a x = cplx (g x)⁻¹) (hb : ContDiffAt ℝ 2 b x) (hu : ContDiffAt ℝ 2 u x) :
    let a := ((n : ℝ) - 2) / 2
    let Z := normalizedDrift g L
    expWeight (a + 2) b x * L.app (fun y => expWeight (-a) b y * u y) x =
      -lapComplex (D1.ccConf g b) u x + expWeight 2 b x *
        (driftComplex Z u x +
          (L.c x + (a : ℂ) * (lap g b x : ℝ) -
            (a : ℂ) ^ 2 * gradPairComplex g b (fun y => (b y : ℂ)) x -
            (a : ℂ) * driftComplex Z (fun y => (b y : ℂ)) x) * u x) := by
  dsimp only
  let a : ℝ := ((n : ℝ) - 2) / 2
  let Z := normalizedDrift g L
  have hw : ContDiffAt ℝ 2 (expWeight (-a) b) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x ((contDiffAt_const (c := -a)).mul hb).exp
  have hExp : expWeight (a + 2) b x * expWeight (-a) b x = expWeight 2 b x := by
    unfold expWeight
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  change expWeight (a + 2) b x * L.app (fun y => expWeight (-a) b y * u y) x = _
  rw [normalized_app_eq hp (hw.mul hu), lapComplex_mul_expWeight hsym hb hu,
    driftComplex_mul_expWeight _ hb (hu.differentiableAt (by norm_num)),
    lapComplex_conformal hG hsym hg (hb.differentiableAt (by norm_num))]
  change expWeight (a + 2) b x * _ = -(expWeight 2 b x * _) + expWeight 2 b x * _
  have hExp_c : expWeight (a + 2) b x * L.c x * expWeight (-a) b x =
      expWeight 2 b x * L.c x := by rw [mul_right_comm, hExp]
  simp only [← mul_assoc, mul_add, mul_sub, mul_neg, hExp, hExp_c, Complex.ofReal_neg]
  simp only [a, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  ring

end LocalCalderon.Thm21.Geom.Energy
