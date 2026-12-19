module

public import Proof.LocalCalderon.CollarCurvConf
import Mathlib

/-! # D4 support: a pointwise bound for the coordinate curvature from jet bounds of the metric -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace D1

theorem cc_abs_sum_le {f : Fin n → ℝ} {M : ℝ} (h : ∀ i, |f i| ≤ M) :
    |∑ i, f i| ≤ n * M := by
  calc |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => h i
    _ = n * M := by simp

theorem cc_abs_mul_le {a b A B' : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B') : |a * b| ≤ A * B' := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- Jet bounds of order two for a metric field at a point. -/
def ccJet (G : MetricField n) (x : E n) (B : ℝ) : Prop :=
  (∀ a b, ContDiffAt ℝ 2 (fun z => G z a b) x) ∧ (G x).det ≠ 0 ∧
  (∀ a b, |G x a b| ≤ B) ∧ (∀ a b, |(G x)⁻¹ a b| ≤ B) ∧
  (∀ a b c, |d1 (fun z => G z a b) c x| ≤ B) ∧
  (∀ a b c e, |d1 (fun z => d1 (fun z => G z a b) c z) e x| ≤ B)

def ccΓB (n : ℕ) (B : ℝ) : ℝ := n * (B * (3 * B))
def ccDΓB (n : ℕ) (B : ℝ) : ℝ := n * (n * (n * (B * B * B)) * (3 * B) + B * (3 * B))
def ccVB (n : ℕ) (B : ℝ) : ℝ := n * (n * (ccΓB n B * B * B))
def ccRcB (n : ℕ) (B : ℝ) : ℝ :=
  n * (n * (n * (ccDΓB n B * B * B * B))) + n * (n * (n * (ccDΓB n B * B * B * B))) +
    n * (n * (ccΓB n B * B * ccVB n B)) + n * (n * (ccΓB n B * B * ccVB n B))
/-- The final curvature bound. -/
def ccRB (n : ℕ) (B : ℝ) : ℝ := n * (n * (B * ccRcB n B * B))

theorem cc_abs3_le {a b c M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) :
    |a + b - c| ≤ 3 * M := by
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

theorem cc_abs_half_le {a M : ℝ} (h : |a| ≤ M) : |1 / 2 * a| ≤ M := by
  rw [abs_mul]
  have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [this]; linarith [abs_nonneg a]

theorem cc_christoffel_bound {G : MetricField n} {x : E n} {B : ℝ} (hJ : ccJet G x B)
    (k i j : Fin n) : |christoffel G x k i j| ≤ ccΓB n B := by
  obtain ⟨-, -, hG, hI, hD, -⟩ := hJ
  unfold christoffel ccΓB
  exact cc_abs_half_le (cc_abs_sum_le fun l => cc_abs_mul_le (hI k l)
    (cc_abs3_le (hD _ _ _) (hD _ _ _) (hD _ _ _)))

theorem cc_d1_christoffel_bound {G : MetricField n} {x : E n} {B : ℝ} (hJ : ccJet G x B)
    (k i j c : Fin n) : |d1 (fun z => christoffel G z k i j) c x| ≤ ccDΓB n B := by
  obtain ⟨h2, hdet, hG, hI, hD, hDD⟩ := hJ
  have hG1 : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) x :=
    fun a b => (h2 a b).differentiableAt (by norm_num)
  have hInv := differentiableAt_inv_entry hG1 hdet
  have hd : ∀ a b e, DifferentiableAt ℝ (fun z => d1 (fun z => G z a b) e z) x :=
    fun a b e => cc_differentiableAt_d1 (h2 a b) e
  have hS : ∀ l, DifferentiableAt ℝ (fun z => d1 (fun z => G z j l) i z +
      d1 (fun z => G z i l) j z - d1 (fun z => G z i j) l z) x :=
    fun l => ((hd _ _ _).add (hd _ _ _)).sub (hd _ _ _)
  have hT : ∀ l, DifferentiableAt ℝ (fun z => (G z)⁻¹ k l * (d1 (fun z => G z j l) i z +
      d1 (fun z => G z i l) j z - d1 (fun z => G z i j) l z)) x :=
    fun l => (hInv k l).mul (hS l)
  show |d1 (fun z => (1 / 2) * ∑ l, (G z)⁻¹ k l * (d1 (fun z => G z j l) i z +
      d1 (fun z => G z i l) j z - d1 (fun z => G z i j) l z)) c x| ≤ _
  rw [cc_d1_const_mul (DifferentiableAt.fun_sum fun l _ => hT l), cc_d1_sum _ fun l _ => hT l]
  unfold ccDΓB
  refine cc_abs_half_le (cc_abs_sum_le fun l => ?_)
  have hA : DifferentiableAt ℝ (fun z => d1 (fun z => G z j l) i z +
      d1 (fun z => G z i l) j z) x := (hd _ _ _).add (hd _ _ _)
  rw [cc_d1_mul (hInv k l) (hS l), cc_d1_sub hA (hd _ _ _),
    cc_d1_add (hd _ _ _) (hd _ _ _), d1_inv_entry hG1 hdet]
  have h1 : |-∑ p, ∑ q, (G x)⁻¹ k p * d1 (fun z => G z p q) c x * (G x)⁻¹ q l| ≤
      n * (n * (B * B * B)) := by
    rw [abs_neg]
    exact cc_abs_sum_le fun p => cc_abs_sum_le fun q =>
      cc_abs_mul_le (cc_abs_mul_le (hI _ _) (hD _ _ _)) (hI _ _)
  have h3 := cc_abs_mul_le h1 (cc_abs3_le (hD j l i) (hD i l j) (hD i j l))
  have h4 := cc_abs_mul_le (hI k l) (cc_abs3_le (hDD j l i c) (hDD i l j c) (hDD i j l c))
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h3 h4

theorem cc_riem_comp_bound {G : MetricField n} {x : E n} {B : ℝ} (hJ : ccJet G x B)
    (X Y Z : E n) (hX : ∀ i, |X i| ≤ B) (hY : ∀ i, |Y i| ≤ B) (hZ : ∀ i, |Z i| ≤ B)
    (l : Fin n) : |riem G x X Y Z l| ≤ ccRcB n B := by
  have hΓ := cc_christoffel_differentiableAt G x hJ.1 hJ.2.1
  have hc := cc_christoffel_bound hJ
  have hdc := cc_d1_christoffel_bound hJ
  rw [cc_riem_apply G x hΓ, cc_fderiv_chr_apply G x hΓ, cc_fderiv_chr_apply G x hΓ,
    cc_chr_apply, cc_chr_apply]
  have hV : ∀ (U V : E n), (∀ i, |U i| ≤ B) → (∀ i, |V i| ≤ B) → ∀ j,
      |chr G x U V j| ≤ ccVB n B := by
    intro U V hU hV j
    rw [cc_chr_apply]
    exact cc_abs_sum_le fun a => cc_abs_sum_le fun b =>
      cc_abs_mul_le (cc_abs_mul_le (hc _ _ _) (hU _)) (hV _)
  have t1 : |∑ i, ∑ j, ∑ k, d1 (fun z => christoffel G z l j k) i x * X i * Y j * Z k| ≤
      n * (n * (n * (ccDΓB n B * B * B * B))) :=
    cc_abs_sum_le fun i => cc_abs_sum_le fun j => cc_abs_sum_le fun k =>
      cc_abs_mul_le (cc_abs_mul_le (cc_abs_mul_le (hdc _ _ _ _) (hX _)) (hY _)) (hZ _)
  have t2 : |∑ i, ∑ j, ∑ k, d1 (fun z => christoffel G z l j k) i x * Y i * X j * Z k| ≤
      n * (n * (n * (ccDΓB n B * B * B * B))) :=
    cc_abs_sum_le fun i => cc_abs_sum_le fun j => cc_abs_sum_le fun k =>
      cc_abs_mul_le (cc_abs_mul_le (cc_abs_mul_le (hdc _ _ _ _) (hY _)) (hX _)) (hZ _)
  have t3 : |∑ i, ∑ j, christoffel G x l i j * X i * chr G x Y Z j| ≤
      n * (n * (ccΓB n B * B * ccVB n B)) :=
    cc_abs_sum_le fun i => cc_abs_sum_le fun j =>
      cc_abs_mul_le (cc_abs_mul_le (hc _ _ _) (hX _)) (hV Y Z hY hZ j)
  have t4 : |∑ i, ∑ j, christoffel G x l i j * Y i * chr G x X Z j| ≤
      n * (n * (ccΓB n B * B * ccVB n B)) :=
    cc_abs_sum_le fun i => cc_abs_sum_le fun j =>
      cc_abs_mul_le (cc_abs_mul_le (hc _ _ _) (hY _)) (hV X Z hX hZ j)
  unfold ccRcB
  rw [abs_le] at t1 t2 t3 t4 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

/-- Pointwise bound of the coordinate curvature from jet bounds of the metric. -/
theorem cc_riem_bound {G : MetricField n} {x : E n} {B : ℝ} (hJ : ccJet G x B)
    (X Y Z W : E n) (hX : ∀ i, |X i| ≤ B) (hY : ∀ i, |Y i| ≤ B) (hZ : ∀ i, |Z i| ≤ B)
    (hW : ∀ i, |W i| ≤ B) : |gIn G x (riem G x X Y Z) W| ≤ ccRB n B := by
  unfold gIn gInner ccRB
  exact cc_abs_sum_le fun i => cc_abs_sum_le fun j =>
    cc_abs_mul_le (cc_abs_mul_le (hJ.2.2.1 i j) (cc_riem_comp_bound hJ X Y Z hX hY hZ i)) (hW j)

end D1
end LocalCalderon.Thm21.Geom
