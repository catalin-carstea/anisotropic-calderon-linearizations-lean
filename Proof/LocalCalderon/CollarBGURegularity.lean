module

public import Proof.LocalCalderon.CollarBGUShooting
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter
open scoped ContDiff Topology
variable {n : ℕ}

/-- Smooth coefficients and nonzero determinants give a smooth coordinate spray. -/
theorem scaled_spray_contDiffOn (k : MetricField n) (δ : ℝ)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun x => k x i j) (ball 0 1))
    (hn : ∀ x ∈ ball (0 : E n) 1, (k x).det ≠ 0) :
    ContDiffOn ℝ ∞ (scaledSpray k δ) (ball (0 : E n) 1 ×ˢ univ) := by
  have hinv (i j : Fin n) : ContDiffOn ℝ ∞ (fun x => (k x)⁻¹ i j) (ball 0 1) := by
    have hdet := ContDiffOn.matrix_det hs
    have hadj := ContDiffOn.matrix_adjugate hs i j
    have he : (fun x => (k x)⁻¹ i j) =
        fun x => ((k x).det)⁻¹ * (k x).adjugate i j := by
      funext x
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    rw [he]
    exact (hdet.inv hn).mul hadj
  have hd (i j l : Fin n) :
      ContDiffOn ℝ ∞ (fun x => d1 (fun y => k y j l) i x) (ball 0 1) :=
    ((hs j l).fderiv_of_isOpen (m := ∞) isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hΓ (l i j : Fin n) :
      ContDiffOn ℝ ∞ (fun x => christoffel k x l i j) (ball 0 1) := by
    unfold christoffel
    exact contDiffOn_const.mul (ContDiffOn.sum fun a _ =>
      (hinv l a).mul (((hd i j a).add (hd j i a)).sub (hd a i j)))
  have hvel (i : Fin n) : ContDiff ℝ ∞ (fun p : E n × E n => p.2 i) := by
    have hproj : ContDiff ℝ ∞ (fun x : E n => x i) :=
      (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff
    exact hproj.comp contDiff_snd
  have hchr : ContDiffOn ℝ ∞ (fun p : E n × E n => chr k p.1 p.2 p.2)
      (ball (0 : E n) 1 ×ˢ univ) := by
    unfold chr
    refine ContDiffOn.sum fun l _ => ContDiffOn.smul_const (ContDiffOn.sum fun i _ =>
      ContDiffOn.sum fun j _ => ?_) (axis l : E n)
    have h : ContDiffOn ℝ ∞ (fun p : E n × E n => christoffel k p.1 l i j)
        (ball (0 : E n) 1 ×ˢ univ) :=
      (hΓ l i j).comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
    exact (h.mul (hvel i).contDiffOn).mul (hvel j).contDiffOn
  exact (contDiff_snd.contDiffOn.prodMk hchr.neg).const_smul δ

/-- Unscaling the velocity in a Picard trajectory gives a coordinate geodesic. -/
theorem scaled_spray_geod_on (k : MetricField n) (δ : ℝ)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun x => k x i j) (ball 0 1))
    (hn : ∀ x ∈ ball (0 : E n) 1, (k x).det ≠ 0)
    (α : ℝ → E n × E n)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt α (scaledSpray k δ (α t)) t)
    (hb : ∀ t, ‖α t‖ ≤ 1 / 2) :
    ∀ t ∈ Ioo (-1 : ℝ) 2, ContDiffAt ℝ 2 (fun r => (α r).1) t ∧
      deriv (deriv (fun r => (α r).1)) t + chr k (α t).1
        (deriv (fun r => (α r).1) t) (deriv (fun r => (α r).1) t) = 0 := by
  let U := Ioo (-1 : ℝ) 2
  have hU : IsOpen U := isOpen_Ioo
  have hm : MapsTo α U (ball (0 : E n) 1 ×ˢ univ) := fun t _ =>
    ⟨mem_ball_zero_iff.mpr ((norm_fst_le (α t)).trans_lt ((hb t).trans_lt (by norm_num))), trivial⟩
  have hderiv : EqOn (deriv α) (fun t => scaledSpray k δ (α t)) U :=
    fun t ht => (hd t ht).deriv
  have hc : ContinuousOn α U := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hd' : DifferentiableOn ℝ α U := fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have hS := scaled_spray_contDiffOn k δ hs hn
  have h₁ : ContDiffOn ℝ 1 α U := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    exact ⟨hd', by simp, contDiffOn_zero.mpr ((hS.continuousOn.comp hc hm).congr hderiv)⟩
  have h₂ : ContDiffOn ℝ 2 α U := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    exact ⟨hd', by simp, ((hS.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp h₁ hm).congr hderiv⟩
  intro t ht'

  have hp r (hr : r ∈ U) : HasDerivAt (fun u => (α u).1) (δ • (α r).2) r :=
    (ContinuousLinearMap.fst ℝ (E n) (E n)).hasFDerivAt.comp_hasDerivAt r (hd r hr)
  have hq : HasDerivAt (fun u => (α u).2)
      (-δ • chr k (α t).1 (α t).2 (α t).2) t := by
    have h := (ContinuousLinearMap.snd ℝ (E n) (E n)).hasFDerivAt.comp_hasDerivAt t (hd t ht')
    change HasDerivAt (fun u => (α u).2) (δ • (-chr k (α t).1 (α t).2 (α t).2)) t at h
    rwa [smul_neg, ← neg_smul] at h
  refine ⟨contDiffAt_fst.comp t (h₂.contDiffAt (hU.mem_nhds ht')), ?_⟩
  have he : deriv (fun u => (α u).1) =ᶠ[𝓝 t] fun u => δ • (α u).2 := by
    filter_upwards [hU.mem_nhds ht'] with r hr using (hp r hr).deriv
  have hacc : HasDerivAt (fun u => δ • (α u).2)
      (δ • (-δ • chr k (α t).1 (α t).2 (α t).2)) t := hq.const_smul δ
  rw [he.deriv_eq, hacc.deriv, (hp t ht').deriv, D1.cc_chr_smul_left,
    D1.cc_chr_smul_right, neg_smul, smul_neg, neg_add_cancel]

end LocalCalderon.Thm21.Geom.BG
