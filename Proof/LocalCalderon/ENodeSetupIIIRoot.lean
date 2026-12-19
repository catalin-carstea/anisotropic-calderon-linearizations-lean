module

public import Proof.LocalCalderon.ENodeSetupIII
public import Proof.LocalCalderon.ENodeSetupIIIChartGreen
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set TopologicalSpace MeasureTheory Filter
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- Prepare case (iii) on an arbitrary root chart. The collar is formed after
a common linear chart change and a subsequent scalar dilation. The final
implication transports the vanishing germ through both maps. -/
theorem setupIII_root (hn : 2 ≤ n) (I : Interface n)
    (g : MetricField n) (hg : SmoothElliptic I.U g)
    (A : Fin 2 → E n → Fin n → ℂ) (hA : ∀ j i, ContDiffOn ℝ ∞ (fun x => A j x i) I.U)
    (q : Fin 2 → E n → ℂ) (hq : ∀ j, LInfLoc (I.U : Set (E n)) (q j))
    (f : E n → ℂ) (hf : L2Loc (I.U : Set (E n)) f) (hfW : f =ᵐ[volume.restrict I.W] 0)
    (G H : P n → ℂ) (hG : GreenKernel (magOp g (A 0) (q 0)) I.U G)
    (hH : WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
      (fun φ y => (Jg g y : ℂ) * f y * φ y) I.X G H)
    (hvan : I.Vanishes H) :
    ∃ (K : ℕ → ℝ) (Kc Cf CJ Cv : ℝ), 0 < Cv ∧ ∀ m : ℕ, ∃ (CG CF : ℝ) (S : Setting n)
      (gd : MetricField n) (A₀ A₁ : E n → Fin n → ℂ) (q₀ q₁ fd vd ud : E n → ℂ),
      CaseIIIOut S m K Kc CG CF Cf CJ Cv gd A₀ A₁ q₀ q₁ fd vd ud ∧
      CaseIIIJetPayload S m Kc CF fd ∧
      ((∃ V ∈ 𝓝 (0 : E n), fd =ᵐ[volume.restrict V] 0) →
        ∃ V ∈ 𝓝 (0 : E n), f =ᵐ[volume.restrict V] 0) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨e, hg', hg0, htan⟩ := caseIII_root_geometry hn I g hg
  let I' := Interface.linearPull I e
  let g' := linearPullMetric e g
  let A' := fun j => linearPullPotential e (A j)
  let q' := fun j => q j ∘ e
  let f' := f ∘ e
  let G' := G ∘ pairChart e
  let H' := H ∘ pairChart e
  have hA' : ∀ j i, ContDiffOn ℝ ∞ (fun x => A' j x i) I'.U :=
    fun j => linearPullPotential_smooth e (hA j)
  have hq' : ∀ j, LInfLoc (I'.U : Set (E n)) (q' j) := fun j => chart_l2 e (hq j)
  have hf' : L2Loc (I'.U : Set (E n)) f' := chart_l2 e hf
  have hfW' : f' =ᵐ[volume.restrict I'.W] 0 := by
    rw [Interface.linearPull_W]
    exact chart_ae e hfW
  have hG' : GreenKernel (magOp g' (A' 0) (q' 0)) I'.U G' :=
    greenKernel_linearPull e hg (hA 0) (hq 0) hG
  have hH' := mixed_linearPull I e g hg A hA q f hH
  have hvan' := linearPull_vanishes I e hvan
  obtain ⟨K, Kc, Cf, CJ, Cv, hCv, hSetup⟩ :=
    setupIII_weak_normalized hn I' g' hg' hg0 htan A' hA' q' hq' f' hf' hfW' G' H' hG' hH' hvan'
  refine ⟨K, Kc, Cf, CJ, Cv, hCv, fun m => ?_⟩
  obtain ⟨CG, CF, S, gd, A₀, A₁, q₀, q₁, fd, vd, ud, hOut, hJets, _, hback⟩ := hSetup m
  exact ⟨CG, CF, S, gd, A₀, A₁, q₀, q₁, fd, vd, ud, hOut, hJets, fun h => chart_zero_germ e (hback h)⟩

end LocalCalderon.Thm21.Geom
