module

public import Proof.LocalCalderon.ENodeE2CodexPartition
public import Proof.LocalCalderon.GreenJoint
import Proof.LocalCalderon.ENodeE3Moments
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.E2Codex

open Set MeasureTheory Filter TopologicalSpace
open LocalCalderon.Thm21.E12 LocalCalderon.Thm21.Geom LocalCalderon.Thm21.PU
open scoped ENNReal ContDiff Topology

variable {n : ℕ}

theorem app_germ (L : Op n) {f g : E n → ℂ} {x : E n} (h : f =ᶠ[𝓝 x] g) :
    L.app f x = L.app g x := by
  have hD := h.fderiv (𝕜 := ℝ)
  unfold Op.app Op.jet
  rw [h.self_of_nhds, hD.self_of_nhds, (hD.fderiv (𝕜 := ℝ)).self_of_nhds]

theorem appT_germ (L : Op n) {f g : E n → ℂ} {x : E n} (h : f =ᶠ[𝓝 x] g) :
    L.appT f x = L.appT g x := by
  have h1 (i : Fin n) :
      d1 (fun z => L.b z i * f z) i x = d1 (fun z => L.b z i * g z) i x := by
    have he : (fun z => L.b z i * f z) =ᶠ[𝓝 x] (fun z => L.b z i * g z) :=
      Filter.EventuallyEq.rfl.mul h
    exact congrArg (fun D : E n →L[ℝ] ℂ => D (axis i)) (he.fderiv (𝕜 := ℝ)).self_of_nhds
  have h2 (i j : Fin n) :
      d2 (fun z => L.a z i j * f z) i j x = d2 (fun z => L.a z i j * g z) i j x := by
    have he : (fun z => L.a z i j * f z) =ᶠ[𝓝 x] (fun z => L.a z i j * g z) :=
      Filter.EventuallyEq.rfl.mul h
    have hd : (fun z => (fderiv ℝ (fun w => L.a w i j * f w) z) (axis j)) =ᶠ[𝓝 x]
        (fun z => (fderiv ℝ (fun w => L.a w i j * g w) z) (axis j)) := (he.fderiv (𝕜 := ℝ)).mono (fun z hz =>
      congrArg (fun D : E n →L[ℝ] ℂ => D (axis j)) hz)
    exact congrArg (fun D : E n →L[ℝ] ℂ => D (axis i)) (hd.fderiv (𝕜 := ℝ)).self_of_nhds
  unfold Op.appT
  simp_rw [h1, h2, h.self_of_nhds]

theorem inX_germ {T : (E n → ℂ) → E n → ℂ}
    (hT : ∀ {f g x}, f =ᶠ[𝓝 x] g → T f x = T g x)
    {f g : P n → ℂ} {p : P n} (h : f =ᶠ[𝓝 p] g) :
    inX T f =ᶠ[𝓝 p] inX T g := by
  filter_upwards [eventually_eventually_nhds.2 h] with q hq
  change f =ᶠ[𝓝 q] g at hq
  exact hT (hq.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt)

theorem inY_germ {T : (E n → ℂ) → E n → ℂ}
    (hT : ∀ {f g x}, f =ᶠ[𝓝 x] g → T f x = T g x)
    {f g : P n → ℂ} {p : P n} (h : f =ᶠ[𝓝 p] g) :
    inY T f =ᶠ[𝓝 p] inY T g := by
  filter_upwards [eventually_eventually_nhds.2 h] with q hq
  change f =ᶠ[𝓝 q] g at hq
  exact hT (hq.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt)

theorem B_germ (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0)
    {f g : P n → ℂ} {p : P n} (hf : ContDiff ℝ ∞ (fun y => f (p.1, y)))
    (hg : ContDiff ℝ ∞ (fun y => g (p.1, y))) (h : f =ᶠ[𝓝 p] g) :
    inY S.B f p = inY S.B g p :=
  e3_B_local S hB hf hg (h.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt)

theorem beta_germ (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0)
    {f g : P n → ℂ} {p : P n} {θ₀ : ℝ → ℝ} {m : ℕ} {s : ℝ}
    (hf : ContDiff ℝ ∞ (fun y => (1 - (S.C.cut θ₀ m s (p.1, y) : ℂ)) * inX S.L₁.appT f (p.1, y)))
    (hg : ContDiff ℝ ∞ (fun y => (1 - (S.C.cut θ₀ m s (p.1, y) : ℂ)) * inX S.L₁.appT g (p.1, y)))
    (h : f =ᶠ[𝓝 p] g) :
    inY S.B (fun q => (1 - (S.C.cut θ₀ m s q : ℂ)) * inX S.L₁.appT f q) p =
      inY S.B (fun q => (1 - (S.C.cut θ₀ m s q : ℂ)) * inX S.L₁.appT g q) p :=
  B_germ S hB hf hg (Filter.EventuallyEq.rfl.mul (inX_germ (appT_germ S.L₁) h))

theorem B_finsum (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0)
    {ι : Type*} (t : Finset ι) {f : ι → E n → ℂ} (hf : ∀ i ∈ t, ContDiff ℝ ∞ (f i)) (x : E n) :
    S.B (fun y => ∑ i ∈ t, f i y) x = ∑ i ∈ t, S.B (f i) x := by
  have hdf (i) (hi : i ∈ t) (k : Fin n) :
      ContDiff ℝ ∞ (fun y => d1 (f i) k y) := (hf i hi).fderiv_right (m := ∞) (by simp) |>.clm_apply contDiff_const
  have hd (y : E n) (j : Fin n) :
      d1 (fun z => ∑ i ∈ t, f i z) j y = ∑ i ∈ t, d1 (f i) j y :=
    d1_finsum t (fun i hi => (hf i hi).differentiable (by simp) y) j
  have hd2 (j k : Fin n) :
      d2 (fun z => ∑ i ∈ t, f i z) j k x = ∑ i ∈ t, d2 (f i) j k x := by
    change d1 (fun y => d1 (fun z => ∑ i ∈ t, f i z) k y) j x = _
    simp_rw [hd]
    exact d1_finsum t (fun i hi => (hdf i hi k).differentiable (by simp) x) j
  rw [hB.1 _ (ContDiff.sum hf) x]
  rw [Finset.sum_congr rfl (fun i hi => hB.1 (f i) (hf i hi) x)]
  simp only [hd, hd2, Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := t)]
  congr 1
  congr 1
  rw [Finset.sum_comm (s := t) (t := Finset.univ)]
  congr 1
  funext j
  exact Finset.sum_comm

#print axioms B_finsum

end LocalCalderon.Thm21.E2Codex
