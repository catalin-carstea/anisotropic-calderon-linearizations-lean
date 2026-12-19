module
public import Proof.LocalCalderon.ENodeDefs
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

theorem exists_isStep : ∃ θ₀ : ℝ → ℝ, IsStep θ₀ :=
  ⟨fun u => Real.smoothTransition (u - 2),
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const),
    fun u hu => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun u hu => Real.smoothTransition.one_of_one_le (by linarith)⟩

theorem locOp_zero (l : ℕ) : LocOp l (0 : (E n → ℂ) → E n → ℂ) :=
  ⟨0, 0, fun F x => by simp, fun _ => rfl, fun _ => rfl⟩

namespace Collar
variable (C : Collar n)
theorem Y_sub_Ω : C.Y ⊆ C.Ω := fun x hx => by
  rw [C.Y_def] at hx; exact C.Ωc_sub hx.1

theorem Y₀_sub_int : C.Y₀ ⊆ interior C.Y := subset_closure.trans C.Y₀_sub

theorem vBd_one : C.VBd 1 (fun _ => (1 : ℂ)) :=
  ⟨contDiffOn_const, fun w _ => by simp⟩

theorem traceHyp_of_rest {m : ℕ} {s σ CF CH Cprep : ℝ} {L₁ L₂ : Op n} {H F₀ : P n → ℂ}
    {DH : P n → P n →L[ℝ] ℂ} {D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ} {J a : E n → ℂ}
    (hR : C.TraceRest m s σ CF Cprep L₁ L₂ H F₀ DH D2H J) (hc : C.TraceC m s CH H a) :
    C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a :=
  ⟨hR.1, hR.2.1, hR.2.2.1, hc, hR.2.2.2.1, hR.2.2.2.2⟩


/-- Glue (mid-tier): equal metrics give (metricbound) with `C₀ = 0`. -/
theorem metricBound_of_eq (h : ∀ x ∈ C.Ω, C.gm 1 x = C.gm 0 x) (m : ℕ) (s : ℝ) :
    C.MetricBound 0 m s := by
  intro y hy i k
  have hyΩ : y ∈ C.Ω := C.Y_sub_Ω hy
  have he : (fun x => ((C.gam 1 x)⁻¹ - (C.gam 0 x)⁻¹) i k) =ᶠ[𝓝 y] 0 := by
    filter_upwards [C.Ω.isOpen.mem_nhds hyΩ] with x hx
    simp [Collar.gam, h x hx]
  have hp : ((C.gam 1 y)⁻¹ - (C.gam 0 y)⁻¹) i k = 0 := he.self_of_nhds
  have hd : fderiv ℝ (fun x => ((C.gam 1 x)⁻¹ - (C.gam 0 x)⁻¹) i k) y = 0 := by
    calc
      _ = fderiv ℝ (fun _ : E n => (0 : ℝ)) y := he.fderiv_eq
      _ = 0 := by simp
  change |((C.gam 1 y)⁻¹ - (C.gam 0 y)⁻¹) i k| ≤ 0 * C.r m s y ^ 2 ∧
    ‖fderiv ℝ (fun x => ((C.gam 1 x)⁻¹ - (C.gam 0 x)⁻¹) i k) y‖ ≤ 0 * C.r m s y ^ 2
  rw [hp, hd]
  simp

/-- Glue (mid-tier): (c) depends on `a` only a.e. on `Y` (`midP` lies over `Y`). -/
theorem traceC_congr_a {m : ℕ} {s CH : ℝ} {H : P n → ℂ} {a₁ a₂ : E n → ℂ}
    (hc : C.TraceC m s CH H a₁) (ha : a₁ =ᵐ[volume.restrict (interior C.Y)] a₂)
    (hfr : volume (frontier C.Y) = 0) : C.TraceC m s CH H a₂ := by
  have hi : ∀ᵐ y ∂(volume : Measure (E n)), y ∈ interior C.Y → a₁ y = a₂ y :=
    (ae_restrict_iff' isOpen_interior.measurableSet).1 ha
  have hf : ∀ᵐ y ∂(volume : Measure (E n)), y ∉ frontier C.Y := by
    rw [ae_iff]
    simpa using hfr
  have hy : ∀ᵐ y ∂(volume : Measure (E n)), y ∈ C.Y → a₁ y = a₂ y := by
    filter_upwards [hi, hf] with y hi hf hy
    apply hi
    by_contra hn
    exact hf ⟨subset_closure hy, hn⟩
  have hp : ∀ᵐ p ∂(volume : Measure (P n)), p.2 ∈ C.Y → a₁ p.2 = a₂ p.2 := by
    change ∀ᵐ p ∂((volume : Measure (E n)).prod (volume : Measure (E n))), _
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (E n))) (ν := (volume : Measure (E n)))).tendsto_ae.eventually hy
  have hm : ∀ᵐ p ∂(volume.restrict (C.midP m s)), p.2 ∈ C.Y := by
    exact ae_restrict_of_ae_restrict_of_subset (show C.midP m s ⊆ Prod.snd ⁻¹' C.Y from fun p hp => hp.1)
      (ae_restrict_mem (C.Y_compact.isClosed.measurableSet.preimage measurable_snd))
  filter_upwards [hc, ae_restrict_of_ae hp, hm] with p hc hp hm
  simpa only [hp hm] using hc

/-- An admissible curve has its first endpoint in the open domain. -/
theorem enode_ed_eq_top_of_not_mem (x y : E n) (hx : x ∉ C.Ω) : C.ed x y = ⊤ := by
  unfold ed cedist
  apply iInf_eq_top.mpr
  intro c
  apply iInf_eq_top.mpr
  intro hc
  have hx' := hc.2.2.2 0 (by simp)
  rw [hc.2.1] at hx'
  exact (hx hx').elim

/-- The intermediate region lies in the metric domain in its first coordinate. -/
theorem enode_midP_sub_domain (m : ℕ) (s : ℝ) : C.midP m s ⊆ (C.Ω : Set (E n)) ×ˢ C.Y := by
  intro p hp
  refine ⟨?_, hp.1⟩
  by_contra hn
  have ht := C.enode_ed_eq_top_of_not_mem p.1 p.2 hn
  change p.2 ∈ C.Y ∧ ENNReal.ofReal (C.z m s p.2 / 2) < C.ed p.1 p.2 ∧ C.ed p.1 p.2 < ENNReal.ofReal (3 * C.z m s p.2) at hp
  rw [ht] at hp
  exact (not_top_lt hp.2.2).elim

end Collar
namespace Setting
variable (S : Setting n)
theorem extAt_of_unionExt {m : ℕ} {N : Set (P n)} {H' : P n → ℂ} (h : S.UnionExt m N H')
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : S.ExtAt m s N H' :=
  ⟨h.1, fun p hp => h.2.1 (mem_biUnion hs hp), h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem tube_sub_spheres (m : ℕ) (s : ℝ) : S.C.Tube m s ⊆ S.spheres m s :=
  fun _ hp => ⟨interior_subset hp.1, hp.2.2.1.le, hp.2.2.2.le⟩

theorem extAt_of_extendsTo {m : ℕ} {s : ℝ} (h : S.ExtendsTo (S.spheres m s)) :
    ∃ N H', S.ExtAt m s N H' := by
  obtain ⟨N, hN, hsub, hoff, -, H', hW, hae⟩ := h
  exact ⟨N, H', hN, (S.tube_sub_spheres m s).trans hsub, hoff, hW, hae⟩

end Setting
namespace CaseI
variable (F : CaseI n)
theorem locOp_T : LocOp 1 F.T :=
  ⟨fun x i => F.X i x, 0, fun _ _ => by simp [T], fun h => absurd h one_ne_zero, fun _ => rfl⟩

theorem locOp_Sop : LocOp 1 F.Sop :=
  ⟨fun x i => F.Yv i x, 0, fun _ _ => by simp [Sop], fun h => absurd h one_ne_zero, fun _ => rfl⟩

end CaseI
theorem Collar.t_continuousOn (C : Collar n) : ContinuousOn C.t C.Y :=
  (C.ψ_smooth.continuousOn.mono fun x hx => by rw [C.Y_def] at hx; exact hx.1).sub
    continuousOn_const

theorem locOp_mul (c : E n → ℂ) : LocOp 0 (fun F x => c x * F x) :=
  ⟨0, c, fun F x => by simp, fun _ => rfl, fun h => absurd h zero_ne_one⟩

theorem locOp_negMul (c : E n → ℂ) : LocOp 0 (fun F x => -(c x * F x)) :=
  ⟨0, fun x => -c x, fun F x => by simp, fun _ => rfl, fun h => absurd h zero_ne_one⟩

/-- `Std.van` from the root hypothesis `I.Vanishes H` (a dilation preserves null sets). -/
theorem van_of_dilation (S : Setting n) (I : Interface n) (G H : P n → ℂ) (hD : S.DilOf I G H)
    (hvan : I.Vanishes H) : S.Van := by
  obtain ⟨lam, cG, cH, G', hlam, hU, hW, hG, hGs, hGe, hHe⟩ := hD
  let A : Set (P n) := ((S.C.Ω : Set (E n)) ×ˢ S.C.W) ∩ offDiag
  let B : Set (P n) := ((I.U : Set (E n)) ×ˢ I.W) ∩ offDiag
  have hmap : MapsTo (fun p : P n => lam • p) A B := by
    intro p hp
    have hw : p.2 ∈ S.C.Ω ∧ lam • p.2 ∈ I.W := by simpa [hW] using hp.1.2
    refine ⟨⟨hU p.1 hp.1.1, hw.2⟩, ?_⟩
    change lam • p.1 ≠ lam • p.2
    intro he
    exact hp.2 ((smul_right_injective (E n) (ne_of_gt hlam)) he)
  have hqm0 : QuasiMeasurePreserving (fun p : P n => lam • p) volume volume := by
    change QuasiMeasurePreserving (Prod.map (fun x : E n => lam • x) (fun x : E n => lam • x))
      ((volume : Measure (E n)).prod volume) ((volume : Measure (E n)).prod volume)
    exact (Measure.quasiMeasurePreserving_smul (volume : Measure (E n)) (ne_of_gt hlam)).prodMap
      (Measure.quasiMeasurePreserving_smul (volume : Measure (E n)) (ne_of_gt hlam))
  have hqm : QuasiMeasurePreserving (fun p : P n => lam • p) (volume.restrict A) (volume.restrict B) :=
    hqm0.restrict hmap
  have hh := hqm.tendsto_ae.eventually hvan
  filter_upwards [hh] with p hp
  change S.H p = 0
  rw [hHe p]
  change H (lam • p.1, lam • p.2) = 0 at hp
  simp [hp]

end LocalCalderon.Thm21.Geom
