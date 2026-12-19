module

public import Proof.LocalCalderon.GreenBdWeakSystem
public import Proof.LocalCalderon.GreenBdRepresentative
import Proof.LocalCalderon.GreenBdSystemSmooth
import Proof.LocalCalderon.InteriorH2
import Proof.LocalCalderon.ProductUCPTranspose
import TauCeti.Analysis.PDE.Ellipticity.PosDef
import TauCeti.Topology.Sets.Opens
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Set Filter TauCeti TauCeti.PDE TauCeti.MeasureTheory
open LocalCalderon.Thm21.GK0 LocalCalderon.Thm21.PU
open scoped ContDiff ENNReal

variable {n : ℕ}

theorem compact_restrict_memLp_top {F : Type*} [NormedAddCommGroup F]
    {V Ω : Opens (E n)} (hV : IsCompact (closure (V : Set (E n))))
    (hVΩ : closure (V : Set (E n)) ⊆ Ω) {f : E n → F} (hf : ContinuousOn f Ω) :
    MemLp f ⊤ (volume.restrict (V : Set (E n))) := by
  obtain ⟨M, hM⟩ := hV.exists_bound_of_continuousOn (hf.mono hVΩ)
  exact memLp_top_of_bound ((hf.mono (subset_closure.trans hVΩ)).aestronglyMeasurable V.isOpen.measurableSet)
    M ((ae_restrict_mem V.isOpen.measurableSet).mono (fun x hx => hM x (subset_closure hx)))

/-- A normalized complex homogeneous solution is smooth when the bounded
potential is smooth. The representative is the same precise representative
as in the first-order estimate. -/
theorem normalized_prep_smooth {L : Op n} {Ω : Opens (E n)}
    (hL : L.Admissible Ω) (hc : ContDiffOn ℝ ∞ L.c Ω)
    {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : SmoothElliptic Ω m)
    (hprincipal : ∀ x ∈ Ω, L.a x = cplx (m x))
    {u : E n → ℂ} (hu : VeryWeakSol L Ω u 0) : ContDiffOn ℝ ∞ (prep u) Ω := by
  obtain ⟨Du, D2u, hH, hjet⟩ := interiorH2 n L Ω hL u 0 (fun _ _ _ => MemLp.zero) hu
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨V, hxV, hVΩ, hV⟩ := Opens.exists_mem_and_isCompact_closure hx
  have hsub : V ≤ Ω := subset_closure.trans hVΩ
  have hmat : ContinuousOn m (closure (V : Set (E n))) := fun y hy =>
    continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j =>
      ((hm.1 i j).continuousOn.mono hVΩ) y hy
  obtain ⟨lam, Lam, he⟩ := exists_uniformlyEllipticOn_of_isCompact_of_posDef hV hmat
    (fun y hy => hm.2 y (hVΩ hy))
  choose w hw hh using fun b : Bool => exists_wkp_comp (component b) hH hV hVΩ
  obtain ⟨⟨_, hg, hwu⟩, _, hwD⟩ := hH
  let v := fun b => Wkp.lowerOrder 1 (w b)
  have hsystem := normalized_weak_system (L := L) (Ω := V) (he.mono_set subset_closure)
    (fun y hy => hprincipal y (hsub hy)) (fun i j => (hm.1 i j).mono hsub)
    (fun i j => compact_restrict_memLp_top hV hVΩ (hm.1 i j).continuousOn)
    (fun i j => compact_restrict_memLp_top hV hVΩ
      (((hm.1 i j).fderiv_of_isOpen Ω.isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn)
    (hwu.mono hsub) (hwD.mono hsub) (ae_restrict_of_ae_restrict_of_subset hsub hjet)
    (memLp_restrict_of_l2loc hg hV hVΩ) w hw
  choose g hgd hge using green_exists_contDiffOn_ae_eq_of_system (u := v)
    (he.mono_set subset_closure) (fun i j => (hm.1 i j).mono hsub)
    (systemDrift_smooth (fun i => (hL.2.1 i).mono hsub) (fun i j => (hm.1 i j).mono hsub))
    (systemMass_smooth (hc.mono hsub)) hsystem
  let q := fun y => (g false y : ℂ) + (g true y : ℂ) * Complex.I
  have hqd : ContDiffOn ℝ ∞ q V :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hgd false)).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hgd true)).mul contDiffOn_const)
  have heq (b : Bool) : (W1p.value (v b) : E n → ℝ) =ᵐ[volume.restrict (V : Set (E n))]
      fun y => component b (u y) := by
    change (W1p.value (Wkp.lowerOrder 1 (w b)) : E n → ℝ) =ᵐ[_] _
    rw [← Wkp.value_one, ← Wkp.value_succ]
    exact hw b
  have haq : u =ᵐ[volume.restrict (V : Set (E n))] q := by
    filter_upwards [(heq false).symm.trans (hge false), (heq true).symm.trans (hge true)] with y hre him
    dsimp [q]
    rw [← hre, ← him]
    exact (Complex.re_add_im (u y)).symm
  have hp := eqOn_preciseRepresentative_of_continuousOn V.isOpen
    (l2Loc_locallyIntegrableOn V.isOpen (l2Loc_mono hu.1 hsub)) haq hqd.continuousOn
  exact ⟨V, V.isOpen, hxV, (hqd.congr hp).mono inter_subset_right⟩

/-- The smoothness conclusion is invariant under the admissible principal
multiplier normalization. -/
theorem veryWeak_prep_smooth {L : Op n} {Ω : Opens (E n)}
    (hL : L.Admissible Ω) (hc : ContDiffOn ℝ ∞ L.c Ω)
    {u : E n → ℂ} (hu : VeryWeakSol L Ω u 0) : ContDiffOn ℝ ∞ (prep u) Ω := by
  obtain ⟨κ, hκ, hκ0, ha, hb, hN₀, m, hm, hp⟩ := Nrm_data hL
  let N := Nrm κ L
  have hN : N.Admissible Ω := ⟨ha, hb, hN₀, fun _ => 1, m, contDiffOn_const, fun _ _ => one_ne_zero,
    hm, fun z hz => by rw [hp z hz, one_smul]⟩
  have hNu : VeryWeakSol N Ω u 0 := by
    refine ⟨hu.1, ?_⟩
    intro φ hφ hφc hs
    change (∫ y, u y * (Nrm κ L).appT φ y) = _
    rw [Nrm_appT]
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using
      hu.2 _ (contDiff_inv_mul Ω.isOpen hκ hκ0 hφ hs) hφc.mul_left
        (tsupport_mul_subset_right.trans hs)
  exact normalized_prep_smooth hN ((hκ.inv hκ0).mul hc) hm hp hNu

end LocalCalderon.Thm21.GB
