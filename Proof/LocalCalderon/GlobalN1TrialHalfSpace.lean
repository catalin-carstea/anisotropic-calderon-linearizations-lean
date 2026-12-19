module

public import Proof.LocalCalderon.GlobalN1CollarGlue
public import Proof.LocalCalderon.GlobalElectricCapApprox
public import Proof.LocalCalderon.H10Space
import Mathlib

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set Filter MeasureTheory Global.Cap Global.ElectricCap FinAtlas
open scoped ContDiff Manifold Topology ENNReal

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ (d + 1)
local notation "Ie" => 𝓘(ℝ, E (d + 1))
local notation "Ic" => 𝓘(ℝ, ℂ)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem chartFrame_read_continuous (D : ProductBoundaryChart (d + 1) M)
    (p : M) (j : Fin (d + 1)) :
    ContinuousOn (fun x => mfderiv J Ie ((splitL (d + 1)).symm ∘ D.coord) x (fr p x j))
      (D.coord.source ∩ (extChartAt J p).source) := by
  let Q := (splitL (d + 1)).symm ∘ D.coord
  let e := extChartAt J p
  let s := e.target ∩ e.symm ⁻¹' D.coord.source
  have hQ : ContMDiffOn J Ie ∞ Q D.coord.source :=
    (splitL (d + 1)).symm.contDiff.contMDiff.comp_contMDiffOn D.smooth
  have hs : ContDiffOn ℝ ∞ (Q ∘ e.symm) s :=
    contMDiffOn_iff_contDiffOn.mp (hQ.comp
      ((contMDiffOn_extChartAt_symm (I := J) p).mono inter_subset_left) inter_subset_right)
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := d) (M := M) p
  have hn (z : E (d + 1)) (hz : z ∈ s) : 𝓝[s] z = 𝓝[range J] z := by
    have hp : e.symm ⁻¹' D.coord.source ∈ 𝓝[e.target] z :=
      (continuousOn_extChartAt_symm (I := J) p z hz.1).preimage_mem_nhdsWithin
        (D.open_source.mem_nhds hz.2)
    have hzO : z ∈ O := by
      have hh : z ∈ e.target := hz.1
      rw [hOT] at hh
      exact hh.1
    change 𝓝[e.target ∩ e.symm ⁻¹' D.coord.source] z = _
    rw [nhdsWithin_inter_of_mem' hp, hOT,
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO))]
  have hud : UniqueDiffOn ℝ s := fun z hz =>
    (uniqueDiffWithinAt_congr (hn z hz)).2 ((𝓡∂ (d + 1)).uniqueDiffOn z (extChartAt_target_subset_range p hz.1))
  have hc := (hs.continuousOn_fderivWithin hud (by simp)).clm_apply
    (continuousOn_const (c := axis j))
  have hm : MapsTo e (D.coord.source ∩ e.source) s := by
    intro x hx
    exact ⟨e.map_source hx.2, by change e.symm (e x) ∈ D.coord.source; rw [e.left_inv hx.2]; exact hx.1⟩
  refine (hc.comp ((continuousOn_extChartAt (I := J) p).mono inter_subset_right) hm).congr ?_
  intro x hx
  have he := (stdB d).fderivWithin_comp_extChartAt_symm_apply p (e.map_source hx.2) Q j
  rw [stdB_apply, localFrame_stdB p (e.map_source hx.2) j, e.left_inv hx.2] at he
  symm
  exact (congrArg (fun L : E (d + 1) →L[ℝ] E (d + 1) => L (axis j))
    (fderivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEqSet.mp (hn _ (hm hx))))).trans he


/-- Uniformly bounded scaled Euclidean first jets give uniformly bounded scaled
energy jets of the corresponding smooth manifold trace lifts. -/
theorem traceLiftJets_scaled_bound_halfspace (𝒜 : FinAtlas (d + 1) M) (μ : Measure M)
    [IsFiniteMeasure μ] (D : ProductBoundaryChart (d + 1) M)
    {Γ : Set M} {K : Set (E (d + 1))} {U : ℕ → E (d + 1) → ℂ}
    {v : ℕ → traceLifts (m := d) Γ} {h : ℕ → ℝ} {B : ℝ}
    (hK : IsCompact K) (hKD : K ⊆ splitL (d + 1) ⁻¹' D.ambient)
    (hU : ∀ k, ContDiff ℝ ∞ (U k)) (hUs : ∀ k, tsupport (U k) ⊆ K)
    (hvS : ∀ k, tsupport (v k : M → ℂ) ⊆ D.coord.source)
    (hEq : ∀ k, EqOn (U k) ((v k : M → ℂ) ∘ modelChartInverse D) (modelChartTarget D))
    (hscale : ∀ k, 0 ≤ h k)
    (hbound : ∀ k y, y ∈ K → 0 ≤ y 0 → h k * ‖U k y‖ ≤ B ∧ h k * ‖fderiv ℝ (U k) y‖ ≤ B) :
    ∃ C : ℝ, ∀ k, h k * ‖traceLiftJets 𝒜 μ Γ (v k)‖ ≤ C := by
  let Q := (splitL (d + 1)).symm ∘ D.coord
  let P := modelChartInverse D
  let F := K ∩ halfSpace (d + 1)
  let L := P '' F
  have hFT : F ⊆ modelChartTarget D := by
    rw [modelChartTarget_eq]
    exact inter_subset_inter_left _ hKD
  have hcF : IsCompact F := hK.inter_right (by
    rw [C1.halfSpace_eq_range]
    exact ModelWithCorners.isClosed_range _)
  have hcL : IsCompact L :=
    hcF.image_of_continuousOn ((modelChartInverse_contMDiffOn D).continuousOn.mono hFT)
  have hLS : L ⊆ D.coord.source := by
    rintro x ⟨y, hy, rfl⟩
    exact D.coord.map_target (hFT hy)
  have hQP {y : E (d + 1)} (hy : y ∈ modelChartTarget D) : Q (P y) = y := by
    change (splitL (d + 1)).symm (D.coord (D.coord.symm (splitL (d + 1) y))) = y
    rw [D.coord.right_inv hy, ContinuousLinearEquiv.symm_apply_apply]
  have hQT {x : M} (hx : x ∈ D.coord.source) : Q x ∈ modelChartTarget D := by
    change splitL (d + 1) ((splitL (d + 1)).symm (D.coord x)) ∈ D.coord.target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact D.coord.map_source hx
  have hPQ {x : M} (hx : x ∈ D.coord.source) : P (Q x) = x := by
    change D.coord.symm (splitL (d + 1) ((splitL (d + 1)).symm (D.coord x))) = x
    rw [ContinuousLinearEquiv.apply_symm_apply, D.coord.left_inv hx]
  have hOn (k : ℕ) {x : M} (hx : x ∈ D.coord.source) : (v k : M → ℂ) x = U k (Q x) := by
    have he := (hEq k (hQT hx)).symm
    change (v k : M → ℂ) (P (Q x)) = _ at he
    rwa [hPQ hx] at he
  have hvL (k : ℕ) : tsupport (v k : M → ℂ) ⊆ L := by
    apply closure_minimal _ hcL.isClosed
    intro x hx
    have hxS := hvS k (subset_closure hx)
    have hq : Q x ∈ Function.support (U k) := by
      rw [Function.mem_support, ← hOn k hxS]
      exact hx
    refine ⟨Q x, ⟨hUs k (subset_closure hq), ?_⟩, hPQ hxS⟩
    exact (modelChartTarget_eq D ▸ hQT hxS).2
  have hQ : ContMDiffOn J Ie ∞ Q D.coord.source :=
    (splitL (d + 1)).symm.contDiff.contMDiff.comp_contMDiffOn D.smooth
  let R (a : Fin 𝒜.N) (j : Fin (d + 1)) (x : M) : E (d + 1) :=
    mfderiv J Ie Q x (fr (𝒜.pt a) x j)
  have hRb (a : Fin 𝒜.N) (j : Fin (d + 1)) :
      ∃ c : ℝ, ∀ x ∈ L ∩ 𝒜.S a, ‖R a j x‖ ≤ c := by
    apply (hcL.inter_right (𝒜.isCompact_S a).isClosed).exists_bound_of_continuousOn
    exact (chartFrame_read_continuous D (𝒜.pt a) j).mono fun x hx =>
      ⟨hLS hx.1, 𝒜.S_sub_source hx.2⟩
  choose c hc using hRb
  let A : ℝ := 1 + ∑ a, ∑ j, |c a j|
  have hA : 1 ≤ A := le_add_of_nonneg_right <| Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg (c a j)
  have hR (a : Fin 𝒜.N) (j : Fin (d + 1)) (x : M) (hx : x ∈ L ∩ 𝒜.S a) :
      ‖R a j x‖ ≤ A := by
    exact (hc a j x hx).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (fun i _ => abs_nonneg (c a i)) (Finset.mem_univ j)).trans
        ((Finset.single_le_sum (f := fun a => ∑ j, |c a j|)
          (fun b _ => Finset.sum_nonneg (fun j _ => abs_nonneg (c b j))) (Finset.mem_univ a)).trans
          (le_add_of_nonneg_left zero_le_one))))
  let C₀ : ℝ := (Fintype.card (Option (Fin (d + 1))) : ℝ) * (max 0 B * A)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hpoint (k : ℕ) (x : M) : h k * ‖𝒜.jet (v k) (dform (v k)) x‖ ≤ C₀ := by
    by_cases hx : x ∈ L
    · have hxS := hLS hx
      have hQK : Q x ∈ K := by
        obtain ⟨y, hy, rfl⟩ := hx
        rw [hQP (hFT hy)]
        exact hy.1
      have hQ₀ : 0 ≤ Q x 0 := (modelChartTarget_eq D ▸ hQT hxS).2
      have hval := (hbound k (Q x) hQK hQ₀).1
      have hder := (hbound k (Q x) hQK hQ₀).2
      have hEqN : (v k : M → ℂ) =ᶠ[𝓝 x] U k ∘ Q :=
        mem_of_superset (D.open_source.mem_nhds hxS) fun y hy => hOn k hy
      have hchain := mfderiv_comp x
        ((hU k).contMDiff.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
        ((hQ.contMDiffAt (D.open_source.mem_nhds hxS)).mdifferentiableAt (by simp))
      have hD : dform (v k) x = (fderiv ℝ (U k) (Q x)).comp (mfderiv J Ie Q x) := by
        change mfderiv J Ic (v k : M → ℂ) x = _
        rw [hEqN.mfderiv_eq (I := J) (I' := Ic), hchain, mfderiv_eq_fderiv]
        rfl
      have hcomp (o : Option (Fin (d + 1))) :
          h k * ‖𝒜.jet (v k) (dform (v k)) x o‖ ≤ max 0 B * A := by
        cases o with
        | none =>
          rw [FinAtlas.jet, jetAt_none, hOn k hxS]
          exact hval.trans <| (le_max_right 0 B).trans <|
            le_mul_of_one_le_right (le_max_left 0 B) hA
        | some j =>
          rw [FinAtlas.jet, jetAt_some, hD]
          change h k * ‖fderiv ℝ (U k) (Q x) (R (𝒜.idx x) j x)‖ ≤ _
          calc
            _ ≤ h k * (‖fderiv ℝ (U k) (Q x)‖ * ‖R (𝒜.idx x) j x‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (hscale k)
            _ = (h k * ‖fderiv ℝ (U k) (Q x)‖) * ‖R (𝒜.idx x) j x‖ := by rw [mul_assoc]
            _ ≤ _ := mul_le_mul (hder.trans (le_max_right 0 B))
              (hR _ _ _ ⟨hx, 𝒜.idx_mem x⟩) (norm_nonneg _) (le_max_left 0 B)
      calc
        _ ≤ h k * ∑ i, ‖𝒜.jet (v k) (dform (v k)) x i‖ :=
          mul_le_mul_of_nonneg_left (PiLp.norm_le_sum_norm _) (hscale k)
        _ = ∑ i, h k * ‖𝒜.jet (v k) (dform (v k)) x i‖ := Finset.mul_sum ..
        _ ≤ ∑ _ : Option (Fin (d + 1)), max 0 B * A :=
          Finset.sum_le_sum fun i _ => hcomp i
        _ = C₀ := by simp [C₀]
    · have hz : (v k : M → ℂ) =ᶠ[𝓝 x] (fun _ => 0) :=
        mem_of_superset (hcL.isClosed.isOpen_compl.mem_nhds hx) fun y hy =>
          Function.notMem_support.mp (fun h => hy (hvL k (subset_closure h)))
      have hd : dform (n := d + 1) (v k) x = 0 := by
        change mfderiv J Ic (v k : M → ℂ) x = 0
        rw [hz.mfderiv_eq (I := J) (I' := Ic), mfderiv_const]
        rfl
      have hj : 𝒜.jet (v k) (dform (v k)) x = 0 := by
        ext o
        cases o <;> simp [FinAtlas.jet, hz.eq_of_nhds, hd]
      simpa [hj] using hC₀
  refine ⟨(measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal⁻¹) * C₀, fun k => ?_⟩
  let z := traceLiftJets 𝒜 μ Γ (v k)
  have hz : (z : M → Jet (d + 1)) =ᵐ[μ] 𝒜.jet (v k) (dform (v k)) :=
    MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) (v k).2.1)
  have hb : ∀ᵐ x ∂μ, ‖((h k : ℝ) • z : Lp (Jet (d + 1)) 2 μ) x‖ ≤ C₀ := by
    filter_upwards [Lp.coeFn_smul (h k) z, hz] with x hx hy
    rw [hx, Pi.smul_apply, hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hscale k)]
    exact hpoint k x
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hscale k)] using
    Lp.norm_le_of_ae_bound hC₀ hb

end LocalCalderon.GlobalN1
