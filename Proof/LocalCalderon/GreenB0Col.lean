module

public import Proof.LocalCalderon.GreenB0L1
public import Proof.LocalCalderon.GreenB0Row
import Mathlib

/-! B0, step 7: local geometry around a compact `K ⊆ U`, the rows of the kernel, and the column
bound `∫_K |G(x, y)| dx ≤ B` for a.e. `y` near `K` (Fatou from the `L¹` bound). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 Metric
open TauCeti TauCeti.MeasureTheory
open scoped ContDiff Topology ENNReal NNReal

variable {n : ℕ} {L : Op n} {U : Opens (E n)} {R : (E n → ℂ) → E n → ℂ}

theorem factN (hn : 2 ≤ n) : Fact (1 ≤ (n : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ n)⟩

theorem factNN (hn : 2 ≤ n) : Fact (1 ≤ ((n : ℝ≥0) : ℝ≥0∞)) :=
  ⟨by rw [ENNReal.coe_natCast]; exact_mod_cast (by omega : 1 ≤ n)⟩

theorem nr_lt (hn : 2 ≤ n) : (n : ℝ≥0∞) < 2 * ((n : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_natCast]; exact_mod_cast (show n < 2 * n by omega)

theorem integral_norm_moll (k : ℕ) (y : E n) : ∫ z, ‖moll k y z‖ = 1 := by
  have : (fun z => ‖moll k y z‖) = fun z => rhoK n k (z - y) := by
    funext z
    simp only [moll, Complex.norm_real, Real.norm_of_nonneg (rhoK_nonneg k _)]
  rw [this, integral_sub_right_eq_self (fun z => rhoK n k z) y, rhoK_integral]

/-- The local geometry: `K ⊆ V = K_ε`, rows on `closure V`, data region `A = K̄_{3ε}`. -/
structure LocGeom (U : Opens (E n)) (K : Set (E n)) (ε : ℝ) : Prop where
  cpt : IsCompact K
  pos : 0 < ε
  sub : cthickening (4 * ε) K ⊆ U

theorem exists_locGeom {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ε, LocGeom U K ε := by
  obtain ⟨δ, hδ, h⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  exact ⟨δ / 4, hK, by positivity, by rwa [show 4 * (δ / 4) = δ by ring]⟩

namespace LocGeom
variable {K : Set (E n)} {ε : ℝ} (G : LocGeom U K ε)
include G

/-- Data region. -/
def A (_ : LocGeom U K ε) : Set (E n) := cthickening (3 * ε) K
/-- Row region. -/
def V (_ : LocGeom U K ε) : Opens (E n) := ⟨thickening ε K, isOpen_thickening⟩
/-- Region of the transposed equation. -/
def Ω₂ (_ : LocGeom U K ε) : Opens (E n) := ⟨thickening (3 * ε) K, isOpen_thickening⟩
/-- Region of the transposed bound. -/
def V₂ (_ : LocGeom U K ε) : Opens (E n) := ⟨thickening (2 * ε) K, isOpen_thickening⟩

theorem A_cpt : IsCompact G.A := G.cpt.cthickening
theorem A_sub : G.A ⊆ U :=
  (cthickening_mono (by linarith [G.pos]) K).trans G.sub
theorem Ω₂_sub : (G.Ω₂ : Set (E n)) ⊆ G.A := thickening_subset_cthickening _ _
theorem V₂_sub : closure (G.V₂ : Set (E n)) ⊆ G.Ω₂ :=
  (closure_thickening_subset_cthickening _ _).trans
    (cthickening_subset_thickening' (by linarith [G.pos]) (by linarith [G.pos]) _)
theorem V₂_cpt : IsCompact (closure (G.V₂ : Set (E n))) :=
  G.A_cpt.of_isClosed_subset isClosed_closure (G.V₂_sub.trans G.Ω₂_sub)
theorem K_sub_V : K ⊆ G.V := self_subset_thickening G.pos K
theorem V_cl_sub : closure (G.V : Set (E n)) ⊆ U :=
  (closure_thickening_subset_cthickening _ _).trans
    ((cthickening_mono (by linarith [G.pos]) K).trans G.sub)
theorem V_cl_cpt : IsCompact (closure (G.V : Set (E n))) :=
  G.cpt.cthickening.of_isClosed_subset isClosed_closure (closure_thickening_subset_cthickening _ _)
theorem V_sub_intA : (G.V : Set (E n)) ⊆ interior G.A :=
  interior_maximal ((thickening_mono (by linarith [G.pos]) K).trans
    (thickening_subset_cthickening _ _)) isOpen_thickening
theorem K_sub_intA : K ⊆ interior G.A := G.K_sub_V.trans G.V_sub_intA
theorem K_sub_A : K ⊆ G.A := G.K_sub_intA.trans interior_subset
theorem V_sub_intclV : (G.V : Set (E n)) ⊆ interior (closure (G.V : Set (E n))) :=
  interior_maximal subset_closure G.V.isOpen

theorem moll_zero {y : E n} (hy : y ∈ (G.V : Set (E n))) {k : ℕ} (hk : (1 : ℝ) / (k + 1) ≤ ε)
    (z : E n) (hz : z ∉ closure (G.V₂ : Set (E n))) : moll k y z = 0 := by
  apply moll_eq_zero
  by_contra hlt
  push Not at hlt
  apply hz
  apply subset_closure
  obtain ⟨w, hw, hyw⟩ := mem_thickening_iff.mp hy
  refine mem_thickening_iff.mpr ⟨w, hw, ?_⟩
  calc dist z w ≤ dist z y + dist y w := dist_triangle _ _ _
    _ < 2 * ε := by linarith

end LocGeom

/-- Rows of `R` on `closure V`. -/
theorem B0Hyp.rows (hn : 2 ≤ n) (H : B0Hyp L U R) {A : Set (E n)} (hA : IsCompact A)
    (hAU : A ⊆ U) {V : Opens (E n)} (hVc : IsCompact (closure (V : Set (E n))))
    (hVU : closure (V : Set (E n)) ⊆ U) :
    ∃ B, PtBd A (n : ℝ≥0∞) U (closure (V : Set (E n))) (fun f => prep (R (A.indicator f))) B ∧
      ∀ f, MemLp f (n : ℝ≥0∞) (volume.restrict A) →
        R (A.indicator f) =ᵐ[volume.restrict (U : Set (E n))] prep (R (A.indicator f)) := by
  have := factN hn
  have := factNN hn
  have hAm : MeasurableSet A := hA.isClosed.measurableSet
  have hq2 : (2 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
  have hr : (2 : ℝ≥0) ≤ n := by exact_mod_cast hn
  have hS := H.solOp hA hAU
  have hWr : ∀ f : E n → ℂ, MemLp f (n : ℝ≥0∞) (volume.restrict A) →
      ∀ K' ⊆ (U : Set (E n)), IsCompact K' →
        MemLp (A.indicator f) ((n : ℝ≥0) : ℝ≥0∞) (volume.restrict K') := fun f hf K' _ _ => by
    rw [ENNReal.coe_natCast]
    exact ((memLp_indicator_iff_restrict hAm.nullMeasurableSet).2 hf).restrict K'
  obtain ⟨B, hP⟩ := ptBd_of_solOp hn H.adm hA hS hq2 subset_rfl hr (nr_lt hn) hWr V hVc hVU
  exact ⟨B, hP, fun f hf => (reg_ind hn H.adm hA hS hq2 subset_rfl hr (nr_lt hn) hWr hf).2⟩

/-- **Column bound.** -/
theorem B0Hyp.colBound (hn : 2 ≤ n) (H : B0Hyp L U R) {K : Set (E n)} {ε : ℝ}
    (G : LocGeom U K ε) :
    ∃ B' : ℝ, ∀ᵐ y, y ∈ (G.V : Set (E n)) → ∫⁻ x in K, ‖gK R (x, y)‖ₑ ≤ ENNReal.ofReal B' := by
  have := factN hn
  have hKm : MeasurableSet K := G.cpt.isClosed.measurableSet
  have hK := isFiniteMeasure_restrict_compact G.cpt
  obtain ⟨Br, hP, hreg⟩ := H.rows hn G.A_cpt G.A_sub G.V_cl_cpt G.V_cl_sub
  obtain ⟨B', -, hB'⟩ := H.l1_bound hn G.A_cpt G.A_sub G.Ω₂_sub G.V₂_cpt G.V₂_sub G.cpt G.K_sub_A
  set Φ : (E n → ℂ) → E n → ℂ := fun f => prep (R (G.A.indicator f)) with hΦ
  refine ⟨B', ?_⟩
  -- the a.e. convergence, swapped
  set O : Set (P n) := interior (closure (G.V : Set (E n))) ×ˢ univ with hO
  have hOo : IsOpen O := isOpen_interior.prod isOpen_univ
  classical
  set F : ℕ → P n → ℂ := fun k => O.piecewise (Gk Φ k) 0 with hF
  have hFm : ∀ k, StronglyMeasurable (F k) := fun k =>
    ((hP.Gk_continuousOn G.A_cpt U.isOpen G.V_cl_sub k).measurable_piecewise continuousOn_const
      hOo.measurableSet).stronglyMeasurable
  set T : Set (P n) := {p | ∃ c, Tendsto (fun k => F k p) atTop (𝓝 c)} with hT
  have hTm : MeasurableSet T := measurableSet_exists_tendsto fun k => (hFm k).measurable
  have hSm : MeasurableSet {p : P n | p ∈ T ∨ p.2 ∉ (G.V : Set (E n))} :=
    hTm.union (measurable_snd (G.V.isOpen.measurableSet.compl))
  have hFx : ∀ p : P n, p.1 ∈ (G.V : Set (E n)) → ∀ k, F k p = Gk Φ k p := fun p hp k => by
    simp [hF, Set.piecewise, hO, G.V_sub_intclV hp]
  have hleft : ∀ᵐ x ∂(volume.restrict K), ∀ᵐ y,
      (x, y) ∈ T ∨ (x, y).2 ∉ (G.V : Set (E n)) := by
    filter_upwards [ae_restrict_mem hKm] with x hx
    obtain ⟨-, -, -, -, -, htend⟩ :=
      row_rep G.A_cpt (by simp) hP G.V_cl_sub (subset_closure (G.K_sub_V hx))
    filter_upwards [htend] with y hy
    by_cases hyV : y ∈ (G.V : Set (E n))
    · left
      refine ⟨gK R (x, y), ?_⟩
      refine (hy (G.V_sub_intA hyV)).congr fun k => ?_
      exact (hFx (x, y) (G.K_sub_V hx) k).symm
    · right; exact hyV
  have hright := (Measure.ae_ae_comm hSm).1 hleft
  filter_upwards [hright] with y hy hyV
  have hyA : y ∈ interior G.A := G.V_sub_intA hyV
  have htend : ∀ᵐ x ∂(volume.restrict K),
      Tendsto (fun k => Gk Φ k (x, y)) atTop (𝓝 (gK R (x, y))) := by
    filter_upwards [hy, ae_restrict_mem hKm] with x hx hxK
    rcases hx with hx | hx
    · obtain ⟨c, hc⟩ := hx
      have hc' : Tendsto (fun k => Gk Φ k (x, y)) atTop (𝓝 c) :=
        hc.congr fun k => hFx (x, y) (G.K_sub_V hxK) k
      rw [gK_eq_limUnder R hyA]
      exact tendsto_nhds_limUnder ⟨c, hc'⟩
    · exact absurd hyV hx
  -- uniform bound on the mollified columns
  have hk0 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / (k + 1) ≤ ε :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds G.pos)).mono
      fun k hk => hk.le
  have hcol : ∀ᶠ k : ℕ in atTop, ∫⁻ x in K, ‖Gk Φ k (x, y)‖ₑ ≤ ENNReal.ofReal B' := by
    filter_upwards [hk0] with k hk
    have hz := G.moll_zero hyV hk
    have hind : G.A.indicator (moll k y) = moll k y := by
      funext z
      by_cases hzA : z ∈ G.A
      · simp [hzA]
      · rw [indicator_of_notMem hzA, hz z (fun h => hzA (G.Ω₂_sub (G.V₂_sub h)))]
    have hm2 : MemLp (moll k y) 2 volume :=
      (moll_continuous k y).memLp_of_hasCompactSupport (moll_hasCompactSupport k y)
    have hmA : MemLp (moll k y) (n : ℝ≥0∞) (volume.restrict G.A) := moll_memLp k y _ _
    have hR2 : MemLp (R (moll k y)) 2 (volume.restrict K) :=
      H.memLp_R G.A_cpt G.A_sub hm2
        (fun z hz' => hz z (fun h => hz' (G.Ω₂_sub (G.V₂_sub h)))) G.cpt
        (G.K_sub_A.trans G.A_sub)
    have hRi : Integrable (R (moll k y)) (volume.restrict K) := hR2.integrable one_le_two
    have he : ∀ᵐ x ∂(volume.restrict K), Gk Φ k (x, y) = R (moll k y) x := by
      have := ae_restrict_of_ae_restrict_of_subset (G.K_sub_A.trans G.A_sub) (hreg _ hmA)
      filter_upwards [this] with x hx
      simp only [Gk, hΦ]
      rw [← hx, hind]
    rw [lintegral_congr_ae (he.mono fun x hx => by rw [hx]),
      ← ofReal_integral_norm_eq_lintegral_eNorm hRi]
    refine ENNReal.ofReal_le_ofReal ((hB' _ hm2 (fun z hz' => hz z hz')).trans ?_)
    rw [integral_norm_moll, mul_one]
  -- Fatou
  have hmeas : ∀ k, AEMeasurable (fun x => ‖Gk Φ k (x, y)‖ₑ) (volume.restrict K) := fun k =>
    ((hP.cont _ (moll_memLp k y _ _)).mono (G.K_sub_A.trans G.A_sub)).aestronglyMeasurable
      hKm |>.eNorm
  calc ∫⁻ x in K, ‖gK R (x, y)‖ₑ
      = ∫⁻ x in K, liminf (fun k => ‖Gk Φ k (x, y)‖ₑ) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [htend] with x hx
        exact ((continuous_eNorm.tendsto _).comp hx).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ x in K, ‖Gk Φ k (x, y)‖ₑ) atTop := lintegral_liminf_le' hmeas
    _ ≤ ENNReal.ofReal B' := liminf_le_of_frequently_le' hcol.frequently

end LocalCalderon.Thm21.GK0
