module

public import Proof.LocalCalderon.GreenB0Reg
import Mathlib

/-! B0, step 2: the pointwise bound `|S f(x)| ≤ B ‖f‖_{L^q(A)}` by the closed graph theorem.

`S` is an abstract `L²_loc`-bounded solution operator for `M` on `Ω` with data supported in a
compact `A ⊆ Ω`.  On an open `W ⊆ Ω` where the data are locally `Lʳ` (`n < 2r`), the precise
representatives of the solutions are continuous; the map from `L^q(A)` to continuous functions
on a compact `closure V ⊆ W` has closed graph, hence is bounded. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 Metric
open TauCeti TauCeti.MeasureTheory
open scoped ContDiff Topology ENNReal NNReal

variable {n : ℕ}

/-- Admissible data: `L²` and vanishing off `A`. -/
def AdmD (A : Set (E n)) (f : E n → ℂ) : Prop := MemLp f 2 volume ∧ ∀ y, y ∉ A → f y = 0

/-- An abstract solution operator with data supported in `A`. -/
structure SolOp (M : Op n) (Ω : Opens (E n)) (A : Set (E n)) (S : (E n → ℂ) → E n → ℂ) :
    Prop where
  lin : ∀ f₁ f₂, AdmD A f₁ → AdmD A f₂ → ∀ c : ℂ,
    S (f₁ + c • f₂) =ᵐ[volume.restrict (Ω : Set (E n))] S f₁ + c • S f₂
  congr : ∀ f₁ f₂, AdmD A f₁ → AdmD A f₂ → f₁ =ᵐ[volume] f₂ →
    S f₁ =ᵐ[volume.restrict (Ω : Set (E n))] S f₂
  bd : ∀ K ⊆ (Ω : Set (E n)), IsCompact K → ∃ C : ℝ, ∀ f, AdmD A f →
    eLpNorm (S f) 2 (volume.restrict K) ≤ ENNReal.ofReal C * eLpNorm f 2 volume
  sol : ∀ f, AdmD A f → VeryWeakSol M Ω (S f) f

theorem isFiniteMeasure_restrict_compact {K : Set (E n)} (hK : IsCompact K) :
    IsFiniteMeasure (volume.restrict K) :=
  isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne

theorem admD_indicator {A : Set (E n)} (hA : IsCompact A) {q : ℝ≥0∞} (hq2 : 2 ≤ q)
    {f : E n → ℂ} (hf : MemLp f q (volume.restrict A)) : AdmD A (A.indicator f) := by
  have := isFiniteMeasure_restrict_compact hA
  refine ⟨?_, fun y hy => indicator_of_notMem hy f⟩
  rw [memLp_indicator_iff_restrict hA.isClosed.measurableSet.nullMeasurableSet]
  exact hf.mono_exponent hq2

theorem indicator_add_smul (A : Set (E n)) (f₁ f₂ : E n → ℂ) (c : ℂ) :
    A.indicator (f₁ + c • f₂) = A.indicator f₁ + c • A.indicator f₂ := by
  funext x; by_cases hx : x ∈ A <;> simp [hx]

theorem indicator_ae_congr {A : Set (E n)} (hA : MeasurableSet A) {f₁ f₂ : E n → ℂ}
    (h : f₁ =ᵐ[volume.restrict A] f₂) : A.indicator f₁ =ᵐ[volume] A.indicator f₂ := by
  filter_upwards [(ae_restrict_iff' hA).mp h] with x hx
  by_cases hxA : x ∈ A
  · simp [hxA, hx hxA]
  · simp [hxA]

section
variable (hn : 2 ≤ n) {M : Op n} {Ω : Opens (E n)} (hM : M.Admissible Ω) {A : Set (E n)}
  (hA : IsCompact A) {S : (E n → ℂ) → E n → ℂ} (hS : SolOp M Ω A S)
  {q : ℝ≥0∞} (hq2 : 2 ≤ q) {W : Opens (E n)} (hWΩ : (W : Set (E n)) ⊆ Ω)
  {r : ℝ≥0} [Fact (1 ≤ (r : ℝ≥0∞))] (hr : 2 ≤ r) (hnr : (n : ℝ≥0∞) < 2 * r)
  (hWr : ∀ f : E n → ℂ, MemLp f q (volume.restrict A) → ∀ K ⊆ (W : Set (E n)), IsCompact K →
    MemLp (A.indicator f) r (volume.restrict K))
include hn hM hA hS hq2 hWΩ hr hnr hWr

theorem reg_ind {f : E n → ℂ} (hf : MemLp f q (volume.restrict A)) :
    ContinuousOn (prep (S (A.indicator f))) W ∧
      S (A.indicator f) =ᵐ[volume.restrict (W : Set (E n))] prep (S (A.indicator f)) := by
  have hadm := admD_indicator hA hq2 hf
  exact prep_continuousOn hn hM (hS.sol _ hadm) (fun K _ _ => hadm.1.restrict K) hWΩ hr hnr
    (hWr f hf)

theorem prep_lin {f₁ f₂ : E n → ℂ} (h₁ : MemLp f₁ q (volume.restrict A))
    (h₂ : MemLp f₂ q (volume.restrict A)) (c : ℂ) {x : E n} (hx : x ∈ W) :
    prep (S (A.indicator (f₁ + c • f₂))) x =
      prep (S (A.indicator f₁)) x + c * prep (S (A.indicator f₂)) x := by
  have r₁ := reg_ind hn hM hA hS hq2 hWΩ hr hnr hWr h₁
  have r₂ := reg_ind hn hM hA hS hq2 hWΩ hr hnr hWr h₂
  have a₁ := admD_indicator hA hq2 h₁
  have a₂ := admD_indicator hA hq2 h₂
  have hl := hS.lin _ _ a₁ a₂ c
  rw [← indicator_add_smul] at hl
  have hae : S (A.indicator (f₁ + c • f₂)) =ᵐ[volume.restrict (W : Set (E n))]
      fun z => prep (S (A.indicator f₁)) z + c * prep (S (A.indicator f₂)) z := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWΩ hl, r₁.2, r₂.2] with z h1 h2 h3
    rw [h1]; simp [h2, h3]
  have hsol := hS.sol _ (admD_indicator hA hq2 (h₁.add (h₂.const_smul c)))
  have hli := l2Loc_locallyIntegrableOn W.isOpen (l2Loc_mono hsol.1 hWΩ)
  exact eqOn_preciseRepresentative_of_continuousOn W.isOpen hli hae
    (r₁.1.add (continuousOn_const.mul r₂.1)) hx

end

theorem prep_congr {M : Op n} {Ω : Opens (E n)} {A : Set (E n)} (hA : IsCompact A)
    {S : (E n → ℂ) → E n → ℂ} (hS : SolOp M Ω A S) {q : ℝ≥0∞} (hq2 : 2 ≤ q)
    {f₁ f₂ : E n → ℂ} (h₁ : MemLp f₁ q (volume.restrict A))
    (h₂ : MemLp f₂ q (volume.restrict A)) (h : f₁ =ᵐ[volume.restrict A] f₂)
    {x : E n} (hx : x ∈ Ω) :
    prep (S (A.indicator f₁)) x = prep (S (A.indicator f₂)) x :=
  preciseRepresentative_congr_ae_nhds (Ω.isOpen.mem_nhds hx)
    (hS.congr _ _ (admD_indicator hA hq2 h₁) (admD_indicator hA hq2 h₂)
      (indicator_ae_congr hA.isClosed.measurableSet h))

/-- **Pointwise bound by the closed graph theorem.** -/
theorem supBound (hn : 2 ≤ n) {M : Op n} {Ω : Opens (E n)} (hM : M.Admissible Ω)
    {A : Set (E n)} (hA : IsCompact A) {S : (E n → ℂ) → E n → ℂ}
    (hS : SolOp M Ω A S) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq2 : 2 ≤ q) {W : Opens (E n)}
    (hWΩ : (W : Set (E n)) ⊆ Ω) {r : ℝ≥0} [Fact (1 ≤ (r : ℝ≥0∞))] (hr : 2 ≤ r)
    (hnr : (n : ℝ≥0∞) < 2 * r)
    (hWr : ∀ f : E n → ℂ, MemLp f q (volume.restrict A) → ∀ K ⊆ (W : Set (E n)), IsCompact K →
      MemLp (A.indicator f) r (volume.restrict K))
    (V : Opens (E n)) (hVc : IsCompact (closure (V : Set (E n))))
    (hVW : closure (V : Set (E n)) ⊆ W) :
    ∃ B : ℝ, ∀ f, MemLp f q (volume.restrict A) → ∀ x ∈ closure (V : Set (E n)),
      ‖prep (S (A.indicator f)) x‖ ≤ B * (eLpNorm f q (volume.restrict A)).toReal := by
  have : CompactSpace (closure (V : Set (E n))) := isCompact_iff_compactSpace.mp hVc
  have hAm : MeasurableSet A := hA.isClosed.measurableSet
  have hfinA := isFiniteMeasure_restrict_compact hA
  set Vc := closure (V : Set (E n)) with hVcdef
  have hVcΩ : Vc ⊆ Ω := hVW.trans hWΩ
  have hreg := fun {f} (hf : MemLp f q (volume.restrict A)) =>
    reg_ind hn hM hA hS hq2 hWΩ hr hnr hWr hf
  -- the linear map
  let F : Lp ℂ q (volume.restrict A) → C(Vc, ℂ) := fun g =>
    ⟨Vc.domRestrict (prep (S (A.indicator (g : E n → ℂ)))),
      ((hreg (Lp.memLp g)).1.mono hVW).domRestrict⟩
  have hFapp : ∀ g (x : Vc), F g x = prep (S (A.indicator (g : E n → ℂ))) x := fun _ _ => rfl
  have hadd : ∀ g₁ g₂, F (g₁ + g₂) = F g₁ + F g₂ := by
    intro g₁ g₂
    ext x
    rw [ContinuousMap.add_apply, hFapp, hFapp, hFapp]
    have h1 : (⇑(g₁ + g₂) : E n → ℂ) =ᵐ[volume.restrict A] ⇑g₁ + (1 : ℂ) • ⇑g₂ := by
      filter_upwards [Lp.coeFn_add g₁ g₂] with z hz
      rw [hz]; simp
    rw [prep_congr hA hS hq2 (Lp.memLp _) ((Lp.memLp g₁).add ((Lp.memLp g₂).const_smul 1)) h1
      (hVcΩ x.2), prep_lin hn hM hA hS hq2 hWΩ hr hnr hWr (Lp.memLp g₁) (Lp.memLp g₂) 1
      (hVW x.2), one_mul]
  have hsmul : ∀ (c : ℂ) g, F (c • g) = c • F g := by
    intro c g
    ext x
    rw [ContinuousMap.smul_apply, hFapp, hFapp, smul_eq_mul]
    have h0 : (0 : E n → ℂ) + c • ⇑g = c • ⇑g := zero_add _
    have h1 : (⇑(c • g) : E n → ℂ) =ᵐ[volume.restrict A] (0 : E n → ℂ) + c • ⇑g := by
      filter_upwards [Lp.coeFn_smul c g] with z hz
      rw [hz]; simp
    have hz0 : MemLp (0 : E n → ℂ) q (volume.restrict A) := MemLp.zero
    rw [prep_congr hA hS hq2 (Lp.memLp _) (hz0.add ((Lp.memLp g).const_smul c)) h1 (hVcΩ x.2),
      prep_lin hn hM hA hS hq2 hWΩ hr hnr hWr hz0 (Lp.memLp g) c (hVW x.2)]
    have h00 : prep (S (A.indicator (0 : E n → ℂ))) x = 0 := by
      have := prep_lin hn hM hA hS hq2 hWΩ hr hnr hWr hz0 hz0 1 (hVW x.2)
      simp only [smul_zero, add_zero, one_mul] at this
      linear_combination -this
    rw [h00, zero_add]
  let T : Lp ℂ q (volume.restrict A) →ₗ[ℂ] C(Vc, ℂ) :=
    { toFun := F, map_add' := hadd, map_smul' := hsmul }
  -- closed graph
  have hclosed : ∀ (u : ℕ → Lp ℂ q (volume.restrict A)) (g y), Tendsto u atTop (𝓝 g) →
      Tendsto (T ∘ u) atTop (𝓝 y) → y = T g := by
    intro u g y hu hy
    classical
    obtain ⟨C, hC⟩ := hS.bd Vc hVcΩ hVc
    have hfinV := isFiniteMeasure_restrict_compact hVc
    -- `L²(Vc)` convergence of the solutions
    set s : ℕ → E n → ℂ := fun k => S (A.indicator (u k : E n → ℂ))
    set s0 : E n → ℂ := S (A.indicator (g : E n → ℂ))
    have hdiff : ∀ k, eLpNorm (s k - s0) 2 (volume.restrict Vc) ≤
        ENNReal.ofReal C * (eLpNorm ((⇑(u k) : E n → ℂ) - ⇑g) q (volume.restrict A) *
          volume.restrict A univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal)) := by
      intro k
      have a1 := admD_indicator hA hq2 (Lp.memLp (u k))
      have a2 := admD_indicator hA hq2 (Lp.memLp g)
      have hl := hS.lin _ _ a1 a2 (-1)
      have hm : MemLp (⇑(u k) + (-1 : ℂ) • ⇑g) q (volume.restrict A) :=
        (Lp.memLp _).add ((Lp.memLp g).const_smul _)
      have a3 := admD_indicator hA hq2 hm
      have e1 : s k - s0 =ᵐ[volume.restrict Vc] S (A.indicator (⇑(u k) + (-1 : ℂ) • ⇑g)) := by
        rw [indicator_add_smul]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hVcΩ hl] with z hz
        rw [hz]; simp [s, s0, sub_eq_add_neg]
      rw [eLpNorm_congr_ae e1]
      refine (hC _ a3).trans ?_
      gcongr
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hAm.nullMeasurableSet]
      have e2 : (⇑(u k) + (-1 : ℂ) • ⇑g : E n → ℂ) = ⇑(u k) - ⇑g := by
        funext z; simp [sub_eq_add_neg]
      rw [e2]
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq2
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
    have hlim : Tendsto (fun k => eLpNorm (s k - s0) 2 (volume.restrict Vc)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k => eLpNorm ((⇑(u k) : E n → ℂ) - ⇑g) q (volume.restrict A))
          atTop (𝓝 0) := by
        have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (f := u) (f_lim := g)).mp hu
        exact this
      have hmeas : volume.restrict A univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal) ≠ ⊤ := by
        apply ENNReal.rpow_ne_top_of_nonneg
        · have hq' : (2 : ℝ≥0∞).toReal ≤ q.toReal ∨ q = ⊤ := by
            rcases eq_or_ne q ⊤ with h | h
            · exact Or.inr h
            · exact Or.inl (ENNReal.toReal_mono h hq2)
          rcases hq' with h | h
          · have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
            rw [sub_nonneg]
            exact one_div_le_one_div_of_le h2 h
          · subst h; simp
        · exact measure_ne_top _ _
      have h1 : Tendsto (fun k => ENNReal.ofReal C *
          (eLpNorm ((⇑(u k) : E n → ℂ) - ⇑g) q (volume.restrict A) *
            volume.restrict A univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal))) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h0 (Or.inr hmeas))
          (a := ENNReal.ofReal C) (Or.inr ENNReal.ofReal_ne_top)
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
        hdiff
    obtain ⟨ns, hnsm, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim)
      |>.exists_seq_tendsto_ae
    -- pointwise convergence of the continuous representatives
    have hpt : ∀ x : Vc, Tendsto (fun k => prep (s k) x) atTop (𝓝 (y x)) := by
      intro x
      exact ((continuous_eval_const x).tendsto y).comp hy
    let ŷ : E n → ℂ := fun x => if h : x ∈ Vc then y ⟨x, h⟩ else 0
    have hŷ : ContinuousOn ŷ Vc := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Vc.domRestrict ŷ = y := by
        funext x; simp [ŷ, x.2]
      rw [this]; exact y.continuous
    have hrep : ∀ k, s k =ᵐ[volume.restrict Vc] prep (s k) := fun k =>
      ae_restrict_of_ae_restrict_of_subset hVW (hreg (Lp.memLp (u k))).2
    have hrep0 : s0 =ᵐ[volume.restrict Vc] prep s0 :=
      ae_restrict_of_ae_restrict_of_subset hVW (hreg (Lp.memLp g)).2
    have hae : prep s0 =ᵐ[volume.restrict (V : Set (E n))] ŷ := by
      have h' : prep s0 =ᵐ[volume.restrict Vc] ŷ := by
        filter_upwards [hns, ae_all_iff.mpr hrep, hrep0, ae_restrict_mem
          (measurableSet_closure)] with z h1 h2 h3 hz
        have e : (fun i => s (ns i) z) = fun i => prep (s (ns i)) z := by
          funext i; exact h2 (ns i)
        rw [e, h3] at h1
        have h4 := (hpt ⟨z, hz⟩).comp hnsm.tendsto_atTop
        have := tendsto_nhds_unique h1 h4
        simp only [ŷ, hz, dite_true]; exact this
      exact ae_restrict_of_ae_restrict_of_subset subset_closure h'
    have heqV : EqOn (prep s0) ŷ V :=
      Measure.eqOn_open_of_ae_eq hae V.isOpen
        (((hreg (Lp.memLp g)).1.mono hVW).mono subset_closure) (hŷ.mono subset_closure)
    have heq : EqOn (prep s0) ŷ Vc :=
      heqV.of_subset_closure ((hreg (Lp.memLp g)).1.mono hVW) hŷ subset_closure subset_rfl
    ext x
    have := heq x.2
    simp only [ŷ, x.2, dite_true] at this
    rw [← this]; rfl
  let Tc : Lp ℂ q (volume.restrict A) →L[ℂ] C(Vc, ℂ) := ContinuousLinearMap.ofSeqClosedGraph hclosed
  refine ⟨‖Tc‖, fun f hf x hx => ?_⟩
  set g := hf.toLp f
  have hg : (g : E n → ℂ) =ᵐ[volume.restrict A] f := hf.coeFn_toLp
  rw [← prep_congr hA hS hq2 (Lp.memLp g) hf hg (hVcΩ hx)]
  have h1 : ‖Tc g ⟨x, hx⟩‖ ≤ ‖Tc g‖ := ContinuousMap.norm_coe_le_norm _ _
  have h2 : ‖Tc g‖ ≤ ‖Tc‖ * ‖g‖ := Tc.le_opNorm g
  have h3 : ‖g‖ = (eLpNorm f q (volume.restrict A)).toReal := by
    rw [Lp.norm_toLp]
  rw [← h3]
  exact h1.trans h2

end LocalCalderon.Thm21.GK0
