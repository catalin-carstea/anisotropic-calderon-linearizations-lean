module

public import Proof.LocalCalderon.GlobalG7Step
public import Proof.LocalCalderon.GlobalG6CoreC
public import Proof.LocalCalderon.TransportMult
public import TauCeti.Analysis.Sobolev.Wkp.SmoothClosure
import Mathlib
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-! **G7, Euclidean core.** A complex weak solution of
`-∂ᵢ(aᵢⱼ ∂ⱼ U) = f + Σⱼ βⱼ ∂ⱼU + c U` on a relatively open subset `T` of the closed half-space,
with smooth real positive-definite principal coefficients, smooth complex lower-order coefficients
and forcing, and zero face trace, agrees almost everywhere near every point of `T` with a function
smooth up to the face. The proof bootstraps the flat-boundary step on shrinking half-balls and
concludes with smoothness up to the closure from all Sobolev orders. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G7
open Set MeasureTheory Filter TopologicalSpace _root_.Metric LocalCalderon.G6
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

local notation "J" => 𝓡∂ n

/-- Smooth ambient extension of a matrix field smooth on `O ∩ range J`, agreeing with it on a
compact subset of `O` intersected with the half-space. -/
theorem exists_ext_coeff {O : Set (E n)} (hO : IsOpen O) {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => a y i j) (O ∩ range J)) {K : Set (E n)}
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ b : E n → Matrix (Fin n) (Fin n) ℝ, (∀ i j, ContDiff ℝ ∞ (fun y => b y i j)) ∧
      EqOn b a (K ∩ range J) := by
  obtain ⟨ζ, hζ, hζ1, hζc, hζO, -⟩ :=
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E n) hK hO hKO
  have hζ' : ContDiff ℝ ∞ ζ := contMDiff_iff_contDiff.mp hζ
  have hT : RelOpen (O ∩ range J) := ⟨O, hO, rfl⟩
  have hs : tsupport ζ ∩ range J ⊆ O ∩ range J := fun y hy => ⟨hζO hy.1, hy.2⟩
  choose Ψ hΨ _ _ hΨe using fun i j => exists_test_mul hT (ha i j) hζ' hζc hs
  refine ⟨fun y i j => Ψ i j y, hΨ, fun y hy => ?_⟩
  ext i j
  show Ψ i j y = a y i j
  have h1 := hΨe i j hy.2
  have h2 := hζ1.self_of_nhdsSet y hy.1
  simp only at h1
  rw [h2, one_mul] at h1
  exact h1

theorem mem_closure_half {y₀ y : E n} {ρ : ℝ} (hy : y ∈ ball y₀ ρ) (hy0 : 0 ≤ y 0) :
    y ∈ closure ((half y₀ ρ : Opens (E n)) : Set (E n)) := by
  have hcont : Continuous fun t : ℝ => y + t • (axis (0 : Fin n) : E n) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => y + t • (axis (0 : Fin n) : E n)) (𝓝[>] 0) (𝓝 y) := by
    have := hcont.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [ht.eventually (isOpen_ball.mem_nhds hy), self_mem_nhdsWithin] with t h1 h2
  refine ⟨h1, ?_⟩
  have h0 : (axis (0 : Fin n) : E n) 0 = 1 := by simp [axis]
  change 0 < (y + t • (axis (0 : Fin n) : E n)) 0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, mul_one]
  have : (0 : ℝ) < t := h2
  linarith

theorem convex_half (y₀ : E n) (ρ : ℝ) : Convex ℝ ((half y₀ ρ : Opens (E n)) : Set (E n)) := by
  refine (convex_ball y₀ ρ).inter ?_
  exact (convex_Ioi (0 : ℝ)).linear_preimage
    ((EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ) : E n →ₗ[ℝ] ℝ)

/-- First-order Sobolev membership of a real function with weak partials. -/
theorem wk_one {O : Set (E n)} (hO : IsOpen O) {u : E n → ℝ} {d : Fin n → E n → ℝ}
    (hu : LocalL2 (O ∩ range J) u) (hd : ∀ i, WeakPartial (O ∩ range J) i u (d i))
    {y₀ : E n} {ρ : ℝ} (hρO : closedBall y₀ ρ ⊆ O) : WK (half y₀ ρ) 1 u := by
  have hK : closedBall y₀ ρ ∩ hs n ⊆ O ∩ range J := by
    rw [← hs_eq_range_J]; exact inter_subset_inter_left _ hρO
  have hKc : IsCompact (closedBall y₀ ρ ∩ hs n) := (isCompact_closedBall _ _).inter_right isClosed_hs
  have hsub := half_subset_closedBall_inter_hs y₀ ρ
  have hm : ∀ {f : E n → ℝ}, LocalL2 (O ∩ range J) f →
      MemLp f 2 (volume.restrict ((half y₀ ρ : Opens (E n)) : Set (E n))) :=
    fun hf => (hf _ hK hKc).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hint : half y₀ ρ ≤ ⟨interior (O ∩ range J), isOpen_interior⟩ := by
    intro x hx
    change x ∈ interior (O ∩ range J)
    rw [interior_inter_range hO]
    exact ⟨hρO (ball_subset_closedBall hx.1), hx.2⟩
  obtain ⟨v, hv, -⟩ := exists_w1p_of_partials (Ω := half y₀ ρ) (hm hu) (fun i => hm (hd i).1)
    (fun i => (hd i).2.mono hint)
  refine ⟨(v : TauCeti.Wkp (volume : Measure (E n)) (half y₀ ρ) 2 1),
    EventuallyEq.trans (Eventually.of_forall fun x => ?_) hv⟩
  exact congrFun (congrArg (fun z : Lp ℝ 2 (volume.restrict ((half y₀ ρ : Opens (E n)) : Set (E n))) =>
    (z : E n → ℝ))
    (TauCeti.Wkp.value_one (v : TauCeti.Wkp (volume : Measure (E n)) (half y₀ ρ) 2 1))) x

/-- **Euclidean core of G7.** -/
theorem core_smooth {O : Set (E n)} (hO : IsOpen O) {U : E n → ℂ} {D : Fin n → E n → ℂ}
    (hu : LocalL2 (O ∩ range J) U) (hd : ∀ i, WeakPartial (O ∩ range J) i U (D i))
    (hb : ByParts (O ∩ range J) 0 U (D 0)) {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => a y i j) (O ∩ range J))
    (hpos : ∀ y ∈ O ∩ range J, (a y).PosDef)
    {f c : E n → ℂ} {β : Fin n → E n → ℂ} (hf : ContDiffOn ℝ ∞ f (O ∩ range J))
    (hβ : ∀ j, ContDiffOn ℝ ∞ (β j) (O ∩ range J)) (hc : ContDiffOn ℝ ∞ c (O ∩ range J))
    (heq : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O ∩ {y | 0 < y 0} →
      ∫ y, ∑ i, ∑ j, ((a y i j : ℝ) : ℂ) * ((fderiv ℝ φ y (axis i) : ℝ) * D j y) =
        ∫ y, (f y + ∑ j, β j y * D j y + c y * U y) * (φ y : ℂ))
    {y₀ : E n} (hy₀ : y₀ ∈ O ∩ range J) :
    ∃ r : ℝ, 0 < r ∧ ball y₀ r ⊆ O ∧ ∃ w : E n → ℂ,
      ContDiffOn ℝ ∞ w (ball y₀ r ∩ range J) ∧
      U =ᵐ[volume.restrict (ball y₀ r ∩ range J)] w := by
  have hT : RelOpen (O ∩ range J) := ⟨O, hO, rfl⟩
  obtain ⟨R2, hR2, hR2O⟩ := Metric.isOpen_iff.1 hO y₀ hy₀.1
  set R := R2 / 2 with hRdef
  have hR : 0 < R := by positivity
  have hRO : closedBall y₀ R ⊆ O := (closedBall_subset_ball (by linarith)).trans hR2O
  obtain ⟨b, hbs, hba⟩ := exists_ext_coeff hO ha (isCompact_closedBall y₀ R) hRO
  set r : ℕ → ℝ := fun k => R / 2 + R / (4 * ((k : ℝ) + 1)) with hr
  have hr_pos : ∀ k, 0 < r k := fun k => by positivity
  have hr_gt : ∀ k, R / 2 < r k := fun k => by
    have : 0 < R / (4 * ((k : ℝ) + 1)) := by positivity
    simp only [hr]; linarith
  have hr_le : ∀ k, r k ≤ R := fun k => by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := k.cast_nonneg (α := ℝ); linarith
    have : R / (4 * ((k : ℝ) + 1)) ≤ R / 4 :=
      div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith)
    simp only [hr]; linarith
  have hr_lt : ∀ k, r (k + 1) < r k := fun k => by
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have : R / (4 * (((k + 1 : ℕ) : ℝ) + 1)) < R / (4 * ((k : ℝ) + 1)) := by
      apply div_lt_div_of_pos_left hR (by positivity)
      push_cast; linarith
    simp only [hr]; linarith
  have hrO : ∀ k, closedBall y₀ (r k) ⊆ O := fun k => (closedBall_subset_closedBall (hr_le k)).trans hRO
  have hKT : ∀ k, closedBall y₀ (r k) ∩ hs n ⊆ O ∩ range J := fun k => by
    rw [← hs_eq_range_J]; exact inter_subset_inter_left _ (hrO k)
  have hKu : ∀ k, UniqueDiffOn ℝ (closedBall y₀ (r k) ∩ hs n) := fun k =>
    uniqueDiffOn_closedBall_inter_hs (by rw [hs_eq_range_J]; exact hy₀.2) (hr_pos k)
  have hint : ∀ k, half y₀ (r k) ≤ ⟨interior (O ∩ range J), isOpen_interior⟩ := fun k x hx => by
    change x ∈ interior (O ∩ range J)
    rw [interior_inter_range hO]
    exact ⟨hrO k (ball_subset_closedBall hx.1), hx.2⟩
  set G : E n → ℂ := fun y => f y + ∑ j, β j y * D j y + c y * U y with hGdef
  have hGL : LocalL2 (O ∩ range J) G := by
    refine ((localL2_of_continuousOn hf.continuousOn).add (LocalL2.sum _ fun j _ => ?_)).add ?_
    · have := LocalL2.smul_continuousOn (hβ j).continuousOn (hd j).1
      simpa [smul_eq_mul] using this
    · have := LocalL2.smul_continuousOn hc.continuousOn hu
      simpa [smul_eq_mul] using this
  -- the real equations with the extended coefficients
  have heqL : ∀ k, ∀ L : ℂ →L[ℝ] ℝ, ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball y₀ (r k) ∩ {y | 0 < y 0} →
      ∫ y, ∑ i, ∑ j, b y i j * (fderiv ℝ φ y (axis i) * L (D j y)) = ∫ y, L (G y) * φ y := by
    intro k L φ hφ hφc hφs
    have hs' : tsupport φ ⊆ O ∩ {y | 0 < y 0} := fun y hy =>
      ⟨hrO k (ball_subset_closedBall (hφs hy).1), (hφs hy).2⟩
    rw [← heq_clm (fun i => (hd i).1) (fun i j => (ha i j).continuousOn) hGL hφ hφc hs'
      (heq φ hφ hφc hs') L]
    congr 1
    funext y
    by_cases hy : y ∈ tsupport φ
    · have hyK : y ∈ closedBall y₀ R ∩ range J :=
        ⟨closedBall_subset_closedBall (hr_le k) (ball_subset_closedBall (hφs hy).1),
          mem_range_iff.2 (le_of_lt (hφs hy).2)⟩
      rw [hba hyK]
    · simp [fderiv_of_notMem_tsupport ℝ hy]
  have hposb : ∀ k, ∀ y ∈ closedBall y₀ (r k) ∩ range J, (b y).PosDef := fun k y hy => by
    have hyK : y ∈ closedBall y₀ R ∩ range J :=
      ⟨closedBall_subset_closedBall (hr_le k) hy.1, hy.2⟩
    rw [hba hyK]
    exact hpos y ⟨hRO hyK.1, hy.2⟩
  have hreal : ∀ k, ∀ L : ℂ →L[ℝ] ℝ, WK (half y₀ (r k)) k (fun y => L (G y)) →
      WK (half y₀ (r (k + 1))) (k + 2) (fun y => L (U y)) := fun k L hGk =>
    step_real hO (localL2_clm hu L) (fun i => weakPartial_clm (hd i) L)
      (byParts_clm hT hu (hd 0).1 hb L) hbs hy₀.2 (hr_pos (k + 1)) (hr_lt k) (hrO k) (hposb k)
      hGk (heqL k L)
  -- the bootstrap
  have P0 : CK (half y₀ (r 0)) 1 U :=
    ⟨wk_one hO (localL2_clm hu Complex.reCLM) (fun i => weakPartial_clm (hd i) Complex.reCLM)
      (hrO 0),
     wk_one hO (localL2_clm hu Complex.imCLM) (fun i => weakPartial_clm (hd i) Complex.imCLM)
      (hrO 0)⟩
  have Pstep : ∀ k, CK (half y₀ (r k)) (k + 1) U → CK (half y₀ (r (k + 1))) (k + 2) U := by
    intro k hk
    have hcl := isCompact_closure_half (n := n) y₀ (r k)
    have hclK := closure_half_subset (n := n) y₀ (r k)
    have hD : ∀ j, CK (half y₀ (r k)) k (D j) := fun j => hk.deriv ((hd j).2.mono (hint k))
    have hUk : CK (half y₀ (r k)) k U := hk.mono_order (Nat.le_succ k)
    have hG : CK (half y₀ (r k)) k G := by
      have h1 : CK (half y₀ (r k)) k f :=
        CK.of_contDiffOn_closure hcl ((hf.mono (hKT k)).mono hclK)
      have h2 : CK (half y₀ (r k)) k (fun y => ∑ j, β j y * D j y) :=
        CK.sum _ fun j _ => (hD j).mul_left (hKu k) hcl hclK ((hβ j).mono (hKT k))
      have h3 : CK (half y₀ (r k)) k (fun y => c y * U y) :=
        hUk.mul_left (hKu k) hcl hclK (hc.mono (hKT k))
      exact (h1.add h2).add h3
    exact ⟨by simpa using hreal k Complex.reCLM (by simpa using hG.1),
      by simpa using hreal k Complex.imCLM (by simpa using hG.2)⟩
  have P : ∀ k, CK (half y₀ (r k)) (k + 1) U := by
    intro k
    induction k with
    | zero => exact P0
    | succ k ih => exact Pstep k ih
  have Pall : ∀ m, CK (half y₀ (R / 2)) m U := fun m =>
    ((P m).mono_order (Nat.le_succ m)).restrict (half_mono (hr_gt m).le)
  obtain ⟨g1, hg1, hU1⟩ := (convex_half y₀ (R / 2)).exists_contDiffOn_closure_ae_eq_of_forall_wkp
    (fun m => (Pall m).1)
  obtain ⟨g2, hg2, hU2⟩ := (convex_half y₀ (R / 2)).exists_contDiffOn_closure_ae_eq_of_forall_wkp
    (fun m => (Pall m).2)
  have hsubcl : ball y₀ (R / 2) ∩ range J ⊆ closure ((half y₀ (R / 2) : Opens (E n)) : Set (E n)) :=
    fun y hy => mem_closure_half hy.1 (mem_range_iff.1 hy.2)
  refine ⟨R / 2, by positivity, fun y hy => hRO (ball_subset_closedBall
    (ball_subset_ball (by linarith) hy)), fun y => (g1 y : ℂ) + (g2 y : ℂ) * Complex.I,
    ?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun y => (g1 y : ℂ)) (ball y₀ (R / 2) ∩ range J) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hg1.mono hsubcl)
    have h2 : ContDiffOn ℝ ∞ (fun y => (g2 y : ℂ)) (ball y₀ (R / 2) ∩ range J) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hg2.mono hsubcl)
    exact h1.add (h2.mul contDiffOn_const)
  · rw [Measure.restrict_congr_set (face_null_sets y₀ (R / 2))]
    change U =ᵐ[volume.restrict ((half y₀ (R / 2) : Opens (E n)) : Set (E n))] _
    filter_upwards [hU1, hU2] with y h1 h2
    apply Complex.ext <;> simp [h1, h2]

end LocalCalderon.G7
