module

public import Proof.LocalCalderon.CollarD1CoreFields
import Mathlib
import Proof.LocalCalderon.CollarD1CoreGeom

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom.Construct
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal Pointwise

variable {n : ℕ}

private theorem smul_bc_subset_bo (vert : Fin n) {R T c : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hc : 0 < c) (hc₁ : c < 1) : c • bc vert R T ⊆ bo vert R T := by
  rintro _ ⟨y, hy, rfl⟩
  have hv : (c • y) vert = c * y vert := by simp
  change ‖collarTangential vert (c • y)‖ < R ∧ |(c • y) vert| < T
  have he : collarTangential vert (c • y) = c • collarTangential vert y := by
    simp only [collarTangential, PiLp.smul_apply, smul_eq_mul, smul_sub, mul_smul]
  rw [he, hv, norm_smul, Real.norm_of_nonneg hc.le, abs_mul, abs_of_pos hc]
  exact ⟨(mul_le_mul_of_nonneg_left hy.1 hc.le).trans_lt (mul_lt_of_lt_one_left hR hc₁),
    (mul_le_mul_of_nonneg_left hy.2 hc.le).trans_lt (mul_lt_of_lt_one_left hT hc₁)⟩

private theorem closure_bo_eq_bc (vert : Fin n) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    closure (bo vert R T) = bc vert R T := by
  refine Subset.antisymm (closure_minimal bo_sub_bc (isCompact_bc vert R T).isClosed) ?_
  intro y hy
  have h1 : (1 : ℝ) ∈ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
  have h := image_closure_subset_closure_image
    (continuous_id.smul continuous_const : Continuous (fun c : ℝ => c • y)) (mem_image_of_mem _ h1)
  change (1 : ℝ) • y ∈ closure ((fun c : ℝ => c • y) '' Ioo 0 1) at h
  rw [one_smul] at h
  apply closure_mono _ h
  rintro _ ⟨c, hc, rfl⟩
  exact smul_bc_subset_bo vert hR hT hc.1 hc.2 ⟨y, hy, rfl⟩

private theorem volume_bc_sdiff_bo (vert : Fin n) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    volume (bc vert R T \ bo vert R T) = 0 := by
  have hμ : volume (bc vert R T) ≠ ⊤ := (isCompact_bc vert R T).measure_lt_top.ne
  let : (𝓝[Iio (1 : ℝ)] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  have hlim : Tendsto (fun c : ℝ => ENNReal.ofReal (c^n) * volume (bc vert R T))
      (𝓝[Iio (1 : ℝ)] (1 : ℝ)) (𝓝 (volume (bc vert R T))) := by
    have hcont : Continuous (fun c : ℝ => ENNReal.ofReal (c^n)) :=
      ENNReal.continuous_ofReal.comp (continuous_id.pow n)
    have ht : Tendsto (fun c : ℝ => ENNReal.ofReal (c^n)) (𝓝[Iio (1 : ℝ)] (1 : ℝ))
        (𝓝 (ENNReal.ofReal ((1 : ℝ)^n))) :=
      (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h := ENNReal.Tendsto.mul_const ht
      (b := volume (bc vert R T)) (.inr hμ)
    simpa using h
  have hle := le_of_tendsto hlim (b := volume (bo vert R T)) (by
    have hpos : ∀ᶠ c : ℝ in 𝓝[Iio (1 : ℝ)] (1 : ℝ), 0 < c :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    have hlt : ∀ᶠ c : ℝ in 𝓝[Iio (1 : ℝ)] (1 : ℝ), c < 1 := self_mem_nhdsWithin
    filter_upwards [hpos, hlt] with c hc hc₁
    have h := Measure.addHaar_smul_of_nonneg volume hc.le (bc vert R T)
    rw [finrank_euclideanSpace_fin] at h
    rw [← h]
    exact measure_mono (smul_bc_subset_bo vert hR hT hc hc₁))
  have he := le_antisymm hle (measure_mono (bo_sub_bc (vert := vert) (R := R) (T := T)))
  rw [measure_sdiff bo_sub_bc (isOpen_bo vert R T).measurableSet.nullMeasurableSet (he ▸ hμ), he, tsub_self]

private theorem lipschitz_volume_null {g : E n → E n} {Q : Set (E n)} {K : ℝ≥0}
    (h : LipschitzOnWith K g Q) (hQ : volume Q = 0) : volume (g '' Q) = 0 := by
  have hμ := Measure.isAddLeftInvariant_eq_smul
    (volume : Measure (E n)) (μH[Module.finrank ℝ (E n)] : Measure (E n))
  have hcoef : (volume : Measure (E n)).addHaarScalarFactor (μH[Module.finrank ℝ (E n)]) ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hμ
    have hpos := isOpen_univ.measure_pos (volume : Measure (E n)) univ_nonempty
    simp [hμ] at hpos
  have hQ' : (μH[Module.finrank ℝ (E n)] : Measure (E n)) Q = 0 := by
    rw [hμ, smul_apply, ENNReal.smul_def] at hQ
    exact (mul_eq_zero.mp hQ).resolve_left (by exact_mod_cast hcoef)
  have him := h.hausdorffMeasure_image_le (show (0 : ℝ) ≤ Module.finrank ℝ (E n) by positivity)
  rw [hQ', mul_zero] at him
  rw [hμ, smul_apply, ENNReal.smul_def, le_antisymm him bot_le, smul_zero]

variable {I : Interface n} {g : MetricField n} {ε δ c : ℝ} {vert : Fin n}
  {Ψ Φ : E n × ℝ → E n} {r r₁ l rρ Cρ a ρ₀ R₀ t₀ lam₁ : ℝ}

/-- The compact collar box has connected interior and a null frontier. -/
theorem core_box_topology (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l)
    (nh : NumHyp r r₁ l rρ Cρ a δ ρ₀ R₀ t₀ lam₁) {lam : ℝ} (hl : lam ∈ Ioo 0 lam₁) :
    IsConnected (interior (SS Φ vert lam ρ₀ R₀ (3*t₀))) ∧
    volume (frontier (SS Φ vert lam ρ₀ R₀ (3*t₀))) = 0 := by
  let F := fun y => Ψ (y,lam)
  let B := bc vert R₀ (3*t₀)
  let V := bo vert R₀ (3*t₀)
  let Y := SS Φ vert lam ρ₀ R₀ (3*t₀)
  let W := {x | x ∈ Metric.ball (0 : E n) ρ₀ ∧ Φ (x,lam) ∈ V}
  have hR := nh.R₀_pos
  have hT : 0 < 3*t₀ := by linarith [nh.t₀_pos]
  have hRT : R₀ + 3*t₀ < r₁ := by linarith [nh.R₀_le₁, nh.t₀_le, cs.r₁_pos]
  have hRT' : 3/2 * (R₀ + 3*t₀) < ρ₀ := by linarith [nh.R₀_le, nh.t₀_le, nh.ρ₀_pos]
  have hB : B ⊆ Metric.ball (0 : E n) r₁ := bc_sub_ball hRT
  have hBV : V ⊆ B := bo_sub_bc
  have hY : Y = F '' B := SS_eq cs nh hl hRT hRT'
  have hBcl : closure V = B := closure_bo_eq_bc vert hR hT
  have h_F : ContinuousOn F B := (psi_slice_cont cs (lam_mem nh hl cs) le_rfl).mono hB
  have hW : W = F '' V := by
    refine cs.image_box (lam_mem nh hl cs) nh.ρ₀_lt_r.le (hBV.trans hB) fun y hy => ?_
    have hnrm := (norm_le_box vert y).trans (add_le_add (hBV hy).1 (hBV hy).2)
    linarith
  have hWopen : IsOpen W := isOpen_SO cs nh hl _ _
  have hWY : W ⊆ Y := fun x hx => ⟨hx.1, hBV hx.2⟩
  have hWint : W ⊆ interior Y := interior_maximal hWY hWopen
  have hcl : Y ⊆ closure W := by
    rw [hY, hW, ← hBcl]
    exact (hBcl.symm ▸ h_F).image_closure
  have hYclosed : IsClosed Y := by rw [hY]; exact ((isCompact_bc vert R₀ (3*t₀)).image_of_continuousOn h_F).isClosed
  have hWV : IsConnected W := by
    rw [hW]
    have hconn : IsConnected V :=
      ⟨⟨0, zero_mem_bo vert hR hT⟩, (convex_bo vert _ _).isPreconnected⟩
    exact hconn.image F (h_F.mono hBV)
  refine ⟨hWV.subset_closure hWint (interior_subset.trans hcl), ?_⟩
  have hsub : frontier Y ⊆ F '' (B \ V) := by
    intro x hx
    have hxY : x ∈ Y := hYclosed.closure_eq ▸ hx.1
    obtain ⟨z, hz, rfl⟩ := hY ▸ hxY
    refine ⟨z, ⟨hz, fun hzV => hx.2 (hWint (hW.symm ▸ ⟨z, hzV, rfl⟩))⟩, rfl⟩
  have hLip : LipschitzOnWith (3 / 2) F (B \ V) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := cs.lip x (hB hx.1) y (hB hy.1) lam (lam_mem nh hl cs)
    rw [dist_eq_norm, dist_eq_norm]
    change ‖Ψ (x,lam) - Ψ (y,lam)‖ ≤ _
    have he := norm_le_norm_add_norm_sub' (Ψ (x,lam) - Ψ (y,lam)) (x-y)
    norm_num at *
    linarith
  exact le_antisymm ((measure_mono hsub).trans_eq (lipschitz_volume_null hLip (volume_bc_sdiff_bo vert hR hT))) bot_le

/-- The negative side of the convexified zero surface is contained in the
exterior side. The strict vertical depth also treats the chart center. -/
theorem core_negative_depth_exterior (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l)
    (nh : NumHyp r r₁ l rρ Cρ a δ ρ₀ R₀ t₀ lam₁)
    (hU : Metric.closedBall (0 : E n) rρ ⊆ I.U)
    (hq : ∀ z : E n, ‖z‖ ≤ rρ → |I.ρ z - a * z vert| ≤ Cρ * ‖z‖ ^ 2)
    {lam : ℝ} (hl : lam ∈ Ioo 0 lam₁)
    {x : E n} (hx : x ∈ SS Φ vert lam ρ₀ R₀ (3*t₀)) (hneg : Φ (x,lam) vert < 0) :
    lam • x ∈ I.W := by
  let y := Φ (x,lam)
  let u := ‖collarTangential vert y‖
  let v := -y vert
  have hv : 0 < v := neg_pos.mpr hneg
  have hu : 0 ≤ u := norm_nonneg _
  have hvT : |y vert| ≤ 3*t₀ := hx.2.2
  rw [abs_of_neg hneg] at hvT
  have hvR : v ≤ R₀ := hvT.trans (by linarith [nh.t₀_le])
  have hR := nh.R₀_pos
  have hRT : R₀ + 3*t₀ < r₁ := by linarith [nh.R₀_le₁, nh.t₀_le, cs.r₁_pos]
  have hy : y ∈ Metric.ball (0 : E n) r₁ := bc_sub_ball hRT hx.2
  have hyt : collarTangential vert y ∈ Metric.ball (0 : E n) r₁ := by
    rw [mem_ball_zero_iff]
    exact hx.2.1.trans_lt (by linarith [nh.R₀_le₁, cs.r₁_pos])
  have hInv := (cs.right_inv _ (ball_subset_ball nh.ρ₀_lt_r.le hx.1) _ (lam_mem nh hl cs)).2
  have hΨvert := cs.vert_Ψ_le (lam_mem nh hl cs) hy hyt
  change Ψ (y,lam) vert ≤ -δ * u^2 + y vert + 1/2 * |y vert| at hΨvert
  rw [abs_of_neg hneg] at hΨvert
  have hxvert : x vert ≤ -δ * u^2 - v / 2 := by
    rw [hInv] at hΨvert
    linarith
  have hΨnorm := cs.norm_Ψ_le (lam_mem nh hl cs) hy
  have hnorm : ‖x‖ ≤ 3/2 * (u + v) := by
    rw [hInv] at hΨnorm
    have h := norm_le_box vert y
    rw [abs_of_neg hneg] at h
    linarith
  have hnorm2 : ‖x‖ ^ 2 ≤ (9/2) * (u^2 + v^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg x) hnorm 2
    nlinarith [sq_nonneg (u-v)]
  have hC := mul_nonneg nh.Cρ_pos.le hl.1.le
  have hca : (9/2) * (Cρ * lam) ≤ a * δ := by
    nlinarith [nh.lam₁_a, mul_le_mul_of_nonneg_left hl.2.le nh.Cρ_pos.le]
  have hcb : (9/2) * (Cρ * lam) * R₀ ≤ a / 8 := by
    have h : 12 * Cρ * lam₁ * R₀ ^ 2 ≤ a * (R₀ / 3) :=
      nh.lam₁_b.trans (mul_le_mul_of_nonneg_left nh.t₀_le nh.a_pos.le)
    have h' : 12 * Cρ * lam₁ * R₀ ≤ a / 3 := by
      apply le_of_mul_le_mul_right _ hR
      nlinarith
    have h'' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl.2.le nh.Cρ_pos.le) hR.le
    nlinarith
  have herr : Cρ * lam * ‖x‖ ^ 2 ≤ a * δ * u^2 + (a / 8) * v := by
    calc
      _ ≤ (Cρ * lam) * ((9/2) * (u^2+v^2)) := mul_le_mul_of_nonneg_left hnorm2 hC
      _ = ((9/2) * (Cρ * lam)) * u^2 + ((9/2) * (Cρ * lam)) * (v*v) := by ring
      _ ≤ (a * δ) * u^2 + (((9/2) * (Cρ * lam)) * R₀) * v := by
        rw [mul_left_comm _ v, mul_comm v]
        exact add_le_add (mul_le_mul_of_nonneg_right hca (sq_nonneg u))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hvR (mul_nonneg (by norm_num) hC)) hv.le)
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hcb hv.le) _
  have hxn : ‖x‖ ≤ rρ := (mem_ball_zero_iff.mp hx.1).le.trans nh.ρ₀_le_rρ
  apply lamx_mem_W hU nh.Cρ_pos.le hq hl.1 (hl.2.le.trans nh.lam₁_le) hxn
  nlinarith [mul_le_mul_of_nonneg_left hxvert nh.a_pos.le, mul_pos nh.a_pos hv]

end LocalCalderon.Thm21.Geom.Construct
