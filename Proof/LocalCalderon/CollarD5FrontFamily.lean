module

public import Proof.LocalCalderon.CollarD5PolarRay
import Mathlib

/-! The continuous family of radial roots of the moving-front equation. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter LocalCalderon.Thm21 D4X D4Local D1
open scoped Topology ContDiff ENNReal
variable {n : ℕ}

/-- A continuous strictly increasing equation with a continuous upper
endpoint has continuous interior roots. -/
theorem continuousOn_parametric_root {X : Type} [TopologicalSpace X] {D : Set X}
    {b R : X → ℝ} {f : X × ℝ → ℝ} {c : ℝ} (hb : ContinuousOn b D)
    (hR : ∀ q ∈ D, R q ∈ Ioo 0 (b q) ∧ f (q,R q) = c)
    (hmono : ∀ q ∈ D, StrictMonoOn (fun τ => f (q,τ)) (Ioo 0 (b q)))
    (hf : ∀ q ∈ D, ∀ t ∈ Ioo 0 (b q), ContinuousWithinAt (fun q' => f (q',t)) D q) :
    ContinuousOn R D := by
  intro q hq
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨⟨h0, h1⟩, he⟩ := hR q hq
  let δ := min (ε/2) (min (R q / 2) ((b q - R q) / 2))
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hδε : δ < ε := (min_le_left ..).trans_lt (by linarith)
  let l := R q - δ
  let r := R q + δ
  have hl : l ∈ Ioo 0 (b q) := by
    have hle : δ ≤ R q / 2 := (min_le_right ..).trans (min_le_left ..)
    exact ⟨by dsimp [l]; linarith, by dsimp [l]; linarith⟩
  have hr : r ∈ Ioo 0 (b q) := by
    have hle : δ ≤ (b q - R q) / 2 := (min_le_right ..).trans (min_le_right ..)
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hfl : f (q,l) < c := ((hmono q hq) hl ⟨h0,h1⟩ (by dsimp [l]; linarith)).trans_eq he
  have hfr : c < f (q,r) := he.symm.trans_lt ((hmono q hq) ⟨h0,h1⟩ hr (by dsimp [r]; linarith))
  have hL := (hf q hq l hl).eventually (gt_mem_nhds hfl)
  have hU := (hf q hq r hr).eventually (lt_mem_nhds hfr)
  have hB := (hb q hq).eventually (lt_mem_nhds hr.2)
  filter_upwards [hL, hU, hB, self_mem_nhdsWithin] with x hxL hxU hxB hxD
  obtain ⟨hxR, hxE⟩ := hR x hxD
  have hxl : l ∈ Ioo 0 (b x) := ⟨hl.1, (show l < r by dsimp [l,r]; linarith).trans hxB⟩
  have hxr : r ∈ Ioo 0 (b x) := ⟨hr.1, hxB⟩
  have h₁ := (hmono x hxD).lt_iff_lt hxl hxR |>.1 (hxL.trans_eq hxE.symm)
  have h₂ := (hmono x hxD).lt_iff_lt hxR hxr |>.1 (hxE.trans_lt hxU)
  rw [Real.dist_eq, abs_lt]
  dsimp only [l, r] at h₁ h₂
  constructor <;> linarith

/-- The collar chart and the radial coordinate of the moving front in it. -/
structure FrontFamily (C : Collar n) (m : ℕ) (a : ℝ) where
  e : OpenPartialHomeomorph (P n) (Horiz n × ℝ)
  source : e.source = C.logDomain a
  target : e.target = C.polarDomain a
  dist_eq : ∀ p ∈ e.source, (e p).1.1 = p.2 ∧ (e p).2 = C.d p.1 p.2
  direction_eq : ∀ p ∈ e.source, ((e p).1.2 : E n) = ‖C.velocityLog p‖⁻¹ • C.velocityLog p
  R : Horiz n × ℝ → ℝ
  continuous : ContinuousOn R (C.horizontal ×ˢ Ioc 0 1)
  size : ∀ z ∈ C.horizontal, ∀ s ∈ Ioc (0 : ℝ) 1,
    R (z,s) ∈ Ioo (C.r m s z.1 / 3) (2 * C.r m s z.1 / 3) ∧ R (z,s) ∈ Ioo 0 (10 * C.z m s z.1)
  root : ∀ z ∈ C.horizontal, ∀ s ∈ Ioc (0 : ℝ) 1, C.ell m s (e.symm (z,R (z,s))) = 1 / 2
  order : ∀ z ∈ C.horizontal, StrictMonoOn (fun s => R (z,s)) (Ioc 0 1)
  near : ∀ z ∈ C.horizontal, ∀ s ∈ Ioc (0 : ℝ) 1, 10 * C.z m s z.1 < a
  radial : ∀ z ∈ C.horizontal, ∀ s ∈ Ioc (0 : ℝ) 1,
    StrictMonoOn (fun t => C.ell m s (e.symm (z,t))) (Ioo 0 (10 * C.z m s z.1))

/-- Assemble the continuous moving level in the uniform polar chart. -/
theorem front_family_exists (hn : 2 ≤ n) (K : ℕ → ℝ) (hK : 0 < K 0) :
    ∃ a > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ C : Collar n, C.Bounded K →
      a < 2 * C.R ∧ Nonempty (FrontFamily C m a) := by
  classical
  obtain ⟨a, ha, hE⟩ := collar_polar_chart (n := n) hn K hK
  obtain ⟨mz, hZ⟩ := z_small (n := n) (a / 2) (by positivity)
  obtain ⟨mr, hR⟩ := ray_level_exists (n := n) K
  obtain ⟨mu, hU⟩ := ray_ell_strict_mono (n := n) K
  obtain ⟨mm, hM⟩ := front_radius_lt (n := n) K
  obtain ⟨mc, hC⟩ := front_ell_joint_continuous (n := n) K
  obtain ⟨ma, hsmall⟩ := radius_small_at_Y (n := n) zero_lt_one
  refine ⟨a, ha, mz + mr + mu + mm + mc + ma, fun m hm C hB => ?_⟩
  obtain ⟨haR, e, es, et, he, hed⟩ := hE C hB
  let O := C.horizontal ×ˢ Ioc (0 : ℝ) 1
  let zmax := fun p : Horiz n × ℝ => 10 * C.z m p.2 p.1.1
  let f := fun q : (Horiz n × ℝ) × ℝ => C.ell m q.1.2 (e.symm (q.1.1,q.2))
  have hZ' (q : Horiz n × ℝ) (hq : q ∈ O) : zmax q < a :=
    (hZ m (by omega) q.2 hq.2 C q.1.1 (interior_subset hq.1.1)).trans_lt (by linarith)
  have hzpos (q : Horiz n × ℝ) (hq : q ∈ O) : 0 < C.z m q.2 q.1.1 :=
    Real.rpow_pos_of_pos (cc_r_pos C m hq.2.1 _) _
  have hrad (q : Horiz n × ℝ) (hq : q ∈ O) :
      StrictMonoOn (fun τ => f (q,τ)) (Ioo 0 (zmax q)) := by
    have hy : q.1.1 ∈ C.Y := interior_subset hq.1.1
    obtain ⟨u, hu, hrep⟩ := polar_inverse_ray hB haR es he hed q.1 hq.1
    have hm' := hU m (by omega) q.2 hq.2 C hB q.1.1 hy u hu
    intro t ht t' ht' htt'
    have hta : t < a := ht.2.trans (hZ' q hq)
    have ht'a : t' < a := ht'.2.trans (hZ' q hq)
    change C.ell m q.2 (e.symm (q.1,t)) < C.ell m q.2 (e.symm (q.1,t'))
    rw [hrep t ⟨ht.1, hta⟩, hrep t' ⟨ht'.1, ht'a⟩]
    exact hm' ⟨⟨ht.1, ht.2.le⟩, hta.trans haR⟩ ⟨⟨ht'.1, ht'.2.le⟩, ht'a.trans haR⟩ htt'
  have hex (q : Horiz n × ℝ) (hq : q ∈ O) :
      ∃ τ ∈ Ioo (C.r m q.2 q.1.1 / 3) (2 * C.r m q.2 q.1.1 / 3),
        τ ∈ Ioo 0 (zmax q) ∧ f (q,τ) = 1 / 2 := by
    have hy : q.1.1 ∈ C.Y := interior_subset hq.1.1
    obtain ⟨u, hu, hrep⟩ := polar_inverse_ray hB haR es he hed q.1 hq.1
    obtain ⟨τ, hτ, hτL, _⟩ := hR m (by omega) q.2 hq.2 C hB q.1.1 hy u hu
    have hr₀ := cc_r_pos C m hq.2.1 q.1.1
    have hrz : C.r m q.2 q.1.1 ≤ C.z m q.2 q.1.1 := by
      calc
        _ = (C.r m q.2 q.1.1) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr₀ (hsmall m (by omega) q.2 hq.2 C q.1.1 hy).le
          (by norm_num)
    have hτz : τ ∈ Ioo 0 (zmax q) := by
      have hpos := hzpos q hq
      exact ⟨by linarith [hτ.1], by dsimp [zmax]; linarith [hτ.2]⟩
    refine ⟨τ, hτ, hτz, ?_⟩
    change C.ell m q.2 (e.symm (q.1,τ)) = 1 / 2
    rwa [hrep τ ⟨hτz.1, hτz.2.trans (hZ' q hq)⟩]
  let R := fun q : Horiz n × ℝ => if h : q ∈ O then (hex q h).choose else 0
  have hR' (q : Horiz n × ℝ) (hq : q ∈ O) :
      R q ∈ Ioo (C.r m q.2 q.1.1 / 3) (2 * C.r m q.2 q.1.1 / 3) ∧
        R q ∈ Ioo 0 (zmax q) ∧ f (q,R q) = 1 / 2 := by
    simpa only [R, dite_eq_left hq] using (hex q hq).choose_spec
  have hRmono (z : Horiz n) (hz : z ∈ C.horizontal) : StrictMonoOn (fun s => R (z,s)) (Ioc 0 1) := by
    intro s hs t ht hst
    have H₁ := hR' (z,s) ⟨hz,hs⟩
    have H₂ := hR' (z,t) ⟨hz,ht⟩
    have h₁ := H₁.2.1.2.trans (hZ' (z,s) ⟨hz,hs⟩)
    have h₂ := H₂.2.1.2.trans (hZ' (z,t) ⟨hz,ht⟩)
    obtain ⟨u, hu, hrep⟩ := polar_inverse_ray hB haR es he hed z hz
    have hL₁ := H₁.2.2
    have hL₂ := H₂.2.2
    change C.ell m s (e.symm (z,R (z,s))) = _ at hL₁
    change C.ell m t (e.symm (z,R (z,t))) = _ at hL₂
    rw [hrep (R (z,s)) ⟨H₁.2.1.1,h₁⟩] at hL₁
    rw [hrep (R (z,t)) ⟨H₂.2.1.1,h₂⟩] at hL₂
    exact hM m (by omega) s hs t ht hst C hB z.1 (interior_subset hz.1) u hu
      (R (z,s)) ⟨⟨H₁.2.1.1,H₁.2.1.2.le⟩,h₁.trans haR⟩
      (R (z,t)) ⟨⟨H₂.2.1.1,H₂.2.1.2.le⟩,h₂.trans haR⟩ hL₁ hL₂
  have hzc : ContinuousOn zmax O := by
    intro q hq
    have hy := interior_subset hq.1.1
    let G : Horiz n × ℝ → ℝ × E n := fun q => (q.2,q.1.1)
    have hG : Continuous G := continuous_snd.prodMk (continuous_fst.comp continuous_fst)
    have hc := (slice_radius_continuousAt m hq.2.1 (y := q.1.1)
      ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1).comp_of_eq hG.continuousAt rfl
    exact (hc.const_mul (10 : ℝ)).continuousWithinAt
  have hF (q : Horiz n × ℝ) (hq : q ∈ O) (τ : ℝ) (hτ : τ ∈ Ioo 0 (zmax q)) :
      ContinuousWithinAt (fun q' => f (q',τ)) O q := by
    have hτa := hτ.2.trans (hZ' q hq)
    have ht (z : Horiz n) (hz : z ∈ C.horizontal) : (z,τ) ∈ e.target := by
      rw [et]
      exact ⟨hz,⟨hτ.1,hτa⟩⟩
    have hw := ht q.1 hq.1
    have hp := e.map_target hw
    have hdist : C.d (e.symm (q.1,τ)).1 (e.symm (q.1,τ)).2 = τ := by
      rw [← (he _ hp).2, e.right_inv hw]
    have hy : (e.symm (q.1,τ)).2 = q.1.1 := by
      rw [← (he _ hp).1, e.right_inv hw]
    have hc := hC m (by omega) C hB a e es (fun p hp => (he p hp).2) hq.2 hp (by rw [hdist,hy]; exact hτ.2)
    let G : Horiz n × ℝ → ℝ × P n := fun w => (w.2,e.symm (w.1,τ))
    have hG₂ : ContinuousAt (fun w : Horiz n × ℝ => e.symm (w.1,τ)) q := by
      let w₀ : Horiz n × ℝ → Horiz n × ℝ := fun w => (w.1,τ)
      have hw₀ : Continuous w₀ := continuous_fst.prodMk continuous_const
      exact (e.continuousAt_symm hw).comp_of_eq hw₀.continuousAt rfl
    have hG : ContinuousAt G q := continuous_snd.continuousAt.prodMk hG₂
    exact hc.comp_of_eq (f := G) (s := O) hG.continuousWithinAt (fun w hw => ⟨hw.2, mem_univ _⟩) rfl
  have hRc : ContinuousOn R O := continuousOn_parametric_root hzc
    (fun q hq => (hR' q hq).2) hrad hF
  exact ⟨haR, ⟨e, es, et, he, hed, R, hRc,
    fun z hz s hs => ⟨(hR' (z,s) ⟨hz,hs⟩).1, (hR' (z,s) ⟨hz,hs⟩).2.1⟩,
    fun z hz s hs => (hR' (z,s) ⟨hz,hs⟩).2.2,
    hRmono, fun z hz s hs => hZ' (z,s) ⟨hz,hs⟩, fun z hz s hs => hrad (z,s) ⟨hz,hs⟩⟩⟩

end LocalCalderon.Thm21.Geom
