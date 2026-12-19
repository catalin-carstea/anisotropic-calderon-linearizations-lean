module

public import Proof.LocalCalderon.CollarD5LogSmooth
import Mathlib

/-! A normal chart for pairs with uniformly short separation. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter LocalCalderon.Thm21 D4X D4Local D1
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- Physical initial velocities over the interior of the collar. -/
def Collar.velocityDomain (C : Collar n) (a : ℝ) : Set (E n × E n) :=
  {w | w.1 ∈ interior C.Y ∧ w.2 ≠ 0 ∧ gNorm C.g w.1 w.2 < a}

theorem Collar.velocityDomain_open (C : Collar n) (a : ℝ) : IsOpen (C.velocityDomain a) := by
  let O : Set (E n × E n) := interior C.Y ×ˢ {v | v ≠ 0}
  have hO : IsOpen O := isOpen_interior.prod (isClosed_singleton (x := (0 : E n))).isOpen_compl
  have hf : ContinuousOn (fun w : E n × E n => gNorm C.g w.1 w.2) O :=
    C.enode_speed_continuousOn continuous_fst.continuousOn continuous_snd.continuousOn
      (fun w hw => C.Ωc_sub ((C.Y_def ▸ interior_subset hw.1) : _ ∧ _ ∧ _).1)
  have he : C.velocityDomain a = O ∩ (fun w : E n × E n => gNorm C.g w.1 w.2) ⁻¹' Iio a := by
    ext w
    simp [Collar.velocityDomain, O, and_assoc]
  rw [he]
  exact hf.isOpen_inter_preimage hO isOpen_Iio

private theorem log_to_velocity {K : ℕ → ℝ} {C : Collar n} (hC : C.Bounded K)
    {a : ℝ} (haR : a < 2 * C.R) {p : P n} (hp : p ∈ C.logDomain a) :
    (p.2, C.velocityLog p) ∈ C.velocityDomain a := by
  have hy : p.2 ∈ C.Y := interior_subset hp.1
  have hn : p.1 ≠ p.2 := hp.2.1
  have hs : C.ed p.1 p.2 < ENNReal.ofReal (2 * C.R) :=
    hp.2.2.trans_le (ENNReal.ofReal_le_ofReal haR.le)
  have hdlt : C.d p.1 p.2 < a := by
    have H := (ENNReal.toReal_lt_toReal (hs.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).2 hp.2.2
    have ha : 0 ≤ a := ENNReal.ofReal_pos.mp (bot_lt_iff_ne_bot.mpr (ne_of_gt (bot_le.trans_lt hp.2.2))) |>.le
    rwa [ENNReal.toReal_ofReal ha] at H
  obtain ⟨_, _, hd, _, _⟩ := exists_unit_ray_of_ed C hy hn hs
  refine ⟨hp.1, ?_, ?_⟩
  · intro h
    change C.velocityLog p = 0 at h
    have hh := velocityLog_norm hC hy hn hs
    rw [h] at hh
    simp [gNorm, gIn, gInner] at hh
    exact hd.ne' hh.symm
  · rw [velocityLog_norm hC hy hn hs]
    exact hdlt

private theorem velocity_to_log {K : ℕ → ℝ} {C : Collar n} (hC : C.Bounded K)
    {a : ℝ} (haR : a < 2 * C.R) {w : E n × E n} (hw : w ∈ C.velocityDomain a) :
    ∃ p ∈ C.logDomain a, (p.2, C.velocityLog p) = w := by
  have hy : w.1 ∈ C.Y := interior_subset hw.1
  let L := fderiv ℝ (C.ex w.1) 0
  obtain ⟨v, hv⟩ := (normal_velocity_bijective hC hy).2 w.2
  have hvne : v ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact hw.2.1 hv.symm
  have hvan : gNorm C.g w.1 v < a := by
    have h := normal_velocity_norm hC hy v
    change gNorm C.g w.1 (L v) = _ at h
    rw [hv] at h
    rw [← h]
    exact hw.2.2
  have hv₂ : gIn C.g w.1 v v < (2 * C.R) ^ 2 := by
    have hpd := cc_gam_posDef C 0 (C.Ωc_sub ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1)
    have hsq : 0 < gIn C.g w.1 v v := by
      change 0 < gInner (C.gam 0) w.1 v.ofLp v.ofLp
      rw [PG.gInner_eq]
      exact hpd.dotProduct_mulVec_pos (fun h => hvne (WithLp.ofLp_injective 2 h))
    have hh : (gNorm C.g w.1 v) ^ 2 < (2 * C.R) ^ 2 :=
      pow_lt_pow_left₀ (hvan.trans haR) (Real.sqrt_nonneg _) (by norm_num)
    rwa [gNorm, Real.sq_sqrt hsq.le] at hh
  have h0v : (0 : E n) ∈ C.normalLabels w.1 := by
    change gIn C.g w.1 0 0 < (2 * C.R) ^ 2
    have hR : 0 < 2 * C.R := by linarith [C.R_pos]
    simpa [gIn, gInner] using pow_pos hR 2
  let p : P n := (C.ex w.1 v, w.1)
  have hinj := (normal_of C hy).2.2.1
  have hn : p.1 ≠ p.2 := by
    intro h
    apply hvne
    exact hinj hv₂ h0v (h.trans (normal_of C hy).2.1.symm)
  have hd : C.ed p.1 p.2 < ENNReal.ofReal a := by
    change cedist C.g C.Ω (C.ex w.1 v) w.1 < _
    rw [cedist_comm', (normal_of C hy).2.2.2.2.1 v hv₂]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_nonneg _ |>.trans_lt hvan)).2 hvan
  refine ⟨p, ⟨hw.1, hn, hd⟩, Prod.ext rfl ?_⟩
  change L (C.normalLabel w.1 (C.ex w.1 v)) = w.2
  rw [show C.normalLabel w.1 (C.ex w.1 v) = v from hinj.leftInvOn_invFunOn hv₂]
  exact hv

/-- The logarithm is a local homeomorphism from the separated short pairs
onto the nonzero physical velocities of bounded metric length. -/
theorem velocity_chart (K : ℕ → ℝ) (hK : 0 < K 0) :
    ∃ a > (0 : ℝ), ∀ C : Collar n, C.Bounded K → a < 2 * C.R ∧
      ∃ e : OpenPartialHomeomorph (P n) (E n × E n),
        e.source = C.logDomain a ∧ e.target = C.velocityDomain a ∧
        ∀ p, e p = (p.2, C.velocityLog p) := by
  obtain ⟨a, ha, hA⟩ := velocityLog_local_charts (n := n) K hK
  refine ⟨a, ha, fun C hC => ?_⟩
  obtain ⟨haR, hJ⟩ := hA C hC
  let F := fun p : P n => (p.2, C.velocityLog p)
  have hmap : MapsTo F (C.logDomain a) (C.velocityDomain a) :=
    fun _ hp => log_to_velocity hC haR hp
  have hinj : InjOn F (C.logDomain a) := by
    intro p hp q hq h
    have hpq : p.2 = q.2 := congrArg Prod.fst h
    obtain ⟨O, _, hO, _, J, _, _, hrep⟩ := hJ p.2 hp.1
    exact ((hrep p hp hO).2).symm.trans ((congrArg J h).trans ((hrep q hq (hpq ▸ hO)).2))
  have hsurj : SurjOn F (C.logDomain a) (C.velocityDomain a) :=
    fun _ hw => velocity_to_log hC haR hw
  let G : E n × E n → P n := Function.invFunOn F (C.logDomain a)
  have hright : RightInvOn G F (C.velocityDomain a) := hsurj.rightInvOn_invFunOn
  have hleft : LeftInvOn G F (C.logDomain a) := hinj.leftInvOn_invFunOn
  have hback : MapsTo G (C.velocityDomain a) (C.logDomain a) := hsurj.mapsTo_invFunOn
  have hF : ContinuousOn F (C.logDomain a) := by
    refine continuous_snd.continuousOn.prodMk ?_
    intro p hp
    obtain ⟨O, hO, hpO, f, _, hf, _, hrep⟩ := hJ p.2 hp.1
    let V := C.logDomain a ∩ Prod.snd ⁻¹' O
    have hV : IsOpen V := (C.logDomain_open a).inter (hO.preimage continuous_snd)
    have hpV : p ∈ V := ⟨hp, hpO⟩
    have he : C.velocityLog =ᶠ[𝓝 p] f :=
      Filter.mem_of_superset (hV.mem_nhds hpV) (fun q hq => (hrep q hq.1 hq.2).1)
    exact ((hf.contDiffAt (hV.mem_nhds hpV)).continuousAt.congr he.symm).continuousWithinAt
  have hG : ContinuousOn G (C.velocityDomain a) := by
    intro x hx
    obtain ⟨O, hO, hxO, _, J, _, hJs, hrep⟩ := hJ x.1 hx.1
    let V := C.velocityDomain a ∩ Prod.fst ⁻¹' O
    have hV : IsOpen V := (C.velocityDomain_open a).inter (hO.preimage continuous_fst)
    have hxV : x ∈ V := ⟨hx, hxO⟩
    have he : G =ᶠ[𝓝 x] J := Filter.mem_of_superset (hV.mem_nhds hxV) (fun w hw => by
      have hp := hback hw.1
      have hh := hright hw.1
      have hz' : (G w).2 = w.1 := congrArg Prod.fst hh
      have hz : (G w).2 ∈ O := by rw [hz']; exact hw.2
      exact ((hrep (G w) hp hz).2).symm.trans (congrArg J hh))
    exact (hJs.continuous.continuousAt.congr he.symm).continuousWithinAt
  let e : OpenPartialHomeomorph (P n) (E n × E n) := {
    toFun := F
    invFun := G
    source := C.logDomain a
    target := C.velocityDomain a
    map_source' := hmap
    map_target' := hback
    left_inv' := hleft
    right_inv' := hright
    continuousOn_toFun := hF
    continuousOn_invFun := hG
    open_source := C.logDomain_open a
    open_target := C.velocityDomain_open a
  }
  exact ⟨haR, e, rfl, rfl, fun _ => rfl⟩

end LocalCalderon.Thm21.Geom
