module
public import Proof.LocalCalderon.CollarD5SeedBand
import Proof.LocalCalderon.CollarD1CoreAsm1
import Mathlib

/-! Continuation to the moving spheres. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter TopologicalSpace MeasureTheory LocalCalderon.Thm21 D4X D4Local D1 C8.Src
open scoped Topology ENNReal
variable {n : ℕ}

theorem dstar_lt_chart_radius (hn : 2 ≤ n) {C : Collar n} {m : ℕ} {a : ℝ}
    (D : FrontFamily C m a) : C.dstar m < a := by
  let u : UnitDirections n := ⟨axis ⟨0, by omega⟩, by
    rw [_root_.Metric.mem_sphere, dist_zero_right]
    exact Construct.norm_axis _⟩
  let z : Horiz n := (0,u)
  have hz : z ∈ C.horizontal :=
    ⟨C.Y₀_sub (subset_closure (C.Yh_sub C.zero_mem)), mem_univ _⟩
  have h1 : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos,le_rfl⟩
  have H := D.size z hz 1 h1
  exact (front_radius_above_dstar one_pos (interior_subset hz.1) (Or.inl rfl) H.1.1).trans
    (H.2.2.trans (D.near z hz 1 h1))

theorem near_sphere_covered (S : Setting n) {m : ℕ} {a s : ℝ}
    (D : FrontFamily S.C m a) (F : FrontChart D s) (hs : s ∈ Ioc (0 : ℝ) 1)
    (hca : S.C.dstar m / 2 < a) {p : P n} (hp : p ∈ S.spheres m s)
    (hshort : S.C.d p.1 p.2 ≤ S.C.dstar m / 2) :
    p ∈ cross (S.C.Ω : Set (E n)) S.C.W ∪
      F.e.symm '' (S.C.bandBases ×ˢ Icc s 1) := by
  let C := S.C
  have hy : p.2 ∈ C.Y := hp.1
  have hyΩ := C.Ωc_sub ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1
  have h0 : 0 < C.dstar m := by unfold Collar.dstar; have := C.t₀_pos; positivity
  have hmin : 0 < min (C.dstar m) (2 * C.r m s p.2 / 3) :=
    lt_min h0 (by have := cc_r_pos C m hs.1 p.2; positivity)
  have hfin := hp.2.2.trans_lt ENNReal.ofReal_lt_top
  have hL := ENNReal.toReal_mono hfin.ne hp.2.1
  rw [ENNReal.toReal_ofReal hmin.le] at hL
  change _ ≤ C.d p.1 p.2 at hL
  have hR : 2 * C.r m s p.2 / 3 ≤ C.d p.1 p.2 := by
    rcases min_le_iff.mp hL with H | H
    · exact (by linarith only [H,hshort,h0] : False).elim
    · exact H
  have hDpos : 0 < C.d p.1 p.2 := hmin.trans_le hL
  have hne : p.1 ≠ p.2 := by
    intro he
    have h0' : C.d p.1 p.2 = 0 := by
      unfold Collar.d cdist
      rw [he, BG.cedist_self _ hyΩ, ENNReal.toReal_zero]
    exact hDpos.ne' h0'
  by_cases hyK : p.2 ∈ closure C.Y₀
  · apply Or.inr
    have hpLog : p ∈ C.logDomain a := by
      refine ⟨C.Y₀_sub hyK,hne,?_⟩
      apply (ENNReal.toReal_lt_toReal hfin.ne ENNReal.ofReal_ne_top).1
      rw [ENNReal.toReal_ofReal (hDpos.trans_le hshort |>.trans hca).le]
      exact hshort.trans_lt hca
    have hpF : p ∈ F.e.source := (F.source.trans D.source).symm ▸ hpLog
    have hpD : p ∈ D.e.source := F.source ▸ hpF
    let z := (F.e p).1
    let t := (F.e p).2
    have hpair : (F.e p) = (z,t) := rfl
    have hF := F.forward p hpF
    have he := D.dist_eq p hpD
    have hyz : z.1 = p.2 := (congrArg Prod.fst hF.1).symm.trans he.1
    have hz : z ∈ C.bandBases := ⟨hyz.symm ▸ hyK,mem_univ _⟩
    have hz' := C.bandBases_sub hz
    have hτ : F.radius (z,t) = C.d p.1 p.2 := hF.2.symm.trans he.2
    have hρs : F.radius (z,s) < F.radius (z,t) := by
      rw [F.radius_front z hz' s ⟨le_rfl,hs.2⟩,hτ]
      exact ((D.size z hz' s hs).1.2.trans_le (by rwa [hyz]))
    have hρt : F.radius (z,t) < F.radius (z,1) := by
      rw [F.radius_front z hz' 1 ⟨hs.2,le_rfl⟩,hτ]
      have hstart := front_radius_above_dstar one_pos (interior_subset hz'.1) (Or.inl rfl)
        (D.size z hz' 1 ⟨one_pos,le_rfl⟩).1.1
      exact hshort.trans_lt ((show C.dstar m / 2 < C.dstar m by linarith).trans hstart)
    have hmono := F.radius_mono z hz'
    refine ⟨(z,t),⟨hz,⟨(hmono.lt_iff_lt.1 hρs).le,(hmono.lt_iff_lt.1 hρt).le⟩⟩,?_⟩
    rw [← hpair, F.e.left_inv hpF]
  · have ho : p.2 ∈ C.Y \ C.Yh := ⟨hy, fun H => hyK (subset_closure (C.Yh_sub H))⟩
    rcases C.outer ho with hw | hdepth
    · obtain ⟨γ,hγ⟩ := exists_adm_of_cedist_lt_top hfin
      exact Or.inl ⟨Or.inr ⟨hγ.2.1 ▸ hγ.2.2.2 0 ⟨le_rfl,zero_le_one⟩,hw⟩,hne⟩
    · have hr : (C.t₀ / 2) ^ m ≤ C.r m s p.2 := by
        rw [BG.Collar_r_eq C hs.1]
        exact pow_le_pow_left₀ (by have := C.t₀_pos; positivity) (hdepth.le.trans (t_lt_softplus hs.1).le) _
      unfold Collar.dstar at hshort h0
      exact (by linarith only [hr,hshort,hR,h0] : False).elim


/-- The separated continuation and exterior cross prescribe the face data of
the moving band, with agreement on the original cross. -/
theorem sphere_band_of_cone {K : ℕ → ℝ} {S : Setting n} (hB : S.C.Bounded K)
    (hn : 2 ≤ n) {m : ℕ} {a s : ℝ} (haR : a < 2 * S.C.R) (hs : s ∈ Ioc (0 : ℝ) 1)
    (D : FrontFamily S.C m a) (F : FrontChart D s)
    (hCone : ∃ A : ℝ, 2 * S.C.Cdepth / (S.C.c₀ * S.C.dstar m) < A ∧ S.ExtendsTo (S.cone A)) :
    Nonempty (SphereBand S m s (Horiz n)) := by
  let C := S.C
  let X := cross (C.Ω : Set (E n)) C.W
  let c := C.dstar m / 2
  let Kz := C.bandBases
  obtain ⟨A,hA,N,hN,hCov,hNoff,hNprod,H,hH,hAgr⟩ := hCone
  let V := X ∪ (N \ D.innerRemoval c)
  have hXsub : X ⊆ UU C.Ω := by
    intro p hp
    rcases hp.1 with h | h
    · exact ⟨⟨C.W_sub h.1,h.2⟩,hp.2⟩
    · exact ⟨⟨h.1,C.W_sub h.2⟩,hp.2⟩
  have hNsub : N ⊆ UU C.Ω := fun p hp => ⟨hNprod hp,hNoff hp⟩
  have hXo : IsOpen X := ((C.W_open.prod C.Ω.isOpen).union (C.Ω.isOpen.prod C.W_open)).inter
    isClosed_diagonal.isOpen_compl
  have hV : IsOpen V := hXo.union (hN.sdiff isClosed_closure)
  have hVsub : V ⊆ UU C.Ω := union_subset hXsub (sdiff_subset.trans hNsub)
  have hFs : F.e.source ⊆ UU C.Ω := by
    intro p hp
    have hp' : p ∈ C.logDomain a := D.source ▸ (F.source ▸ hp)
    have hf : C.ed p.1 p.2 < ⊤ := hp'.2.2.trans ENNReal.ofReal_lt_top
    obtain ⟨γ,hγ⟩ := exists_adm_of_cedist_lt_top hf
    exact ⟨⟨hγ.2.1 ▸ hγ.2.2.2 0 ⟨le_rfl,zero_le_one⟩,
      hγ.2.2.1 ▸ hγ.2.2.2 1 ⟨zero_le_one,le_rfl⟩⟩, hp'.2.1⟩
  have h0 : 0 < C.dstar m := by unfold Collar.dstar; have := C.t₀_pos; positivity
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hca : c < a := (by dsimp [c]; linarith : c < C.dstar m).trans (dstar_lt_chart_radius hn D)
  have hseed (p : P n) (hy : p.2 ∈ C.Y) (hp : ENNReal.ofReal c < C.ed p.1 p.2)
      (hR : C.ed p.1 p.2 ≤ ENNReal.ofReal (2 * C.R)) : p ∈ V := by
    rcases separated_seed S m hA hy hp hR with hX | hcone
    · exact Or.inl hX
    · exact Or.inr ⟨hCov hcone,fun hbad => hp.not_ge (D.innerRemoval_ed_le hB hca haR hbad)⟩
  have hφ (z : Horiz n) (hz : z ∈ Kz) (t : ℝ) (ht : t ∈ Icc s 1) : (z,t) ∈ F.e.target := by
    have hHorz := C.bandBases_sub hz
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨hs.1.trans_le ht.1,ht.2⟩
    have H := (D.size z hHorz t ht').2
    exact (F.target _).2 ⟨hHorz,by rw [F.radius_front z hHorz t ht]; exact ⟨H.1,H.2.trans (D.near z hHorz t ht')⟩⟩
  have hdist (q : Horiz n × ℝ) (hq : q ∈ F.e.target) :
      (F.e.symm q).2 = q.1.1 ∧ C.ed (F.e.symm q).1 (F.e.symm q).2 = ENNReal.ofReal (F.radius q) := by
    have hD : F.e.symm q ∈ D.e.source := F.source ▸ F.e.map_target hq
    have hP : F.e.symm q ∈ C.logDomain a := D.source ▸ hD
    have H := D.dist_eq _ hD
    rw [F.polar_inverse_at hq] at H
    refine ⟨H.1.symm,?_⟩
    have H' : (C.ed (F.e.symm q).1 (F.e.symm q).2).toReal = F.radius q := H.2.symm
    rw [← H', ENNReal.ofReal_toReal (hP.2.2.trans ENNReal.ofReal_lt_top).ne]
  have hseedφ (z : Horiz n) (hz : z ∈ Kz) (t : ℝ) (ht : (z,t) ∈ F.e.target)
      (hρ : c < F.radius (z,t)) : F.e.symm (z,t) ∈ V := by
    have hh := hdist (z,t) ht
    exact hseed _ (hh.1.symm ▸ interior_subset (C.bandBases_sub hz).1)
      (hh.2.symm ▸ (ENNReal.ofReal_lt_ofReal_iff (hc0.trans_lt hρ)).2 hρ)
      (hh.2.symm ▸ ENNReal.ofReal_le_ofReal (((F.target _).1 ht).2.2.le.trans haR.le))
  have hTop (z : Horiz n) (hz : z ∈ Kz) : F.e.symm (z,1) ∈ V := by
    have h1 : (1 : ℝ) ∈ Icc s 1 := ⟨hs.2,le_rfl⟩
    have h01 : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos,le_rfl⟩
    refine hseedφ z hz 1 (hφ z hz 1 h1) ?_
    rw [F.radius_front z (C.bandBases_sub hz) 1 h1]
    exact (show c < C.dstar m by dsimp [c]; linarith).trans
      (front_radius_above_dstar one_pos (interior_subset (C.bandBases_sub hz).1) (Or.inl rfl)
        (D.size z (C.bandBases_sub hz) 1 h01).1.1)
  have hLat (z : Horiz n) (hz : z ∈ frontier Kz) (t : ℝ) (ht : t ∈ Icc s 1) :
      F.e.symm (z,t) ∈ V := by
    have hzK := C.bandBases_closed.frontier_subset hz
    have htgt := hφ z hzK t ht
    rcases C.outer (C.frontier_bandBases hz) with hW | hdepth
    · apply Or.inl
      have H := hFs (F.e.map_target htgt)
      exact ⟨Or.inr ⟨H.1.1,(hdist (z,t) htgt).1.symm ▸ hW⟩,H.2⟩
    · refine hseedφ z hzK t htgt ?_
      rw [F.radius_front z (C.bandBases_sub hzK) t ht]
      have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨hs.1.trans_le ht.1,ht.2⟩
      exact (show c < C.dstar m by dsimp [c]; linarith).trans
        (front_radius_above_dstar ht'.1 (interior_subset (C.bandBases_sub hzK).1) (Or.inr hdepth.le)
          (D.size z (C.bandBases_sub hzK) t ht').1.1)
  have hmono (z : Horiz n) (hz : z ∈ Kz) (t : ℝ) (_ht : t ≤ 1) (htg : (z,t) ∈ F.e.target)
      (htV : F.e.symm (z,t) ∈ V) (t' : ℝ) (ht' : t' ∈ Icc t 1) :
      (z,t') ∈ F.e.target ∧ F.e.symm (z,t') ∈ V := by
    have hz' := C.bandBases_sub hz
    have hmon := F.radius_mono z hz'
    have hR₁ := ((F.target _).1 (hφ z hz 1 ⟨hs.2,le_rfl⟩)).2.2
    have hr := ((F.target _).1 htg).2
    have hr' : F.radius (z,t') ∈ Ioo 0 a :=
      ⟨hr.1.trans_le (hmon.monotone ht'.1),(hmon.monotone ht'.2).trans_lt hR₁⟩
    have htg' : (z,t') ∈ F.e.target := (F.target _).2 ⟨hz',hr'⟩
    refine ⟨htg',?_⟩
    rcases htV with hX | hN'
    · apply Or.inl
      obtain ⟨u,hu,hray⟩ := polar_inverse_ray hB haR D.source D.dist_eq D.direction_eq z hz'
      rw [F.backward (z,t) htg, hray _ hr] at hX
      rw [F.backward (z,t') htg', hray _ hr']
      exact cross_ray_mono C (interior_subset hz'.1) hu hr.1 (hmon.monotone ht'.1)
        (hr'.2.trans haR) hX
    · apply hseedφ z hz t' htg'
      have hh : c < F.radius (z,t) := by
        by_contra hh
        apply hN'.2
        apply (D.mem_innerRemoval hca (F.source ▸ F.e.map_target htg)).2
        rw [F.polar_inverse_at htg]
        exact ⟨hz,le_of_not_gt hh⟩
      exact hh.trans_le (hmon.monotone ht'.1)
  refine ⟨{
    e := F.e
    src_sub := hFs
    K := Kz
    compact := C.bandBases_compact
    target := fun q hq => hφ q.1 hq.1 q.2 hq.2
    N₀ := V
    isOpen_seed := hV
    seed_sub := hVsub
    F := H
    solves := weakSrc_mono ((weakMixed_iff_src S.src_eq (union_subset hXsub hNsub)).1 hH)
      (union_subset_union_right _ sdiff_subset)
    cross_sub := subset_union_left
    agrees := hAgr
    top := hTop
    lateral := hLat
    mono := hmono
    covers := ?_
    front := fun z hz t ht _ => F.front_germ hs.1 (C.bandBases_sub hz) ht
  }⟩
  intro p hp
  by_cases hfar : c < C.d p.1 p.2
  · refine Or.inl (hseed p hp.1 ?_ hp.2.2)
    have hfin := hp.2.2.trans_lt ENNReal.ofReal_lt_top
    apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin.ne).1
    rwa [ENNReal.toReal_ofReal hc0]
  · exact (union_subset_union_left _ subset_union_left)
      (near_sphere_covered S D F hs hca hp (le_of_not_gt hfar))

/-- Full moving-sphere continuation. -/
theorem prop_spheres : PropSpheresStmt n := by
  intro hn K C₀
  obtain ⟨mb, hband⟩ := spheres_of_band (n := n) K C₀
  by_cases hK : 0 < K 0
  · obtain ⟨a, ha, mf, hf⟩ := front_family_exists hn K hK
    refine ⟨mb + mf, fun m hm _ s hs S hC hM hCone => ?_⟩
    obtain ⟨haR, ⟨D⟩⟩ := hf m (by omega) S.C hC
    obtain ⟨F⟩ := front_chart_exists D hs
    obtain ⟨B⟩ := sphere_band_of_cone hC hn haR hs D F hCone
    exact hband m (by omega) s hs S hC hM _ B
  · refine ⟨0, fun m hm _ s hs S hC hM hCone => (hK ?_).elim⟩
    have hy : (0 : E n) ∈ S.C.Y := interior_subset (S.C.Y₀_sub (subset_closure (S.C.Yh_sub S.C.zero_mem)))
    exact cc_K0_pos S.C hC (S.C.Ωc_sub ((S.C.Y_def ▸ hy) : _ ∧ _ ∧ _).1)

end LocalCalderon.Thm21.Geom
