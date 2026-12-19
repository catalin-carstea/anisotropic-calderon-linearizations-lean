module

public import Proof.LocalCalderon.CollarD4IdxCalc
import Mathlib

/-! # D4 index bound, step 2: Jacobi equation for a smooth geodesic family -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
open scoped ContDiff
variable {n : ℕ}

/-- partial derivative in `t` (second variable). -/
def pt (V : ℝ × ℝ → E n) : ℝ × ℝ → E n := fun q => fderiv ℝ V q (0, 1)
/-- partial derivative in `e` (first variable). -/
def pe (V : ℝ × ℝ → E n) : ℝ × ℝ → E n := fun q => fderiv ℝ V q (1, 0)

theorem contDiff_pt {V : ℝ × ℝ → E n} (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (pt V) :=
  (hV.fderiv_right (by simp)).clm_apply contDiff_const

theorem contDiff_pe {V : ℝ × ℝ → E n} (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (pe V) :=
  (hV.fderiv_right (by simp)).clm_apply contDiff_const

theorem fderiv_pt_apply {V : ℝ × ℝ → E n} (hV : ContDiff ℝ ∞ V) (q w : ℝ × ℝ) :
    fderiv ℝ (pt V) q w = fderiv ℝ (fderiv ℝ V) q w (0, 1) := by
  have h : DifferentiableAt ℝ (fderiv ℝ V) q :=
    ((hV.fderiv_right (m := 1) (by simp)).differentiable (by simp)) q
  unfold pt
  rw [fderiv_clm_apply h (differentiableAt_const _)]
  simp

theorem fderiv_pe_apply {V : ℝ × ℝ → E n} (hV : ContDiff ℝ ∞ V) (q w : ℝ × ℝ) :
    fderiv ℝ (pe V) q w = fderiv ℝ (fderiv ℝ V) q w (1, 0) := by
  have h : DifferentiableAt ℝ (fderiv ℝ V) q :=
    ((hV.fderiv_right (m := 1) (by simp)).differentiable (by simp)) q
  unfold pe
  rw [fderiv_clm_apply h (differentiableAt_const _)]
  simp

theorem symm_fderiv {V : ℝ × ℝ → E n} (hV : ContDiff ℝ ∞ V) (q : ℝ × ℝ) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ V) q v w = fderiv ℝ (fderiv ℝ V) q w v :=
  (hV.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) v w

/-- Mixed partials commute. -/
theorem pt_pe_comm {V : ℝ × ℝ → E n} (hV : ContDiff ℝ ∞ V) (q : ℝ × ℝ) :
    fderiv ℝ (pe V) q (0, 1) = fderiv ℝ (pt V) q (1, 0) := by
  rw [fderiv_pe_apply hV, fderiv_pt_apply hV, symm_fderiv hV]


/-- Covariant derivative in direction `w` of a field along `F`. -/
def covd (G : MetricField n) (F : ℝ × ℝ → E n) (w : ℝ × ℝ) (V : ℝ × ℝ → E n) : ℝ × ℝ → E n :=
  fun q => fderiv ℝ V q w + chr G (F q) (fderiv ℝ F q w) (V q)

theorem coord_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → E n} {x : X}
    (hf : DifferentiableAt ℝ f x) (w : X) (l : Fin n) :
    fderiv ℝ f x w l = fderiv ℝ (fun z => f z l) x w := by
  rw [(coord_hasFDerivAt hf l).fderiv]; rfl

theorem dchr_coord (G : MetricField n) {x : E n}
    (hΓ : ∀ l j k, DifferentiableAt ℝ (fun w => christoffel G w l j k) x) (w U V : E n) (l : Fin n) :
    fderiv ℝ (fun z => chr G z U V) x w l = fderiv ℝ (fun z => chr G z U V l) x w := by
  have := differentiableAt_chr_comp G (F := fun z : E n => z) (A := fun _ => U) (B := fun _ => V)
    (q := x) hΓ differentiableAt_id (differentiableAt_const _) (differentiableAt_const _)
  exact coord_fderiv this w l

theorem riem_vec (G : MetricField n) {x : E n}
    (hΓ : ∀ l j k, DifferentiableAt ℝ (fun w => christoffel G w l j k) x) (X Y Z : E n) :
    riem G x X Y Z = fderiv ℝ (fun z => chr G z Y Z) x X - fderiv ℝ (fun z => chr G z X Z) x Y +
      chr G x X (chr G x Y Z) - chr G x Y (chr G x X Z) := by
  ext l
  simp only [PiLp.add_apply, PiLp.sub_apply]
  rw [cc_riem_apply G x hΓ, dchr_coord G hΓ, dchr_coord G hΓ]

theorem hdiffAt {V : ℝ × ℝ → E n} (hV : ContDiff ℝ ∞ V) (q : ℝ × ℝ) : DifferentiableAt ℝ V q :=
  (hV.differentiable (by simp)) q



/-- A smooth two-parameter family of `G`-geodesics `t ↦ F (e, t)` on the open set `N`. -/
structure GeoFam (G : MetricField n) (F : ℝ × ℝ → E n) (N : Set (ℝ × ℝ)) : Prop where
  open_ : IsOpen N
  smooth : ContDiff ℝ ∞ F
  metric : ∀ q ∈ N, (∀ a b, ContDiffAt ℝ 2 (fun z => G z a b) (F q)) ∧ (G (F q)).det ≠ 0 ∧
    ∀ᶠ z in 𝓝 (F q), (G z).transpose = G z
  geod : ∀ q ∈ N, pt (pt F) q + chr G (F q) (pt F q) (pt F q) = 0

namespace GeoFam
variable {G : MetricField n} {F : ℝ × ℝ → E n} {N : Set (ℝ × ℝ)} (H : GeoFam G F N)
include H

theorem hΓ {q : ℝ × ℝ} (hq : q ∈ N) (l j k : Fin n) :
    DifferentiableAt ℝ (fun w => christoffel G w l j k) (F q) :=
  cc_christoffel_differentiableAt G (F q) (H.metric q hq).1 (H.metric q hq).2.1 l j k

theorem chr_symm {q : ℝ × ℝ} (hq : q ∈ N) (U V : E n) :
    chr G (F q) U V = chr G (F q) V U :=
  cc_chr_symm G (F q) (H.metric q hq).2.2 U V

theorem dchr_symm {q : ℝ × ℝ} (hq : q ∈ N) (w U V : E n) :
    fderiv ℝ (fun z => chr G z U V) (F q) w = fderiv ℝ (fun z => chr G z V U) (F q) w := by
  have hs := (H.metric q hq).2.2
  have : (fun z => chr G z U V) =ᶠ[𝓝 (F q)] fun z => chr G z V U := by
    filter_upwards [hs.eventually_nhds] with z hz
    exact cc_chr_symm G z hz U V
  rw [this.fderiv_eq]


theorem ptY_eq (q : ℝ × ℝ) : fderiv ℝ (pt F) q (1, 0) = pt (pe F) q := by
  show _ = fderiv ℝ (pe F) q (0, 1)
  exact (pt_pe_comm H.smooth q).symm

/-- The geodesic equation differentiated in `e`. -/
theorem geod_e {q : ℝ × ℝ} (hq : q ∈ N) :
    fderiv ℝ (pt (pt F)) q (1, 0) =
      -(chr G (F q) (pt (pe F) q) (pt F q) + chr G (F q) (pt F q) (pt (pe F) q) +
        fderiv ℝ (fun z => chr G z (pt F q) (pt F q)) (F q) (pe F q)) := by
  have hF := hdiffAt (H.smooth) q
  have hX : DifferentiableAt ℝ (pt F) q := hdiffAt (contDiff_pt H.smooth) q
  have hXX : DifferentiableAt ℝ (pt (pt F)) q := hdiffAt (contDiff_pt (contDiff_pt H.smooth)) q
  have hch := differentiableAt_chr_comp G (F := F) (A := pt F) (B := pt F) (q := q) (H.hΓ hq) hF hX hX
  have hev : (fun q' => pt (pt F) q' + chr G (F q') (pt F q') (pt F q')) =ᶠ[𝓝 q] fun _ => (0 : E n) := by
    filter_upwards [H.open_.mem_nhds hq] with q' hq'
    exact H.geod q' hq'
  have h0 := congrArg (fun L : ℝ × ℝ →L[ℝ] E n => L (1, 0)) (hev.fderiv_eq (𝕜 := ℝ))
  rw [show fderiv ℝ (fun _ : ℝ × ℝ => (0 : E n)) q = 0 from fderiv_const_apply 0] at h0
  rw [fderiv_fun_add hXX hch] at h0
  simp only [add_apply, zero_apply] at h0
  rw [fderiv_chr_comp G (H.hΓ hq) hF hX hX, ptY_eq H] at h0
  have e2 : fderiv ℝ F q (1, 0) = pe F q := rfl
  rw [e2] at h0
  rw [eq_neg_iff_add_eq_zero]
  rw [← h0]


theorem pt_pe_fun : pt (pe F) = pe (pt F) := by
  funext q
  exact pt_pe_comm H.smooth q

/-- The Jacobi equation `D_t D_t ∂_eF = R(∂_tF, ∂_eF) ∂_tF`. -/
theorem jacobi {q : ℝ × ℝ} (hq : q ∈ N) :
    covd G F (0, 1) (covd G F (0, 1) (pe F)) q = riem G (F q) (pt F q) (pe F q) (pt F q) := by
  have hF := hdiffAt (H.smooth) q
  have hX : DifferentiableAt ℝ (pt F) q := hdiffAt (contDiff_pt H.smooth) q
  have hY : DifferentiableAt ℝ (pe F) q := hdiffAt (contDiff_pe H.smooth) q
  have hYt : DifferentiableAt ℝ (pt (pe F)) q :=
    hdiffAt (contDiff_pt (contDiff_pe H.smooth)) q
  have hch := differentiableAt_chr_comp G (F := F) (A := pt F) (B := pe F) (q := q)
    (H.hΓ hq) hF hX hY
  have hW : covd G F (0, 1) (pe F) = fun q' => pt (pe F) q' + chr G (F q') (pt F q') (pe F q') := rfl
  have e1 : fderiv ℝ F q (0, 1) = pt F q := rfl
  have hG := H.geod q hq
  have hcomm : fderiv ℝ (pt (pe F)) q (0, 1) = fderiv ℝ (pt (pt F)) q (1, 0) := by
    rw [pt_pe_fun H]; exact pt_pe_comm (contDiff_pt H.smooth) q
  have hsum : covd G F (0, 1) (covd G F (0, 1) (pe F)) q =
      fderiv ℝ (fun q' => pt (pe F) q' + chr G (F q') (pt F q') (pe F q')) q (0, 1) +
        chr G (F q) (pt F q) (pt (pe F) q + chr G (F q) (pt F q) (pe F q)) := by
    show fderiv ℝ (covd G F (0, 1) (pe F)) q (0, 1) + chr G (F q) (fderiv ℝ F q (0, 1))
      (covd G F (0, 1) (pe F) q) = _
    rw [hW, e1]
  rw [hsum, fderiv_fun_add hYt hch]
  simp only [add_apply] at *
  rw [fderiv_chr_comp G (H.hΓ hq) hF hX hY, hcomm, H.geod_e hq, e1]
  have e3 : fderiv ℝ (pt F) q (0, 1) = pt (pt F) q := rfl
  have e4 : fderiv ℝ (pe F) q (0, 1) = pt (pe F) q := rfl
  rw [e3, e4]
  have hGe : pt (pt F) q = -chr G (F q) (pt F q) (pt F q) := eq_neg_of_add_eq_zero_left hG
  rw [hGe, riem_vec G (H.hΓ hq)]
  have s1 : chr G (F q) (pt (pe F) q) (pt F q) = chr G (F q) (pt F q) (pt (pe F) q) := H.chr_symm hq _ _
  have s2 := H.dchr_symm hq (pt F q) (pt F q) (pe F q) 
  have s3 : chr G (F q) (-chr G (F q) (pt F q) (pt F q)) (pe F q) =
      -chr G (F q) (pe F q) (chr G (F q) (pt F q) (pt F q)) := by
    rw [H.chr_symm hq, cc_chr_neg_right]
  have s4 : chr G (F q) (pt F q) (chr G (F q) (pe F q) (pt F q)) =
      chr G (F q) (pt F q) (chr G (F q) (pt F q) (pe F q)) := by rw [H.chr_symm hq (pe F q)]
  have s5 := H.dchr_symm hq (pe F q) (pt F q) (pt F q)
  rw [cc_chr_add_right, s3, s1, s2, ← s4]
  abel


theorem hGdiff {q : ℝ × ℝ} (hq : q ∈ N) (a b : Fin n) :
    DifferentiableAt ℝ (fun w => G w a b) (F q) :=
  ((H.metric q hq).1 a b).differentiableAt (by norm_num)

/-- Metric compatibility of `covd`. -/
theorem gIn_covd {q : ℝ × ℝ} (hq : q ∈ N) {V W : ℝ × ℝ → E n}
    (hV : DifferentiableAt ℝ V q) (hW : DifferentiableAt ℝ W q) (w : ℝ × ℝ) :
    fderiv ℝ (fun q' => gIn G (F q') (V q') (W q')) q w =
      gIn G (F q) (covd G F w V q) (W q) + gIn G (F q) (V q) (covd G F w W q) := by
  rw [fderiv_gIn_comp G (H.hGdiff hq) (hdiffAt H.smooth q) hV hW w,
    cc_fderiv_gIn G (F q) (H.hGdiff hq) _ _ _,
    cc_metric_compat G (F q) (H.metric q hq).2.1 (H.metric q hq).2.2]
  unfold covd
  rw [cc_gIn_add_left, cc_gIn_add_right]
  ring


theorem covd_t_pt {q : ℝ × ℝ} (hq : q ∈ N) : covd G F (0, 1) (pt F) q = 0 := by
  show fderiv ℝ (pt F) q (0, 1) + chr G (F q) (fderiv ℝ F q (0, 1)) (pt F q) = 0
  exact H.geod q hq

theorem covd_sym {q : ℝ × ℝ} (hq : q ∈ N) :
    covd G F (0, 1) (pe F) q = covd G F (1, 0) (pt F) q := by
  show fderiv ℝ (pe F) q (0, 1) + chr G (F q) (fderiv ℝ F q (0, 1)) (pe F q) =
    fderiv ℝ (pt F) q (1, 0) + chr G (F q) (fderiv ℝ F q (1, 0)) (pt F q)
  rw [pt_pe_comm H.smooth q]
  congr 1
  exact H.chr_symm hq _ _

/-- `⟨X, X⟩`, `X = ∂_t F`. -/
def Sf (G : MetricField n) (F : ℝ × ℝ → E n) : ℝ × ℝ → ℝ :=
  fun q => gIn G (F q) (pt F q) (pt F q)

/-- `⟨Y, X⟩`, `Y = ∂_e F`, `X = ∂_t F`. -/
def Pf (G : MetricField n) (F : ℝ × ℝ → E n) : ℝ × ℝ → ℝ :=
  fun q => gIn G (F q) (pe F q) (pt F q)

theorem Sf_t {q : ℝ × ℝ} (hq : q ∈ N) : fderiv ℝ (Sf G F) q (0, 1) = 0 := by
  have hX : DifferentiableAt ℝ (pt F) q := hdiffAt (contDiff_pt H.smooth) q
  show fderiv ℝ (fun q' => gIn G (F q') (pt F q') (pt F q')) q (0, 1) = 0
  rw [H.gIn_covd hq hX hX, H.covd_t_pt hq]
  simp [gIn, gInner]

theorem Sf_e {q : ℝ × ℝ} (hq : q ∈ N) :
    fderiv ℝ (Sf G F) q (1, 0) = 2 * gIn G (F q) (covd G F (1, 0) (pt F) q) (pt F q) := by
  have hX : DifferentiableAt ℝ (pt F) q := hdiffAt (contDiff_pt H.smooth) q
  show fderiv ℝ (fun q' => gIn G (F q') (pt F q') (pt F q')) q (1, 0) = _
  rw [H.gIn_covd hq hX hX, cc_gIn_symm G (F q) (H.metric q hq).2.2.self_of_nhds (pt F q)]
  ring

theorem Pf_t {q : ℝ × ℝ} (hq : q ∈ N) :
    fderiv ℝ (Pf G F) q (0, 1) = gIn G (F q) (covd G F (0, 1) (pe F) q) (pt F q) := by
  have hX : DifferentiableAt ℝ (pt F) q := hdiffAt (contDiff_pt H.smooth) q
  have hY : DifferentiableAt ℝ (pe F) q := hdiffAt (contDiff_pe H.smooth) q
  show fderiv ℝ (fun q' => gIn G (F q') (pe F q') (pt F q')) q (0, 1) = _
  rw [H.gIn_covd hq hY hX, H.covd_t_pt hq]
  simp [gIn, gInner]

/-- The key identity `∂_t⟨Y, X⟩ = ½ ∂_e⟨X, X⟩`. -/
theorem Pf_t_eq {q : ℝ × ℝ} (hq : q ∈ N) :
    fderiv ℝ (Pf G F) q (0, 1) = (1 / 2) * fderiv ℝ (Sf G F) q (1, 0) := by
  rw [H.Pf_t hq, H.Sf_e hq, H.covd_sym hq]; ring

end GeoFam

end LocalCalderon.Thm21.Geom.Idx
