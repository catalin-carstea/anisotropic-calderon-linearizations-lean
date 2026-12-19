module

public import Proof.LocalCalderon.GlobalG9Operator
import Mathlib
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # G9, the local pieces of the extension -/

@[expose] public section
noncomputable section
namespace LocalCalderon.G9
open Set MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n]

theorem exists_cut {K : Set (E n)} (hK : IsCompact K) {V : Opens (E n)} (hKV : K ⊆ V) :
    ∃ ψ : E n → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ V ∧ ∀ y ∈ K, ψ y = 1 := by
  obtain ⟨ψ, h1, -, h2, h3, h4⟩ := hK.exists_contDiff_cutoff V.isOpen hKV
  exact ⟨ψ, h1, h3, h4, fun y hy => interior_subset (h2 hy)⟩

theorem abs_coord_le (y : E n) : |y 0| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0

theorem norm_nrm_le (s : ℝ) (y : E n) : ‖nrm s y‖ ≤ (1 + |s - 1|) * ‖y‖ := by
  have h0 := abs_coord_le y
  calc ‖nrm s y‖ = ‖y + (nrm s y - y)‖ := by congr 1; abel
    _ ≤ ‖y‖ + ‖nrm s y - y‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_nrm_sub]
      nlinarith [mul_le_mul_of_nonneg_left h0 (abs_nonneg (s - 1))]

theorem norm_rho_le (j : Fin 2) (y : E n) : ‖nrm (-seeleyL j) y‖ ≤ 4 * ‖y‖ := by
  refine (norm_nrm_le _ y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1 := seeleyL_le_two j
  have h2 := seeleyL_pos j
  rw [abs_of_neg (by linarith)]
  linarith

/-- The reflected part. -/
def Rr (u : E n → ℂ) (z : E n) : ℂ :=
  ∑ j, seeleyC j • (up : Set (E n)).indicator u (nrm (-seeleyL j) z)

/-- The candidate extension. -/
def wdef (θ : E n → ℝ) (u : E n → ℂ) (z : E n) : ℂ :=
  (up : Set (E n)).indicator u z + θ z • Rr u z

theorem Rr_of_nonneg (u : E n → ℂ) {z : E n} (hz : 0 ≤ z 0) : Rr u z = 0 := by
  unfold Rr
  refine Finset.sum_eq_zero fun j _ => ?_
  have h2 := seeleyL_pos j
  have : nrm (-seeleyL j) z ∉ (up : Set (E n)) := by
    rw [mem_up, nrm_apply_zero]; push Not; nlinarith
  rw [indicator_of_notMem this, smul_zero]

theorem ind_of_nonpos (u : E n → ℂ) {z : E n} (hz : z 0 ≤ 0) :
    (up : Set (E n)).indicator u z = 0 :=
  indicator_of_notMem (by rw [mem_up]; push Not; exact hz) _

theorem refl_psi {ψ : E n → ℝ} {u : E n → ℂ} {z : E n} (hz : ψ z = 1)
    (hρ : ∀ j, ψ (nrm (-seeleyL j) z) = 1) :
    refl seeleyC seeleyL (fun x => ψ x • u x) z = refl seeleyC seeleyL u z := by
  unfold refl
  rw [indicator_psi hz]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [indicator_psi (hρ j)]

theorem localL2_of_memLp {U : Set (E n)} {f : E n → ℂ} (h : MemLp f 2 volume) : LocalL2 U f :=
  fun K _ _ => h.restrict K

theorem ball_of_global {B : Opens (E n)} {w W : E n → ℂ} {DW : Fin n → E n → ℂ}
    {DDW : Fin n → Fin n → E n → ℂ} (hH : H2c ⊤ W DW DDW) (m0 : MemLp W 2 volume)
    (m1 : ∀ i, MemLp (DW i) 2 volume) (m2 : ∀ i j, MemLp (DDW i j) 2 volume)
    (hw : ∀ z ∈ B, w z = W z) :
    H2c B w DW DDW ∧ LocalL2 (B : Set (E n)) w ∧ (∀ i, LocalL2 (B : Set (E n)) (DW i)) ∧
      ∀ i j, LocalL2 (B : Set (E n)) (DDW i j) := by
  refine ⟨(hH.mono le_top).congr fun z hz => (hw z hz).symm, ?_, fun i => localL2_of_memLp (m1 i),
    fun i j => localL2_of_memLp (m2 i j)⟩
  exact LocalL2.congr_ae (localL2_of_memLp m0)
    (ae_restrict_of_forall_mem B.isOpen.measurableSet fun z hz => (hw z hz).symm)

theorem H2c_zero : H2c (⊤ : Opens (E n)) (0 : E n → ℂ) (fun _ => 0) (fun _ _ => 0) :=
  ⟨fun _ => hasWeakLineDerivOn_zero, fun _ _ => hasWeakLineDerivOn_zero⟩

theorem localH2_of_data {V : Opens (E n)} {u : E n → ℂ} {d : Fin n → E n → ℂ}
    {dd : Fin n → Fin n → E n → ℂ} (h : H2Data V u d dd) {θ : E n → ℝ}
    (hθ : ContDiffOn ℝ ∞ θ V)
    (hθ1 : ∀ x ∈ V, 0 ≤ x 0 → ∃ r > 0, Metric.ball x r ⊆ V ∧ ∀ z ∈ Metric.ball x r, θ z = 1)
    (hθ0 : ∀ x ∈ V, x 0 < 0 → (∀ j, nrm (-seeleyL j) x ∈ V) ∨
      ∃ r > 0, Metric.ball x r ⊆ V ∧ ∀ z ∈ Metric.ball x r, θ z = 0) :
    LocalH2 V (wdef θ u) := by
  intro x hx
  rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0
  · -- negative side
    rcases hθ0 x hx hx0 with hρx | ⟨r0, hr0, hbV, hθz⟩
    · have hev : ∀ᶠ z in 𝓝 x, z ∈ (V : Set (E n)) ∧ z 0 < 0 ∧
          ∀ j, nrm (-seeleyL j) z ∈ (V : Set (E n)) := by
        refine (V.isOpen.eventually_mem hx).and ((?_ : ∀ᶠ z in 𝓝 x, z 0 < 0).and ?_)
        · exact (EuclideanSpace.proj (0 : Fin n)).continuous.continuousAt.eventually_lt
            continuousAt_const hx0
        · refine eventually_all.2 fun j => ?_
          exact ((nrm (-seeleyL j) : E n →L[ℝ] E n).continuous.continuousAt).eventually
            (V.isOpen.eventually_mem (hρx j))
      obtain ⟨r1, hr1, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
      have hbV : Metric.ball x r1 ⊆ (V : Set (E n)) := fun z hz => (hball z hz).1
      set K1 : Set (E n) := Metric.closedBall x (r1 / 2) with hK1
      have hK1c : IsCompact K1 := isCompact_closedBall _ _
      have hK1b : K1 ⊆ Metric.ball x r1 := Metric.closedBall_subset_ball (by linarith)
      set K0 : Set (E n) := K1 ∪ ⋃ j : Fin 2, (nrm (-seeleyL j) : E n →L[ℝ] E n) '' K1 with hK0
      have hK0c : IsCompact K0 :=
        hK1c.union (isCompact_iUnion fun j => hK1c.image (nrm (-seeleyL j) : E n →L[ℝ] E n).continuous)
      have hK0V : K0 ⊆ (V : Set (E n)) := by
        rintro y (hy | hy)
        · exact hbV (hK1b hy)
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
          obtain ⟨z, hz, rfl⟩ := hj
          exact (hball z (hK1b hz)).2.2 j
      obtain ⟨ψ, hψ, hψc, hψV, hψ1⟩ := exists_cut hK0c hK0V
      obtain ⟨β, hβ, hβc, hβV, hβ1⟩ := exists_cut hK1c (hK1b.trans hbV)
      obtain ⟨DW, DDW, hH, m0, m1, m2⟩ := cutoff_seeley h hψ hψc (fun y hy => hψV hy.1)
      have hθ' : ContDiff ℝ ∞ (fun z => β z * θ z) := contDiff_mul_of_contDiffOn hβ hβV hθ
      have hθ'c : HasCompactSupport (fun z => β z * θ z) := hβc.mul_right
      have hS := hH.smul hθ'
      obtain ⟨n0, n1, n2⟩ := memLp_smul_jet hθ' hθ'c m0 m1 m2
      have hr : r1 / 2 > 0 := by linarith
      have key := ball_of_global (B := ⟨Metric.ball x (r1 / 2), Metric.isOpen_ball⟩)
        (w := wdef θ u) hS n0 n1 n2 fun z hz => ?_
      · exact ⟨r1 / 2, hr, fun z hz => hbV (Metric.ball_subset_ball (by linarith) hz), _, _, key⟩
      change z ∈ Metric.ball x (r1 / 2) at hz
      have hzK : z ∈ K1 := Metric.ball_subset_closedBall hz
      have hz0 : z 0 < 0 := (hball z (hK1b hzK)).2.1
      have hψz : ψ z = 1 := hψ1 z (Or.inl hzK)
      have hρ : ∀ j, ψ (nrm (-seeleyL j) z) = 1 := fun j =>
        hψ1 _ (Or.inr (mem_iUnion.2 ⟨j, z, hzK, rfl⟩))
      have hWz : refl seeleyC seeleyL (fun y => ψ y • u y) z = Rr u z := by
        rw [refl_psi hψz hρ]
        show (up : Set (E n)).indicator u z + Rr u z = Rr u z
        rw [ind_of_nonpos u hz0.le, zero_add]
      show wdef θ u z = (β z * θ z) • refl seeleyC seeleyL (fun y => ψ y • u y) z
      rw [hWz, hβ1 z hzK, one_mul]
      unfold wdef
      rw [ind_of_nonpos u hz0.le, zero_add]
    · have hr : min r0 (-(x 0)) > 0 := lt_min hr0 (by linarith)
      have hsub : Metric.ball x (min r0 (-(x 0))) ⊆ Metric.ball x r0 :=
        Metric.ball_subset_ball (min_le_left _ _)
      have key := ball_of_global (B := ⟨Metric.ball x (min r0 (-(x 0))), Metric.isOpen_ball⟩)
        (w := wdef θ u) (W := 0) H2c_zero MemLp.zero (fun _ => MemLp.zero)
        (fun _ _ => MemLp.zero) fun z hz => ?_
      · exact ⟨_, hr, fun z hz => hbV (hsub hz), _, _, key⟩
      change z ∈ Metric.ball x (min r0 (-(x 0))) at hz
      have hz1 : dist z x < min r0 (-(x 0)) := hz
      have hz2 : z 0 < 0 := by
        have h3 := abs_coord_le (z - x)
        have h4 : dist z x = ‖z - x‖ := dist_eq_norm _ _
        have h5 := le_abs_self ((z - x) 0)
        have h6 : (z - x) 0 = z 0 - x 0 := rfl
        have h7 := min_le_right r0 (-(x 0))
        linarith
      unfold wdef
      rw [ind_of_nonpos u hz2.le, hθz z (hsub hz)]
      simp
  · -- on the boundary
    obtain ⟨r0, hr0, hbV, hθz⟩ := hθ1 x hx hx0.ge
    set K0 : Set (E n) := Metric.closedBall x (4 * r0 / 5) with hK0
    have hK0V : K0 ⊆ (V : Set (E n)) := fun y hy => hbV (by
      rw [Metric.mem_ball]; have := Metric.mem_closedBall.1 hy; linarith)
    obtain ⟨ψ, hψ, hψc, hψV, hψ1⟩ := exists_cut (isCompact_closedBall _ _) hK0V
    obtain ⟨DW, DDW, hH, m0, m1, m2⟩ := cutoff_seeley h hψ hψc (fun y hy => hψV hy.1)
    have hr : r0 / 5 > 0 := by linarith
    have hsub : Metric.ball x (r0 / 5) ⊆ Metric.ball x r0 := Metric.ball_subset_ball (by linarith)
    have key := ball_of_global (B := ⟨Metric.ball x (r0 / 5), Metric.isOpen_ball⟩)
      (w := wdef θ u) hH m0 m1 m2 fun z hz => ?_
    · exact ⟨r0 / 5, hr, fun z hz => hbV (hsub hz), _, _, key⟩
    change z ∈ Metric.ball x (r0 / 5) at hz
    have hzx : dist z x < r0 / 5 := hz
    have hψz : ψ z = 1 := hψ1 z (Metric.mem_closedBall.2 (by linarith))
    have hρ : ∀ j, ψ (nrm (-seeleyL j) z) = 1 := fun j => hψ1 _ (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : nrm (-seeleyL j) z - x = nrm (-seeleyL j) (z - x) := by
        rw [map_sub, nrm_of_zero _ hx0]
      rw [this]
      have := norm_rho_le j (z - x)
      rw [dist_eq_norm] at hzx
      linarith)
    rw [refl_psi hψz hρ]
    unfold wdef
    rw [hθz z (hsub hz), one_smul]
    rfl
  · -- positive side
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (V.isOpen.inter isOpen_up) x ⟨hx, hx0⟩
    have hbV : Metric.ball x r ⊆ (V : Set (E n)) := fun z hz => (hrU hz).1
    have hbu : ∀ z ∈ Metric.ball x r, wdef θ u z = u z := fun z hz => by
      have hz0 : 0 < z 0 := (hrU hz).2
      unfold wdef
      rw [indicator_of_mem (show z ∈ (up : Set (E n)) from hz0), Rr_of_nonneg u hz0.le]
      simp
    have hbH : ∀ z ∈ Metric.ball x r, z ∈ (V : Set (E n)) ∩ Hs := fun z hz =>
      ⟨hbV hz, up_subset_Hs (hrU hz).2⟩
    have hae : ∀ f : E n → ℂ, (∀ z ∈ Metric.ball x r, u z = f z) →
        u =ᵐ[volume.restrict (Metric.ball x r)] f := fun f hf =>
      ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet hf
    refine ⟨r, hr, hbV, d, dd, ?_, ?_, ?_, ?_⟩
    · have hle : (⟨Metric.ball x r, Metric.isOpen_ball⟩ : Opens (E n)) ≤ V ⊓ upO n :=
        fun z hz => ⟨hbV hz, (hrU hz).2⟩
      exact (h.h2.mono hle).congr fun z hz => (hbu z hz).symm
    · exact LocalL2.congr_ae (LocalL2.mono_set (U' := Metric.ball x r) h.l2u (fun z hz => hbH z hz))
        (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun z hz => (hbu z hz).symm)
    · intro i K hK hKc
      exact h.l2d i K (hK.trans fun z hz => hbH z hz) hKc
    · intro i j K hK hKc
      exact h.l2dd i j K (hK.trans fun z hz => hbH z hz) hKc

end LocalCalderon.G9
