module

public import Proof.LocalCalderon.ENodeC8Norm
public import Proof.LocalCalderon.ENodeC8Cone
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric MeasureTheory TopologicalSpace
open LocalCalderon LocalCalderon.Thm21 MT Src
variable {n : ℕ}

def layer (I : Interface n) (G : Matrix (Fin n) (Fin n) ℝ) (r c : ℝ) : Set (P n) :=
  ((ball 0 r ×ˢ ball 0 r) ∩ offDiag) ∩
    {p | min (I.ρ p.1) (I.ρ p.2) < c * nrm G (p.1 - p.2)}

theorem layer_open (I : Interface n) (G : Matrix (Fin n) (Fin n) ℝ) (r c : ℝ) :
    IsOpen (layer I G r c) := by
  have hG := ((continuous_nrm G).comp (continuous_fst.sub continuous_snd)).const_mul c
  have hI := (I.smooth.continuous.comp continuous_fst).min (I.smooth.continuous.comp continuous_snd)
  exact (isOpen_ball.prod isOpen_ball |>.inter isClosed_diagonal.isOpen_compl).inter (isOpen_lt hI hG)

theorem layer_sub_UU (I : Interface n) (G : Matrix (Fin n) (Fin n) ℝ) {r c : ℝ}
    (hr : ball (0 : E n) r ⊆ I.U) : layer I G r c ⊆ UU I.U :=
  inter_subset_left.trans (inter_subset_inter (prod_mono hr hr) subset_rfl)

theorem cross_sub_UU (I : Interface n) : I.X ⊆ UU I.U := by
  rintro p ⟨hp, ho⟩
  exact ⟨hp.elim (fun h => ⟨h.1.1,h.2⟩) (fun h => ⟨h.1,h.2.1⟩), ho⟩

theorem cone_sub_layer (I : Interface n) {g : MetricField n} (hg : SmoothElliptic I.U g)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ r > 0, ∃ c > 0, ball (0 : E n) r ⊆ I.U ∧ ∀ s ≤ r,
      coneSet I.U I.W g (ball 0 s) A ⊆ layer I (g 0) s c := by
  obtain ⟨r,hr,c,hc,hU,hcone⟩ := coneSet_subset_euclid I hg hA
  obtain ⟨k,hk,_,_,hbound⟩ := nrm_bounds (hg.2 0 I.zero_mem)
  refine ⟨r,hr,c*k,mul_pos hc hk,ball_subset_closedBall.trans hU,fun s hs p hp => ?_⟩
  obtain ⟨hpx,hpy,hd,hheight⟩ := hcone (ball 0 s) (ball_subset_ball hs) hp
  refine ⟨⟨⟨hpx,hpy⟩,hd⟩,(min_le_right ..).trans_lt (hheight.trans_le ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound (p.1-p.2)).1 hc.le

/-- The missing gluing step expressed on the actual off-diagonal domains of C8.
The starting extension has positive normalized height. Each later step advances a
fixed amount in height, and may shrink the spatial neighbourhood. -/
def LayerContinuation (n : ℕ) : Prop :=
  ∀ (_hn : 2 ≤ n) (I : Interface n) (L₁ L₂ : Op n), L₁.Admissible I.U → L₂.Admissible I.U →
    ∀ (g₁ g₂ : MetricField n), SmoothElliptic I.U g₁ → SmoothElliptic I.U g₂ →
      g₁ 0 = g₂ 0 →
    ∀ (κ₁ κ₂ : E n → ℂ), (∀ x ∈ I.U, L₁.a x = κ₁ x • cplx (g₁ x)⁻¹) →
      (∀ x ∈ I.U, L₂.a x = κ₂ x • cplx (g₂ x)⁻¹) →
    ∀ (H src : P n → ℂ), L2LocOn (UU I.U) src →
      (∀ φ, TestOn (UU I.U) φ → ∫ p, src p * inX L₁.appT φ p = 0) →
      WeakSrc L₁ L₂ src I.X H →
    ∀ A r₀ : ℝ, 0 < A → 0 < r₀ → ball (0 : E n) r₀ ⊆ I.U →
    ∃ δ > 0, ∃ η > 0,
      (∃ r ∈ Ioc (0 : ℝ) r₀, ∃ F : P n → ℂ,
        WeakSrc L₁ L₂ src (I.X ∪ layer I (g₁ 0) r δ) F ∧
        F =ᵐ[volume.restrict I.X] H) ∧
      ∀ c ∈ Icc δ A, ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ F : P n → ℂ,
        WeakSrc L₁ L₂ src (I.X ∪ layer I (g₁ 0) r c) F →
        ∃ s ∈ Ioc (0 : ℝ) r, ∃ F' : P n → ℂ,
          WeakSrc L₁ L₂ src (I.X ∪ layer I (g₁ 0) s (c + η)) F' ∧
          F' =ᵐ[volume.restrict I.X] F

/-- The checked consumer of the scale-uniform gluing theorem. Finitely many
increments suffice for the desired cone bound. -/
theorem lem_preparation_of_layers (hLayers : LayerContinuation n) : LemPrepStmt n := by
  intro hn I L₁ L₂ h₁ h₂ g₁ g₂ hg₁ hg₂ heq κ₁ κ₂ hpr₁ hpr₂ B G H src hG hs hGB hsA hH A hA
  obtain ⟨r₀,hr₀,C,hC,hU,hcone⟩ := cone_sub_layer I hg₁ (zero_le_one.trans hA.le)
  have hSrc := (weakMixed_iff_src hGB (cross_sub_UU I)).1 hH
  obtain ⟨δ,hδ,η,hη,hstart,hstep⟩ :=
    hLayers hn I L₁ L₂ h₁ h₂ g₁ g₂ hg₁ hg₂ heq κ₁ κ₂ hpr₁ hpr₂ H src hs hsA hSrc C r₀ hC hr₀ hU
  let claim := fun c : ℝ => ∃ r ∈ Ioc (0 : ℝ) r₀, ∃ F : P n → ℂ,
        WeakSrc L₁ L₂ src (I.X ∪ layer I (g₁ 0) r c) F ∧ F =ᵐ[volume.restrict I.X] H
  have hclaims (k : ℕ) : claim (min C (δ + k * η)) := by
    have hmono {u v : ℝ} (huv : u ≤ v) (hv : claim v) : claim u := by
      obtain ⟨r,hr,F,hF,hFH⟩ := hv
      refine ⟨r,hr,F,weakSrc_mono hF (union_subset_union subset_rfl ?_),hFH⟩
      rintro p ⟨hp,hpc⟩
      exact ⟨hp, hpc.trans_le (mul_le_mul_of_nonneg_right huv (Real.sqrt_nonneg _))⟩
    induction k with
    | zero =>
      simpa using hmono (min_le_right C δ) hstart
    | succ k ih =>
      by_cases hcap : C ≤ δ + k*η
      · have hcap' : C ≤ δ + (k+1 : ℕ) * η := by push_cast; linarith
        rw [min_eq_left hcap] at ih
        rw [min_eq_left hcap']
        exact ih
      · have hLt : δ + k*η < C := lt_of_not_ge hcap
        rw [min_eq_right hLt.le] at ih
        obtain ⟨r,hr,F,hF,hFH⟩ := ih
        have hδc : δ ≤ δ + k * η := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hη.le; linarith
        obtain ⟨s,hs,F',hF',hF'F⟩ := hstep _ ⟨hδc,hLt.le⟩ r hr F hF
        have hec : δ + (k+1 : ℕ) * η = δ + k * η + η := by push_cast; ring
        rw [hec]
        exact hmono (min_le_right ..) ⟨s,⟨hs.1,hs.2.trans hr.2⟩,F',hF',hF'F.trans hFH⟩
  obtain ⟨k,hk⟩ := exists_nat_gt ((C-δ)/η)
  have hk' : C ≤ δ + k*η := by
    have := (div_lt_iff₀ hη).mp hk
    linarith
  obtain ⟨r,hr,F,hF,hFH⟩ := hclaims k
  rw [min_eq_left hk'] at hF
  let O := layer I (g₁ 0) r C
  have hBr := (ball_subset_ball hr.2).trans hU
  have hO := layer_sub_UU I (g₁ 0) (c := C) hBr
  refine ⟨ball 0 r,ball_mem_nhds _ hr.1,hBr,O,layer_open I _ _ _,hcone _ hr.2,
    hO.trans inter_subset_right,F,?_,hFH⟩
  exact (weakMixed_iff_src hGB (union_subset (cross_sub_UU I) hO)).2 hF

end LocalCalderon.Thm21.Geom.C8
