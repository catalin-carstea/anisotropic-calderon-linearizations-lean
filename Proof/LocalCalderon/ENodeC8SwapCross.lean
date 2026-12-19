module

public import Proof.LocalCalderon.ENodeC8AnchoredPlan
public import Proof.LocalCalderon.ENodeC8Norm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix
open LocalCalderon LocalCalderon.Thm21 MT
variable {n : ℕ}

theorem swap_dist (p q : P n) : dist p.swap q.swap = dist p q := by simp [Prod.dist_eq,max_comm]

theorem swap_diff (p : P n) : p.swap.1-p.swap.2 = -(p.1-p.2) := by
  change p.2-p.1 = _
  abel

theorem swap_offDiag (p : P n) : p.swap ∈ offDiag ↔ p ∈ offDiag := by
  change p.2 ≠ p.1 ↔ p.1 ≠ p.2
  exact ne_comm

def CrossPlan.swap (X : CrossPlan n) : CrossPlan n :=
  ⟨X.Ω₂,X.Ω₁,X.S₂,X.S₁,X.O₂,X.O₁,X.open₂,X.open₁,X.bd₂,X.bd₁,X.conn₂,X.conn₁,
    X.sOpen₂,X.sOpen₁,X.oOpen₂,X.oOpen₁,X.sSub₂,X.sSub₁,X.oSub₂,X.oSub₁⟩

theorem CrossPlan.swap_input (X : CrossPlan n) {p : P n} : p ∈ X.swap.input ↔ p.swap ∈ X.input := by
  change (_ ∨ _) ↔ (_ ∨ _)
  exact ⟨fun hp => hp.elim (fun ha => Or.inr ⟨ha.2,ha.1⟩) (fun ha => Or.inl ⟨ha.2,ha.1⟩),
    fun hp => hp.elim (fun ha => Or.inr ⟨ha.2,ha.1⟩) (fun ha => Or.inl ⟨ha.2,ha.1⟩)⟩

theorem CrossPlan.swap_output (X : CrossPlan n) {p : P n} : p ∈ X.swap.output ↔ p.swap ∈ X.output :=
  and_comm

def CrossCut.swap {g₁ g₂ : MetricField n} {X : CrossPlan n}
    (W : CrossCut X g₁ g₂) : CrossCut X.swap g₂ g₁ :=
  ⟨W.ψ₂,W.ψ₁,W.χ₂,W.χ₁,W.K₂,W.K₁,W.Sc₂,W.Sc₁,W.a₂,W.b₂,W.c₂,W.a₁,W.b₁,W.c₁,
    W.cut₂,W.cut₁,by rw [add_comm]; exact W.exponents⟩

def CrossAnchor.swap {X : CrossPlan n} {centre : P n} {v : E n} {η : ℝ} {Q : P n → ℝ}
    (W : CrossAnchor X centre v η Q) : CrossAnchor X.swap centre.swap v η (Q ∘ Prod.swap) where
  radius := W.radius
  radius_gt := W.radius_gt
  radius_covers := fun p hp =>
    (X.swap_output.mpr (W.radius_covers (mem_ball.mpr (by
      simpa [← swap_dist p centre.swap,Prod.swap_swap] using mem_ball.mp hp))))
  time := W.time
  time_pos := W.time_pos
  anchor_close := by
    have hEq : (centre - W.time • (v,v)).swap = centre.swap - W.time • (v,v) := rfl
    rw [← hEq,mem_ball,swap_dist]
    exact mem_ball.mp W.anchor_close
  tube := Prod.swap '' W.tube
  tube_open := (Homeomorph.prodComm (E n) (E n)).isOpenMap _ W.tube_open
  tube_conn := W.tube_conn.image _ continuous_swap.continuousOn
  anchor_mem := ⟨_,W.anchor_mem,rfl⟩
  tube_output := by
    rintro _ ⟨q,hq,rfl⟩
    rw [X.swap_output,Prod.swap_swap]
    exact W.tube_output hq
  tube_input := by
    obtain ⟨q,hq⟩ := W.tube_input
    exact ⟨q.swap,⟨q,hq.1,rfl⟩,X.swap_input.mpr (by simpa using hq.2)⟩
  tube_margin := by
    rintro _ ⟨q,hq,rfl⟩
    simpa using W.tube_margin q hq

/-- The normalized positive-level plan when the first endpoint is lower. -/
theorem normalized_cross_anchor_uniform_x (I : Interface n)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁)
    (hg₂ : SmoothElliptic I.U g₂) (heq : g₁ 0 = g₂ 0) {δ A : ℝ} (hδ : 0 < δ)
    {v : E n} (hv : 0 < fderiv ℝ I.ρ 0 v) :
    ∃ η > 0, ∃ r₀ > 0, ∀ a : E n, ∀ r c : ℝ, ∀ om : E n,
      ‖a‖ < r₀ → |r| < r₀ → c ∈ Icc δ A → qd (g₁ 0) (fun i => om i) = 1 →
      0 ≤ heightAtScale I.ρ a r om →
      ∃ X : CrossPlan n, Nonempty (CrossCut X (metricAtScale g₁ (a,r)) (metricAtScale g₂ (a,r))) ∧
        Nonempty (CrossAnchor X (0,om) v η
          (fun q => c * (nrm (g₁ 0) (q.1 - q.2) - 1) - heightAtScale I.ρ a r q.1)) ∧
        closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag ∩ closedBall (0,om) 2 ∧
        ∃ C : Set (P n), IsCompact C ∧ X.input ⊆ C ∧ C ⊆ offDiag ∩ closedBall (0,om) 2 ∧
          ∀ q ∈ C, η < c * (nrm (g₁ 0) (q.1 - q.2) - 1) - heightAtScale I.ρ a r q.1 := by
  obtain ⟨η,hη,r₀,hr₀,hPlan⟩ := normalized_cross_anchor_uniform I hg₂ hg₁ heq.symm (A := A) hδ hv
  refine ⟨η,hη,r₀,hr₀,?_⟩
  intro a r c om ha hr hc ho hOrd
  obtain ⟨X,⟨W⟩,⟨J⟩,hsep,C,hC,hXC,hCsub,hCmargin⟩ :=
    hPlan a r c om ha hr hc (by simpa only [← heq] using ho) hOrd
  refine ⟨X.swap,⟨W.swap⟩,⟨?_⟩,?_,Prod.swap '' C,hC.image continuous_swap,?_,?_,?_⟩
  · have hQ : ((fun q : P n => c * (nrm (g₂ 0) (q.1-q.2) - 1) -
        heightAtScale I.ρ a r q.2) ∘ Prod.swap) = fun q =>
        c * (nrm (g₁ 0) (q.1-q.2) - 1) - heightAtScale I.ρ a r q.1 := by
      funext q
      change c * (nrm (g₂ 0) (q.swap.1-q.swap.2) - 1) - heightAtScale I.ρ a r q.1 = _
      rw [swap_diff,nrm_neg,← heq]
    have hJ := J.swap
    rw [hQ] at hJ
    exact hJ
  · intro p hp
    have h := hsep (a := p.swap) ⟨hp.2,hp.1⟩
    refine ⟨(swap_offDiag p).mp h.1,mem_closedBall.mpr ?_⟩
    rw [← swap_dist p (0,om)]
    exact mem_closedBall.mp h.2
  · intro p hp
    exact ⟨p.swap,hXC (X.swap_input.mp hp), Prod.swap_swap p⟩
  · rintro _ ⟨p,hp,rfl⟩
    have h := hCsub hp
    refine ⟨(swap_offDiag p).mpr h.1,mem_closedBall.mpr ?_⟩
    change dist p.swap ((om,0) : P n).swap ≤ 2
    rw [swap_dist p (om,0)]
    exact mem_closedBall.mp h.2
  · rintro _ ⟨p,hp,rfl⟩
    change η < c * (nrm (g₁ 0) (p.swap.1-p.swap.2) - 1) - heightAtScale I.ρ a r p.2
    simpa only [swap_diff,nrm_neg,← heq] using hCmargin p hp

end LocalCalderon.Thm21.Geom.C8
