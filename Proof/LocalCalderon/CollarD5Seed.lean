module

public import Proof.LocalCalderon.CollarD5Ray
import Proof.LocalCalderon.CollarBridge2
import Mathlib

/-! The exterior cross and separated cone seed for the moving-sphere continuation. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set LocalCalderon.Thm21 D4X D4Local D1
open scoped ENNReal
variable {n : ℕ}

/-- Every finite intrinsic distance has an admissible path, independently
of the metric used to read the length of that path. -/
theorem exists_adm_of_cedist_lt_top {g : MetricField n} {U : Set (E n)} {x y : E n}
    (h : cedist g U x y < ⊤) : ∃ c, c ∈ Adm U x y := by
  change (⨅ c ∈ Adm U x y, ENNReal.ofReal (curveLen g c)) < ⊤ at h
  obtain ⟨c, hc⟩ := iInf_lt_iff.mp h
  obtain ⟨hc', _⟩ := iInf_lt_iff.mp hc
  exact ⟨c, hc'⟩

/-- Fixed separation greater than half the starting cutoff is already covered. -/
theorem separated_seed (S : Setting n) (m : ℕ) {A : ℝ}
    (hA : 2 * S.C.Cdepth / (S.C.c₀ * S.C.dstar m) < A)
    {p : P n} (hy : p.2 ∈ S.C.Y)
    (hp : ENNReal.ofReal (S.C.dstar m / 2) < S.C.ed p.1 p.2)
    (hR : S.C.ed p.1 p.2 ≤ ENNReal.ofReal (2 * S.C.R)) :
    p ∈ cross (S.C.Ω : Set (E n)) S.C.W ∪ S.cone A := by
  let C := S.C
  have hd₀ : 0 < C.dstar m := by unfold Collar.dstar; have := C.t₀_pos; positivity
  have hyΩ := C.Ωc_sub ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1
  have hfin : C.ed p.1 p.2 < ⊤ := hR.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨c, hc⟩ := exists_adm_of_cedist_lt_top hfin
  have hxΩ : p.1 ∈ C.Ω := hc.2.1 ▸ hc.2.2.2 0 ⟨le_rfl, zero_le_one⟩
  have hpne : p.1 ≠ p.2 := by
    intro he
    have hz : C.ed p.1 p.2 = 0 := by
      rw [he]
      exact BG.cedist_self _ hyΩ
    rw [hz] at hp
    exact not_lt_of_ge bot_le hp
  have hcross (hyW : p.2 ∈ C.W) : p ∈ cross C.Ω C.W := ⟨Or.inr ⟨hxΩ, hyW⟩, hpne⟩
  by_cases hAw : 0 < A
  · apply Or.inr
    refine ⟨hxΩ, hyΩ, hpne, ?_, ?_⟩
    · exact ((iInf_le _ c).trans (iInf_le _ hc)).trans_lt ENNReal.ofReal_lt_top
    have hg₁ : cedist (C.gm 0) C.Ω p.1 p.2 < ⊤ :=
      ((iInf_le _ c).trans (iInf_le _ hc)).trans_lt ENNReal.ofReal_lt_top
    have hR' : cedist C.g C.Ω p.2 p.1 ≤ ENNReal.ofReal (2 * C.R) := by
      rw [cedist_comm']
      exact hR
    have hcomp := C.compare p.2 hy p.1 hR'
    change ENNReal.ofReal C.c₀ * cedist C.g C.Ω p.2 p.1 ≤ cedist (C.gm 0) C.Ω p.2 p.1 at hcomp
    rw [cedist_comm' C.g _ p.2 p.1, cedist_comm' (C.gm 0) _ p.2 p.1] at hcomp
    have hcomp' := ENNReal.toReal_mono hg₁.ne hcomp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal C.c₀_pos.le] at hcomp'
    have hd := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin.ne).2 hp
    rw [ENNReal.toReal_ofReal (by positivity)] at hd
    have hstep : C.c₀ * (C.dstar m / 2) < cdist (C.gm 0) C.Ω p.1 p.2 :=
      (mul_lt_mul_of_pos_left hd C.c₀_pos).trans_le hcomp'
    have hA' := (div_lt_iff₀ (mul_pos C.c₀_pos hd₀)).1 hA
    have hdepth : C.Cdepth < A * (C.c₀ * (C.dstar m / 2)) := by linarith only [hA']
    exact (C.depth p.2 hy).trans_lt (hdepth.trans (mul_lt_mul_of_pos_left hstep hAw))
  · apply Or.inl
    apply hcross
    have hA' := (div_lt_iff₀ (mul_pos C.c₀_pos hd₀)).1 hA
    have hprod := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hAw) (mul_pos C.c₀_pos hd₀).le
    have hdep : C.Cdepth < 0 := by linarith only [hA', hprod]
    by_contra hW
    have hnon : 0 ≤ C.psi0 p.2 := by
      simp only [Collar.psi0, sdist, hW, ite_false, one_mul]
      exact ENNReal.toReal_nonneg
    exact (not_lt_of_ge hnon) ((C.depth p.2 hy).trans_lt hdep)

/-- Cross membership persists along a short outgoing radial segment. -/
theorem cross_ray_mono (C : Collar n) {y u : E n} (hy : y ∈ C.Y) (hu : gIn C.g y u u = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 2 * C.R)
    (h : (ray C y u a, y) ∈ cross (C.Ω : Set (E n)) C.W) :
    (ray C y u b, y) ∈ cross (C.Ω : Set (E n)) C.W := by
  have hb0 := ha.trans_le hab
  have hbx := ray_mem_Ω C hy hu hb0.le hb
  have hbn := ray_ne C hy hu hb0 hb
  by_cases hW : y ∈ C.W
  · exact ⟨Or.inr ⟨hbx, hW⟩, hbn⟩
  · have haW : ray C y u a ∈ C.W := by
      rcases h.1 with h₁ | h₂
      · exact h₁.1
      · exact (hW h₂.2).elim
    exact ⟨Or.inl ⟨C.rays y hy hW u hu a b ha hab hb haW, C.Ωc_sub ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1⟩, hbn⟩

end LocalCalderon.Thm21.Geom
