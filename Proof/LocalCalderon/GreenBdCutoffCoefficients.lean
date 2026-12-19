module

public import Proof.LocalCalderon.GreenBdWeakCutoff
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.InteriorH2Setup
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open Set TopologicalSpace
open LocalCalderon.Thm21.Cross LocalCalderon.Thm21.PU
open scoped ContDiff

variable {n : ℕ}

/-- The transpose cutoff commutator has globally smooth coefficients supported
on the closed transition region. -/
theorem transpose_cutoff_coefficients {L : Op n} {Ω V : Opens (E n)} (hV : V ≤ Ω)
    (hL : L.Admissible Ω) {χ : E n → ℂ} (hχ : TestFn V χ)
    {S : Set (E n)} (hS : IsCompact S) (hSV : S ⊆ V)
    (h₁ : ∀ i, tsupport (d1 χ i) ⊆ S)
    (h₂ : ∀ i j, tsupport (d2 χ i j) ⊆ S) :
    ∃ (b : Fin n → E n → ℂ) (c : E n → ℂ),
      (∀ i, TestFn V (b i) ∧ tsupport (b i) ⊆ S) ∧
      (TestFn V c ∧ tsupport c ⊆ S) ∧
      ∀ φ, TestFn Ω φ → ∀ x,
        L.appT (fun z => χ z * φ z) x =
          χ x * L.appT φ x + (∑ i, b i x * d1 φ i x) + c x * φ x := by
  let T := Lt L
  let b : Fin n → E n → ℂ := fun i x =>
    -(∑ j, (T.a x i j + T.a x j i) * d1 χ j x)
  let c : E n → ℂ := fun x =>
    -(∑ i, ∑ j, T.a x i j * d2 χ i j x) + ∑ i, T.b x i * d1 χ i x
  have hT : T.Admissible Ω := Lt_admissible Ω.isOpen hL
  have hbs (i : Fin n) : tsupport (b i) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro x hx
    by_contra h
    exact hx (by simp [b, fun j => image_eq_zero_of_notMem_tsupport (fun hj => h (h₁ j hj))])
  have hcs : tsupport c ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro x hx
    by_contra h
    exact hx (by simp [c, fun j => image_eq_zero_of_notMem_tsupport (fun hj => h (h₁ j hj)),
      fun i j => image_eq_zero_of_notMem_tsupport (fun hij => h (h₂ i j hij))])
  have hbsmooth i : ContDiff ℝ ∞ (b i) := by
    apply IH.contDiff_of_ts Ω.isOpen _ ((hbs i).trans (hSV.trans hV))
    exact (ContDiffOn.sum fun j _ => ((hT.1 i j).add (hT.1 j i)).mul
      (IH.contDiff_d1_top hχ.1 j).contDiffOn).neg
  have hcsmooth : ContDiff ℝ ∞ c := by
    apply IH.contDiff_of_ts Ω.isOpen _ (hcs.trans (hSV.trans hV))
    exact ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hT.1 i j).mul
      (IH.contDiff_d1_top (IH.contDiff_d1_top hχ.1 j) i).contDiffOn).neg).add
      (ContDiffOn.sum fun i _ => (hT.2.1 i).mul (IH.contDiff_d1_top hχ.1 i).contDiffOn)
  refine ⟨b, c, fun i => ⟨⟨hbsmooth i, hS.of_isClosed_subset (isClosed_tsupport _) (hbs i),
    (hbs i).trans hSV⟩, hbs i⟩, ⟨⟨hcsmooth, hS.of_isClosed_subset (isClosed_tsupport _) hcs,
      hcs.trans hSV⟩, hcs⟩, ?_⟩
  intro φ hφ x
  have hφχ : TestFn Ω (fun z => χ z * φ z) :=
    ⟨hχ.1.mul hφ.1, hχ.2.1.mul_right, tsupport_mul_subset_right.trans hφ.2.2⟩
  by_cases hx : x ∈ Ω
  swap
  · rw [(app_appT_zero L (fun h => hx (hφχ.2.2 h))).2,
      (app_appT_zero L (fun h => hx (hφ.2.2 h))).2]
    have hb0 i : b i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hV (hSV (hbs i h))))
    have hc0 : c x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hV (hSV (hcs h))))
    simp [hb0, hc0]
  rw [Op.appT_eq L Ω.isOpen hL.1 hL.2.1 ((hφχ.1.of_le (by simp)).contDiffAt) hx,
    Op.appT_eq L Ω.isOpen hL.1 hL.2.1 ((hφ.1.of_le (by simp)).contDiffAt) hx]
  change T.app (fun z => χ z * φ z) x = χ x * T.app φ x + _ + _
  rw [app_mul_cutoff T ((hχ.1.of_le (by simp)).contDiffAt) ((hφ.1.of_le (by simp)).contDiffAt)]
  simp only [b, c, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    neg_mul]
  have hswap :
      (∑ i, ∑ j, T.a x i j * (d1 χ i x * d1 φ j x)) =
      (∑ i, ∑ j, T.a x j i * d1 χ j x * d1 φ i x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hswap]
  have hfirst : (∑ i, ∑ j, T.a x i j * (d1 χ j x * d1 φ i x)) =
      ∑ i, ∑ j, T.a x i j * d1 χ j x * d1 φ i x :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hzero : (∑ i, ∑ j, T.a x i j * (d2 χ i j x * φ x)) =
      ∑ i, ∑ j, T.a x i j * d2 χ i j x * φ x :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hlow : (∑ i, T.b x i * (d1 χ i x * φ x)) =
      ∑ i, T.b x i * d1 χ i x * φ x := Finset.sum_congr rfl fun i _ => by ring
  rw [hfirst, hzero, hlow]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have hswap' : (∑ i, ∑ j, d1 φ i x * T.a x j i * d1 χ j x) =
      ∑ i, ∑ j, T.a x j i * d1 χ j x * d1 φ i x :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hzero' : (∑ i, ∑ j, φ x * T.a x i j * d2 χ i j x) =
      ∑ i, ∑ j, T.a x i j * d2 χ i j x * φ x :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  ring_nf
  rw [hzero']
  ring

end LocalCalderon.Thm21.GB
