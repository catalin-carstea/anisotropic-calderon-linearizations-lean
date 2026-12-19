module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ENodeE3UCP
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology
variable {n : ℕ}

/-- The first error moment vanishes for every exterior centre, including exceptional slices. -/
theorem e3_mom1_vanishes_on_W (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂) (v : E n → ℂ) :
    ∀ y ∈ S.C.W, mom1 R₁ v y = 0 := by
  intro y hy
  unfold mom1
  have hzero : ∀ x, R₁ (x, y) = 0 := by
    intro x
    by_contra hne
    exact (h.1 (x,y) hne).2.1 hy
  simp [hzero]

/-- Two locally square-integrable very weak solutions with the same source and the same
    values on an open set agree throughout a connected domain. -/
theorem e3_equal_of_common_source (O : Opens (E n)) (hc : IsConnected (O : Set (E n)))
    (hn : 2 ≤ n) (L : Op n) (hL : L.Admissible O) (tr : Bool)
    (f g : E n → ℂ) (hf : L2Loc (O : Set (E n)) f) (hg : L2Loc (O : Set (E n)) g)
    (heq : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x => f x * (if tr then L.appT φ x else L.app φ x)) ∧
      Integrable (fun x => g x * (if tr then L.appT φ x else L.app φ x)) ∧
      (∫ x, f x * (if tr then L.appT φ x else L.app φ x)) =
        ∫ x, g x * (if tr then L.appT φ x else L.app φ x))
    (V : Set (E n)) (hV : IsOpen V) (hne : V.Nonempty) (hVO : V ⊆ O)
    (hfg : f =ᵐ[volume.restrict V] g) : f =ᵐ[volume.restrict (O : Set (E n))] g := by
  have hsub : L2Loc (O : Set (E n)) (fun x => f x - g x) := by
    intro K hKO hK
    exact (hf K hKO hK).sub (hg K hKO hK)
  have hv : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, (f x - g x) * (if tr then L.appT φ x else L.app φ x) = 0 := by
    intro φ hφ hφc hφs
    obtain ⟨hi, hj, he⟩ := heq φ hφ hφc hφs
    simp_rw [sub_mul]
    rw [integral_sub hi hj, he, sub_self]
  have hz : (fun x => f x - g x) =ᵐ[volume.restrict V] 0 := by
    filter_upwards [hfg] with x hx
    simp [hx]
  have h := very_weak_ucp hn O hc L hL tr (fun x => f x - g x) hsub hv V hV hne hVO hz
  filter_upwards [h] with x hx
  exact sub_eq_zero.mp hx

/-- A product of two locally L² quantities supported in a compact set is integrable. -/
theorem e3_integrable_product_on_compact (K : Set (P n)) (hK : IsCompact K)
    (f g : P n → ℂ) (hf : MemLp f 2 (volume.restrict K))
    (hg : MemLp g 2 (volume.restrict K)) (hs : ∀ p ∉ K, f p = 0) :
    Integrable (fun p => f p * g p) := by
  have hi : IntegrableOn (fun p => f p * g p) K := hf.integrable_mul hg
  have hi' := (integrable_indicator_iff hK.measurableSet).2 hi
  apply hi'.congr
  filter_upwards with p
  by_cases hp : p ∈ K
  · simp [hp]
  · simp [hp, hs p hp]

end LocalCalderon.Thm21.Geom
