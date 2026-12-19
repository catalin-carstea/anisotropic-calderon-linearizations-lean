module

public import Proof.LocalCalderon.GlobalN1NormalizedCollars
public import Proof.LocalCalderon.GlobalN1Principal
public import Proof.LocalCalderon.GlobalN1JetInduction
import Mathlib

/-! # Signed normal-block reads of a normalized collar -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Matrix
open LocalCalderon.Global LocalCalderon.Global.Cap
open scoped ContDiff Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "X" => ((Fin m → ℝ) × ℝ)
local notation "Cc" => 𝓘(ℝ, ℂ)

def normalMagneticBlock (a : Fin m → ℂ) : Fin (m + 1) → ℂ := Fin.cases 0 a

structure SignedNormalCollar (D : ProductBoundaryChart (m + 1) M) (g : Metric (m + 1) M)
    (A : Form (m + 1) M) (q : M → ℂ) (y₀ : F) where
  collar : Collar m
  positive : ∀ p : X, (collar.h p.1 p.2).PosDef
  r : ℝ
  hr : 0 < r
  ambient_sub : Metric.ball y₀ r ⊆ splitL (m + 1) ⁻¹' D.ambient
  gram_eq : EqOn (fun y => normalMetricBlock
    (collar.h ((plainCollar m).symm y).1 ((plainCollar m).symm y).2))
    (modelChartGramWithin g D) (Metric.ball y₀ r ∩ halfSpace (m + 1))
  magnetic_eq : EqOn (fun y => normalMagneticBlock
    (collar.a ((plainCollar m).symm y).1 ((plainCollar m).symm y).2))
    (modelChartMagneticWithin D A) (Metric.ball y₀ r ∩ halfSpace (m + 1))
  potential_eq : EqOn (fun y => collar.q ((plainCollar m).symm y).1 ((plainCollar m).symm y).2)
    (q ∘ modelChartInverse D) (Metric.ball y₀ r ∩ halfSpace (m + 1))

theorem exists_signedNormalCollar (D : ProductBoundaryChart (m + 1) M) (g : Metric (m + 1) M)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    {y₀ : F} (hy₀ : y₀ ∈ modelChartTarget D)
    (hG : ∀ y ∈ modelChartTarget D, modelChartGramWithin g D y 0 0 = 1 ∧
      ∀ i ≠ 0, modelChartGramWithin g D y 0 i = 0)
    (hA₀ : ∀ y ∈ modelChartTarget D, modelChartMagneticWithin D A y 0 = 0) :
    Nonempty (SignedNormalCollar D g A q y₀) := by
  obtain ⟨C, r, hr, hp, ht, he⟩ := exists_signed_collar D g hA hq hy₀
  let O : Set F := splitL (m + 1) ⁻¹' D.ambient
  have hO : IsOpen O := D.open_ambient.preimage (splitL (m + 1)).continuous
  have hyO : y₀ ∈ O := (modelChartTarget_eq D ▸ hy₀).1
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hO y₀ hyO
  have hbs := (Metric.ball_subset_ball (min_le_right r s)).trans hsub
  have hbr := Metric.ball_subset_ball (min_le_left r s) (x := y₀)
  have hyB {y : F} (hy : y ∈ Metric.ball y₀ (min r s) ∩ halfSpace (m + 1)) :
      y ∈ Metric.ball y₀ r ∩ range J := ⟨hbr hy.1, (C1.halfSpace_eq_range (n := m + 1)) ▸ hy.2⟩
  have hreads {y : F} (hy : y ∈ Metric.ball y₀ (min r s) ∩ halfSpace (m + 1)) :=
    he ((plainCollar m).symm y) (by rw [(plainCollar m).apply_symm_apply]; exact hyB hy)
  refine ⟨⟨C, hp, min r s, lt_min hr hs, hbs, ?_, ?_, ?_⟩⟩
  · intro y hy
    have hyT := ht (hyB hy)
    have he' := hreads hy
    rw [(plainCollar m).apply_symm_apply] at he'
    ext i j
    refine Fin.cases ?_ ?_ i
    · exact Fin.cases (hG y hyT).1.symm
        (fun b => ((hG y hyT).2 b.succ (Fin.succ_ne_zero b)).symm) j
    · intro a
      refine Fin.cases ?_ (he'.1 a) j
      have hs : modelChartGramWithin g D y 0 a.succ = modelChartGramWithin g D y a.succ 0 :=
        g.symm _ _ _
      exact (((hG y hyT).2 a.succ (Fin.succ_ne_zero a)).symm.trans hs)
  · intro y hy
    have he' := hreads hy
    rw [(plainCollar m).apply_symm_apply] at he'
    exact funext fun i => Fin.cases (hA₀ y (ht (hyB hy))).symm he'.2.1 i
  · intro y hy
    have he' := hreads hy
    rw [(plainCollar m).apply_symm_apply] at he'
    exact he'.2.2

namespace SignedNormalCollar

variable {D : ProductBoundaryChart (m + 1) M} {g : Metric (m + 1) M}
  {A : Form (m + 1) M} {q : M → ℂ}

def gram {center : F} (S : SignedNormalCollar D g A q center) (y : F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  normalMetricBlock (S.collar.h ((plainCollar m).symm y).1 ((plainCollar m).symm y).2)

theorem gram_posDef {center : F} (S : SignedNormalCollar D g A q center) (y : F) : (S.gram y).PosDef :=
  normalMetricBlock_posDef (S.positive ((plainCollar m).symm y))

theorem gram_smooth {center : F} (S : SignedNormalCollar D g A q center) (i j : Fin (m + 1)) :
    ContDiff ℝ ∞ (fun y => S.gram y i j) := by
  refine Fin.cases (Fin.cases contDiff_const (fun _ => contDiff_const) j) (fun a => ?_) i
  exact Fin.cases contDiff_const
    (fun b => (S.collar.h_smooth a b).comp (plainCollar m).symm.contDiff) j

def reads {center : F} (S : SignedNormalCollar D g A q center) : SignedMagneticReads D g A q center := by
  have hd : ContDiff ℝ ∞ (fun y => (S.gram y).det) := Normal.contDiff_det_of_entries S.gram_smooth
  have hpos (y : F) : 0 < (S.gram y).det := (S.gram_posDef y).det_pos
  have hSm (i j : Fin (m + 1)) : ContDiff ℝ ∞ (fun y => (S.gram y)⁻¹ i j) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact (hd.inv fun y => (hpos y).ne').mul (Normal.contDiff_adjugate_entry S.gram_smooth i j)
  exact {
    r := S.r
    hr := S.hr
    ambient_sub := S.ambient_sub
    density := fun y => Real.sqrt (S.gram y).det
    inverse := fun y => (S.gram y)⁻¹
    magnetic := fun y => normalMagneticBlock (S.collar.a ((plainCollar m).symm y).1 ((plainCollar m).symm y).2)
    potential := fun y => S.collar.q ((plainCollar m).symm y).1 ((plainCollar m).symm y).2
    density_smooth := hd.sqrt fun y => (hpos y).ne'
    density_pos := fun y => Real.sqrt_pos.mpr (hpos y)
    inverse_smooth := hSm
    inverse_symm := fun y i j => (congrArg (fun G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => G i j)
      (posDef_isSymm (S.gram_posDef y).inv)).symm
    magnetic_smooth := fun i => Fin.cases contDiff_const
      (fun a => (S.collar.a_smooth a).comp (plainCollar m).symm.contDiff) i
    potential_smooth := S.collar.q_smooth.comp (plainCollar m).symm.contDiff
    density_eq := fun y hy => congrArg (fun G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
      Real.sqrt G.det) (S.gram_eq hy)
    inverse_eq := fun y hy => congrArg Inv.inv (S.gram_eq hy)
    magnetic_eq := S.magnetic_eq
    potential_eq := S.potential_eq }

@[simp] theorem reads_density {center : F} (S : SignedNormalCollar D g A q center) (p : X) :
    S.reads.density (plainCollar m p) = WeightedJet.normalDensity (S.collar.h p.1 p.2) := by
  change Real.sqrt (S.gram (plainCollar m p)).det = _
  rw [gram, (plainCollar m).symm_apply_apply]
  congr 1
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [normalMetricBlock]
  rfl

theorem reads_inverse {center : F} (S : SignedNormalCollar D g A q center) (p : X) :
    S.reads.inverse (plainCollar m p) = normalMetricBlock (S.collar.h p.1 p.2)⁻¹ := by
  let H := S.collar.h p.1 p.2
  change (S.gram (plainCollar m p))⁻¹ = normalMetricBlock H⁻¹
  rw [gram, (plainCollar m).symm_apply_apply]
  obtain ⟨h0, h1, h2⟩ := inv_normalBlock (normalMetricBlock_posDef (S.positive p))
    (normalMetricBlock_zero_zero H) (normalMetricBlock_zero_succ H)
  ext i j
  refine Fin.cases (Fin.cases h0 (fun k => (h1 k).1) j) (fun a => ?_) i
  refine Fin.cases (h1 a).2 (fun b => ?_) j
  exact congrArg (fun G : Matrix (Fin m) (Fin m) ℝ => G a b) h2

end SignedNormalCollar

/-- The signed reads for the bilinear transpose keep the principal and electric
coefficients and reverse the magnetic form. -/
def SignedMagneticReads.transposeRead {D : ProductBoundaryChart (m + 1) M} {g : Metric (m + 1) M}
    {A : Form (m + 1) M} {q : M → ℂ} {center : F} (S : SignedMagneticReads D g A q center) :
    SignedMagneticReads D g (-A) q center where
  r := S.r
  hr := S.hr
  ambient_sub := S.ambient_sub
  density := S.density
  inverse := S.inverse
  magnetic := fun y => -S.magnetic y
  potential := S.potential
  density_smooth := S.density_smooth
  density_pos := S.density_pos
  inverse_smooth := S.inverse_smooth
  inverse_symm := S.inverse_symm
  magnetic_smooth := fun i => (S.magnetic_smooth i).neg
  potential_smooth := S.potential_smooth
  density_eq := S.density_eq
  inverse_eq := S.inverse_eq
  magnetic_eq := fun y hy => by
    change -S.magnetic y = -modelChartMagneticWithin D A y
    exact congrArg Neg.neg (S.magnetic_eq hy)
  potential_eq := S.potential_eq

end LocalCalderon.GlobalN1
