module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.ProductUCPTranspose
public import Proof.LocalCalderon.PropGermInterp
import Mathlib

/-! C2 for the two factors: normalising `L.a = κ g⁻¹` to `g⁻¹` (and passing to the transpose for
the `y`-factor) reduces to `interp_cutoff`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PG
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ContDiff

variable {n : ℕ}

/-! ## Normalising the principal part -/

theorem admissible_mono {L : Op n} {U V : Set (E n)} (hL : L.Admissible U) (hVU : V ⊆ U) :
    L.Admissible V := by
  obtain ⟨ha, hb, hc, κ, m, hκ, hκ0, hm, ham⟩ := hL
  exact ⟨fun i k => (ha i k).mono hVU, fun i => (hb i).mono hVU,
    fun K hK hKc => hc K (hK.trans hVU) hKc, κ, m, hκ.mono hVU, fun x hx => hκ0 x (hVU hx),
    ⟨fun i k => (hm.1 i k).mono hVU, fun x hx => hm.2 x (hVU hx)⟩, fun x hx => ham x (hVU hx)⟩

theorem smoothElliptic_mono {U V : Set (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) (hVU : V ⊆ U) : SmoothElliptic V g :=
  ⟨fun i k => (hg.1 i k).mono hVU, fun x hx => hg.2 x (hVU hx)⟩

/-- The conformal factor in `L.a = κ g⁻¹` is smooth and nonvanishing. -/
theorem kappa_smooth {L : Op n} {U : Set (E n)} (hL : L.Admissible U)
    {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : SmoothElliptic U g) {κ : E n → ℂ}
    (hpr : ∀ x ∈ U, L.a x = κ x • cplx (g x)⁻¹) (i₀ : Fin n) :
    ContDiffOn ℝ ∞ κ U ∧ ∀ x ∈ U, κ x ≠ 0 := by
  have hn : (n : ℂ) ≠ 0 := by
    have : 0 < n := Fin.pos i₀
    exact_mod_cast this.ne'
  have key : ∀ x ∈ U, ∑ i, ∑ j, L.a x i j * (g x j i : ℂ) = κ x * n := by
    intro x hx
    have hdet : IsUnit (g x).det := (hg.2 x hx).det_pos.ne'.isUnit
    have h1 : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul _ hdet
    have h2 : ∀ i, ∑ j, (g x)⁻¹ i j * g x j i = 1 := fun i => by
      have := congrFun (congrFun h1 i) i
      rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [hpr x hx]
    simp only [Matrix.smul_apply, cplx, Matrix.map_apply, smul_eq_mul]
    calc ∑ i, ∑ j, κ x * ((g x)⁻¹ i j : ℂ) * (g x j i : ℂ)
        = κ x * ∑ i, ((∑ j, (g x)⁻¹ i j * g x j i : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = κ x * n := by simp [h2]
  refine ⟨?_, fun x hx => ?_⟩
  · have hs : ContDiffOn ℝ ∞ (fun x => (∑ i, ∑ j, L.a x i j * (g x j i : ℂ)) / n) U := by
      refine ContDiffOn.div_const ?_ _
      refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hL.1 i j).mul ?_
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hg.1 j i)
    refine hs.congr fun x hx => ?_
    rw [key x hx, mul_div_cancel_right₀ _ hn]
  · intro h0
    obtain ⟨-, -, -, κa, m, -, hκa0, hm, ham⟩ := hL
    have hA := congrFun (congrFun (ham x hx) i₀) i₀
    rw [hpr x hx, h0, zero_smul] at hA
    simp only [Matrix.zero_apply, Matrix.smul_apply, cplx, Matrix.map_apply, smul_eq_mul] at hA
    have hd : 0 < m x i₀ i₀ := (hm.2 x hx).diag_pos
    have : (m x i₀ i₀ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    exact mul_ne_zero (hκa0 x hx) this hA.symm

theorem nrm_admissible {L : Op n} {U : Set (E n)} (hL : L.Admissible U) {κ : E n → ℂ}
    (hκ : ContDiffOn ℝ ∞ κ U) (hκ0 : ∀ x ∈ U, κ x ≠ 0) : (PU.Nrm κ L).Admissible U := by
  obtain ⟨ha, hb, hc, κa, m, hκa, hκa0, hm, ham⟩ := hL
  refine ⟨fun i k => ?_, fun i => (hκ.inv hκ0).mul (hb i), PU.LInfLoc.cmul hc (hκ.inv hκ0).continuousOn,
    fun x => (κ x)⁻¹ * κa x, m, (hκ.inv hκ0).mul hκa,
    fun x hx => mul_ne_zero (inv_ne_zero (hκ0 x hx)) (hκa0 x hx), hm, fun x hx => ?_⟩
  · simpa [PU.Nrm, Matrix.smul_apply] using (hκ.inv hκ0).mul (ha i k)
  · simp only [PU.Nrm, ham x hx, smul_smul]

theorem nrm_a {L : Op n} {U : Set (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ} {κ : E n → ℂ}
    (hpr : ∀ x ∈ U, L.a x = κ x • cplx (g x)⁻¹) (hκ0 : ∀ x ∈ U, κ x ≠ 0) :
    ∀ x ∈ U, (PU.Nrm κ L).a x = cplx (g x)⁻¹ := fun x hx => by
  simp only [PU.Nrm, hpr x hx, smul_smul, inv_mul_cancel₀ (hκ0 x hx), one_smul]

theorem interp_of_imp {T T' : (E n → ℂ) → E n → ℂ} {Ω S O : Set (E n)} {σ : ℝ}
    (h : ∀ w, L2Sol T Ω w → L2Sol T' Ω w) (hI : Interp T' Ω S O σ) : Interp T Ω S O σ := by
  obtain ⟨C, hC⟩ := hI
  exact ⟨C, fun w hw => hC w (h w hw)⟩

theorem l2sol_nrm {L : Op n} {Ω : Opens (E n)} {κ : E n → ℂ} (hκ : ContDiffOn ℝ ∞ κ Ω)
    (hκ0 : ∀ x ∈ Ω, κ x ≠ 0) {w : E n → ℂ} (hw : L2Sol L.appT Ω w) :
    L2Sol (PU.Nrm κ L).appT Ω w := by
  refine ⟨hw.1, fun φ hφ hφc hφs => ?_⟩
  rw [PU.Nrm_appT]
  have hts : tsupport (fun z => (κ z)⁻¹ * φ z) ⊆ tsupport φ := tsupport_mul_subset_right
  exact hw.2 _ (PU.contDiff_inv_mul Ω.isOpen hκ hκ0 hφ hφs)
    (IsCompact.of_isClosed_subset hφc (isClosed_tsupport _) hts) (hts.trans hφs)

theorem l2sol_lt {L : Op n} {Ω : Opens (E n)} (hL : L.Admissible Ω) {w : E n → ℂ}
    (hw : L2Sol L.app Ω w) : L2Sol (PU.Lt L).appT Ω w := by
  refine ⟨hw.1, fun φ hφ hφc hφs => ?_⟩
  rw [show (PU.Lt L).appT φ = L.app φ from
    funext (PU.Op.appT_Lt L Ω.isOpen hL.1 hL.2.1 hφ hφs)]
  exact hw.2 φ hφ hφc hφs

/-- The data of a cut-off adapted to a weight (hypotheses of `interp_cutoff`). -/
structure CutData (g : E n → Matrix (Fin n) (Fin n) ℝ) (ψ χ : E n → ℝ)
    (Ω K Sc O S : Set (E n)) (bbot bO btop : ℝ) : Prop where
  hψ : ContDiff ℝ ∞ ψ
  hχ : ContDiff ℝ ∞ χ
  hK : IsCompact K
  hKΩ : K ⊆ Ω
  hχK : tsupport χ ⊆ K
  hstrict : ∀ x ∈ K, StrictAt g ψ x
  hO : IsOpen O
  hOΩ : O ⊆ Ω
  hSc : IsCompact Sc
  hS : IsOpen S
  hSΩ : S ⊆ Ω
  hScS : Sc ⊆ S
  h1 : bbot < bO
  h2 : bO < btop
  hχO : ∀ x ∈ O, χ x = 1
  hψO : ∀ x ∈ O, bO ≤ ψ x
  hψK : ∀ x ∈ K, ψ x ≤ btop
  hcut : ∀ x ∈ K, x ∉ Sc → bbot < ψ x → fderiv ℝ χ x = 0 ∧ fderiv ℝ (fderiv ℝ χ) x = 0

/-- C2 for the `x`-factor (operator `L.appT`). -/
theorem interp_x {L : Op n} {U : Set (E n)} (hL : L.Admissible U)
    {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : SmoothElliptic U g) {κ : E n → ℂ}
    (hpr : ∀ x ∈ U, L.a x = κ x • cplx (g x)⁻¹) (i₀ : Fin n) {Ω : Opens (E n)}
    (hΩU : (Ω : Set (E n)) ⊆ U) {ψ χ : E n → ℝ} {K Sc O S : Set (E n)} {bbot bO btop : ℝ}
    (hc : CutData g ψ χ Ω K Sc O S bbot bO btop) :
    Interp L.appT Ω S O ((bO - bbot) / (btop - bbot)) := by
  obtain ⟨hκ, hκ0⟩ := kappa_smooth hL hg hpr i₀
  have hκΩ := hκ.mono hΩU
  have hκ0Ω : ∀ x ∈ (Ω : Set (E n)), κ x ≠ 0 := fun x hx => hκ0 x (hΩU hx)
  refine interp_of_imp (fun w hw => l2sol_nrm hκΩ hκ0Ω hw) ?_
  exact interp_cutoff (nrm_admissible (admissible_mono hL hΩU) hκΩ hκ0Ω)
    (smoothElliptic_mono hg hΩU) (fun x hx => nrm_a hpr hκ0 x (hΩU hx)) hc.hψ hc.hχ hc.hK
    hc.hKΩ hc.hχK hc.hstrict hc.hO hc.hOΩ hc.hSc hc.hS hc.hSΩ hc.hScS hc.h1 hc.h2 hc.hχO
    hc.hψO hc.hψK hc.hcut

/-- C2 for the `y`-factor (operator `L.app`). -/
theorem interp_y {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : SmoothElliptic U g) {κ : E n → ℂ}
    (hpr : ∀ x ∈ U, L.a x = κ x • cplx (g x)⁻¹) (i₀ : Fin n) {Ω : Opens (E n)}
    (hΩU : (Ω : Set (E n)) ⊆ U) {ψ χ : E n → ℝ} {K Sc O S : Set (E n)} {bbot bO btop : ℝ}
    (hc : CutData g ψ χ Ω K Sc O S bbot bO btop) :
    Interp L.app Ω S O ((bO - bbot) / (btop - bbot)) := by
  refine interp_of_imp (fun w hw => l2sol_lt (admissible_mono hL hΩU) hw) ?_
  exact interp_x (PU.Lt_admissible U.isOpen hL) hg (L := PU.Lt L) hpr i₀ hΩU hc

end LocalCalderon.Thm21.PG
