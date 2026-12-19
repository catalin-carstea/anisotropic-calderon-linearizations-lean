module

public import Proof.LocalCalderon.GlobalN1SignedLaplace
public import Proof.LocalCalderon.GlobalN1BNormal
import Proof.LocalCalderon.GlobalN1Principal

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1
open Set Filter Matrix LocalCalderon.GlobalN1.Normal
open LocalCalderon.Global.Cap
open scoped ContDiff Manifold Topology

/-- Tangential coordinates for the Borel recursion followed by the collar height. -/
def normalCollarCoordinates (m : ℕ) : ((Fin m → ℝ) × ℝ) ≃L[ℝ] E (m + 1) :=
  (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans (euclideanCollar m)

private theorem normalCollarCoordinates_normal (m : ℕ) :
    normalCollarCoordinates m (0, 1) = axis 0 := by
  rw [← euclideanCollar_axis_normal m]
  rfl

private theorem normalCollarCoordinates_tangent {m : ℕ} (i : Fin m) :
    normalCollarCoordinates m (Pi.single i 1, 0) = axis i.succ := by
  rw [← euclideanCollar_axis_tangent i]
  rfl

private theorem normalCollarCoordinates_fderiv {m : ℕ} {f : E (m + 1) → ℝ}
    {p : (Fin m → ℝ) × ℝ} (hf : DifferentiableAt ℝ f (normalCollarCoordinates m p))
    (v : (Fin m → ℝ) × ℝ) :
    fderiv ℝ (f ∘ normalCollarCoordinates m) p v =
      fderiv ℝ f (normalCollarCoordinates m p) (normalCollarCoordinates m v) :=
  congrArg (fun L => L v)
    (hf.hasFDerivAt.comp p (normalCollarCoordinates m).hasFDerivAt).fderiv

private theorem signedLaplace_eq_lapC {m : ℕ}
    (S : Collar m) {G : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {C : E (m + 1) → ℝ} {O : Set (E (m + 1))} (hO : IsOpen O)
    (hP : ∀ y ∈ O, (G y).PosDef)
    (h00 : ∀ y ∈ O, G y 0 0 = 1)
    (h0i : ∀ y ∈ O, ∀ i : Fin m, G y 0 i.succ = 0)
    (hT : ∀ p, normalCollarCoordinates m p ∈ O →
      (G (normalCollarCoordinates m p)).submatrix Fin.succ Fin.succ = S.h p.1 p.2)
    (hC : ContDiffOn ℝ ∞ C O)
    {p : (Fin m → ℝ) × ℝ} (hp : normalCollarCoordinates m p ∈ O) :
    signedLaplace G C (normalCollarCoordinates m p) =
      lapC S (C ∘ normalCollarCoordinates m) p := by
  let e := normalCollarCoordinates m
  let U := e ⁻¹' O
  let F := C ∘ e
  let V (q : (Fin m → ℝ) × ℝ) := S.vol q.1 q.2
  let T (i j : Fin m) (q : (Fin m → ℝ) × ℝ) :=
    V q * (S.h q.1 q.2)⁻¹ i j * dx j F q
  have hU : IsOpen U := hO.preimage e.continuous
  have hsub : U ⊆ domC S := by
    intro q hq
    change 0 < (S.h q.1 q.2).det
    rw [show S.h q.1 q.2 = (G (e q)).submatrix Fin.succ Fin.succ from (hT q hq).symm]
    exact ((hP (e q) hq).submatrix (Fin.succ_injective m)).det_pos
  have hVol (q : (Fin m → ℝ) × ℝ) (hq : q ∈ U) : Real.sqrt (G (e q)).det = V q := by
    have hdet : (G (e q)).det = (S.h q.1 q.2).det := by
      rw [← hT q hq, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp [h00 (e q) hq, h0i (e q) hq, e]
    rw [hdet]
    rfl
  have hF : ContDiffOn ℝ ∞ F U := hC.comp e.contDiff.contDiffOn (fun _ hq => hq)
  have hDiffC (q : (Fin m → ℝ) × ℝ) (hq : q ∈ U) : DifferentiableAt ℝ C (e q) :=
    (hC.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)
  have hdt (q : (Fin m → ℝ) × ℝ) (hq : q ∈ U) :
      fderiv ℝ C (e q) (axis 0) = dt F q := by
    rw [dt, normalCollarCoordinates_fderiv (hDiffC q hq), normalCollarCoordinates_normal]
  have hdx (q : (Fin m → ℝ) × ℝ) (hq : q ∈ U) (j : Fin m) :
      fderiv ℝ C (e q) (axis j.succ) = dx j F q := by
    rw [dx, normalCollarCoordinates_fderiv (hDiffC q hq), normalCollarCoordinates_tangent]
  have hflux0 (q : (Fin m → ℝ) × ℝ) (hq : q ∈ U) :
      signedLaplaceFlux G C 0 (e q) = V q * dt F q := by
    obtain ⟨hz, hm, _⟩ := inv_normalBlock (hP (e q) hq) (h00 (e q) hq) (h0i (e q) hq)
    simp [signedLaplaceFlux, hVol q hq, Fin.sum_univ_succ, hz, fun i => (hm i).1, hdt q hq]
  have hfluxT (i : Fin m) (q : (Fin m → ℝ) × ℝ) (hq : q ∈ U) :
      signedLaplaceFlux G C i.succ (e q) = ∑ j, T i j q := by
    obtain ⟨_, hm, hI⟩ := inv_normalBlock (hP (e q) hq) (h00 (e q) hq) (h0i (e q) hq)
    rw [hT q hq] at hI
    have hi (j : Fin m) := congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => A i j) hI
    simp only [submatrix_apply] at hi
    simp only [signedLaplaceFlux, hVol q hq, Fin.sum_univ_succ, (hm i).2, zero_mul,
      zero_add, hdx q hq, hi, T, Finset.mul_sum, mul_assoc]
  have hV : ContDiffOn ℝ ∞ V U := (volC_smoothOn S).mono hsub
  have hdtF : ContDiffOn ℝ ∞ (dt F) U := smoothW_dt hU hF
  have hT' (i j : Fin m) : ContDiffOn ℝ ∞ (T i j) U :=
    (hV.mul ((invC_smoothOn S i j).mono hsub)).mul (smoothW_dx hU j hF)
  have hderiv {f : E (m + 1) → ℝ} {f' : ((Fin m → ℝ) × ℝ) → ℝ}
      (hf : EqOn (f ∘ e) f' U) (hf' : ContDiffOn ℝ ∞ f' U)
      (v : (Fin m → ℝ) × ℝ) :
      fderiv ℝ f (e p) (e v) = fderiv ℝ f' p v := by
    have hf'D := (hf'.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hs : f =ᶠ[𝓝 (e p)] f' ∘ e.symm := by
      filter_upwards [hO.mem_nhds hp] with y hy
      have hys : e.symm y ∈ U := by simpa [U] using hy
      simpa only [Function.comp_apply, e.apply_symm_apply] using hf hys
    have hcomp := hf'D.hasFDerivAt.comp (e p) e.symm.hasFDerivAt
    rw [hs.fderiv_eq, hcomp.fderiv]
    simp
  have hD0 : fderiv ℝ (signedLaplaceFlux G C 0) (e p) (axis 0) =
      V p * dt (dt F) p + dt V p * dt F p := by
    rw [← normalCollarCoordinates_normal m, hderiv (f := signedLaplaceFlux G C 0) (f' := fun q => V q * dt F q) (fun q hq => hflux0 q hq) (hV.mul hdtF)]
    have h1 := (hV.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have h2 := (hdtF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    change fderiv ℝ (V * dt F) p (0, 1) = _
    rw [(h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv]
    simp [dt, mul_comm]
  have hDT (i : Fin m) : fderiv ℝ (signedLaplaceFlux G C i.succ) (e p) (axis i.succ) =
      ∑ j, dx i (T i j) p := by
    rw [← normalCollarCoordinates_tangent i,
      hderiv (f := signedLaplaceFlux G C i.succ) (f' := fun q => ∑ j, T i j q) (fun q hq => hfluxT i q hq) (ContDiffOn.sum fun j _ => hT' i j)]
    have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) (fun j _ =>
      ((hT' i j).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp) |>.hasFDerivAt)
    rw [hsum.fderiv]
    simp [dx]
  have hpos : 0 < V p := volC_pos S (hsub hp)
  change signedLaplace G C (e p) = lapC S F p
  unfold signedLaplace lapC
  rw [Fin.sum_univ_succ, hD0, hVol p hp]
  simp only [hDT, T, V] at *
  field_simp


/-- The actual Laplacian in an orthogonal unit normal chart agrees with the
operator used to construct the conformal factor by normal-jet recursion. -/
theorem normalized_chart_laplace {m : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (D : ProductBoundaryChart (m + 1) M) (g : Metric (m + 1) M)
    {c : M → ℝ} (hc : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ c)
    (S : Collar m)
    {G : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {C : E (m + 1) → ℝ} {O : Set (E (m + 1))} (hO : IsOpen O)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) O)
    (hP : ∀ y ∈ O, (G y).PosDef)
    (hGe : EqOn G (modelChartGramWithin g D) (O ∩ modelChartTarget D))
    (h00 : ∀ y ∈ O, G y 0 0 = 1)
    (h0i : ∀ y ∈ O, ∀ i : Fin m, G y 0 i.succ = 0)
    (hT : ∀ p, normalCollarCoordinates m p ∈ O →
      (G (normalCollarCoordinates m p)).submatrix Fin.succ Fin.succ = S.h p.1 p.2)
    (hC : ContDiffOn ℝ ∞ C O)
    (hCe : EqOn C (c ∘ modelChartInverse D) (O ∩ modelChartTarget D))
    {p : (Fin m → ℝ) × ℝ} (hp : normalCollarCoordinates m p ∈ O ∩ modelChartTarget D) :
    laplace g c (modelChartInverse D (normalCollarCoordinates m p)) =
      lapC S (C ∘ normalCollarCoordinates m) p :=
  (signed_chart_laplace D g hc hO hG hP hGe hC hCe hp).trans
    (signedLaplace_eq_lapC S hO hP h00 h0i hT hC hp.1)

end LocalCalderon.GlobalN1
