module

public import Mathlib
public import Proof.LocalCalderon.GlobalN1BBorel
public import Proof.LocalCalderon.GlobalN1Model

/-! # N1, group B3: normal Laplacian jets in model coordinates

`Lop` is the operator `c ↦ -Δ c + ρ c` written in boundary normal form.  `exists_flat_normal_jets`
solves the coefficient recursion `∂_t^{k+2} c = (lower jets)` by strong recursion, using the
Borel extension of `GlobalN1BBorel` to realize the jets; the key identity is
`Lop_jet_invariant` (`∂_t^k (L c) + ∂_t^{k+2} c` only sees the jets of `c` up to order `k+1`).
`collar_normal_laplacian_jets` is the statement for a `GlobalN1.Collar`.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false

namespace LocalCalderon.GlobalN1
namespace Normal
variable {d : ℕ}

/-- Normal partial derivative. -/
noncomputable def dt (G : (Fin d → ℝ) × ℝ → ℝ) : (Fin d → ℝ) × ℝ → ℝ :=
  fun p => fderiv ℝ G p (0, 1)

/-- Tangential partial derivative. -/
noncomputable def dx (i : Fin d) (G : (Fin d → ℝ) × ℝ → ℝ) : (Fin d → ℝ) × ℝ → ℝ :=
  fun p => fderiv ℝ G p (Pi.single i 1, 0)

section ops
variable {W : Set ((Fin d → ℝ) × ℝ)} (hW : IsOpen W)
include hW

theorem smoothW_fderiv_apply {G : (Fin d → ℝ) × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G W)
    (v : (Fin d → ℝ) × ℝ) : ContDiffOn ℝ ∞ (fun p => fderiv ℝ G p v) W :=
  (hG.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const

theorem smoothW_dt {G : (Fin d → ℝ) × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G W) :
    ContDiffOn ℝ ∞ (dt G) W := smoothW_fderiv_apply hW hG _

theorem smoothW_dx (i : Fin d) {G : (Fin d → ℝ) × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G W) :
    ContDiffOn ℝ ∞ (dx i G) W := smoothW_fderiv_apply hW hG _

theorem smoothW_iter_dt {G : (Fin d → ℝ) × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G W) (k : ℕ) :
    ContDiffOn ℝ ∞ (dt^[k] G) W := by
  induction k with
  | zero => simpa using hG
  | succ k ih => rw [Function.iterate_succ_apply']; exact smoothW_dt hW ih

theorem differentiableAt_of_smoothW {G : (Fin d → ℝ) × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G W)
    {p} (hp : p ∈ W) : DifferentiableAt ℝ G p :=
  (hG.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)

/-- Second derivatives commute at points of `W`. -/
theorem fderiv_fderiv_apply_symm {G : (Fin d → ℝ) × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G W) {p}
    (hp : p ∈ W) (v w : (Fin d → ℝ) × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ G q v) p w = fderiv ℝ (fun q => fderiv ℝ G q w) p v := by
  have hc : ContDiffAt ℝ ∞ G p := hG.contDiffAt (hW.mem_nhds hp)
  have hsym := hc.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hdiff : DifferentiableAt ℝ (fderiv ℝ G) p :=
    ((hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have e1 : ∀ u : (Fin d → ℝ) × ℝ,
      fderiv ℝ (fun q => fderiv ℝ G q u) p = fun w => fderiv ℝ (fderiv ℝ G) p w u := by
    intro u
    have := fderiv_clm_apply (c := fderiv ℝ G) (u := fun _ => u) (x := p) hdiff
      (differentiableAt_const u)
    ext w
    simp only [fderiv_fun_const, ContinuousLinearMap.comp_zero, zero_add] at this
    rw [show (fun q => fderiv ℝ G q u) = fun q => (fderiv ℝ G q) u from rfl, this]
    simp
  rw [e1 v, e1 w]
  exact (hsym v w).symm

theorem dt_dx_comm {G : (Fin d → ℝ) × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G W) (i : Fin d) {p}
    (hp : p ∈ W) : dt (dx i G) p = dx i (dt G) p :=
  fderiv_fderiv_apply_symm hW hG hp _ _



theorem dx_vanish_face (hF : ∀ x : Fin d → ℝ, (x, (0:ℝ)) ∈ W) {G : (Fin d → ℝ) × ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G W)
    (h0 : ∀ x, G (x, 0) = 0) (i : Fin d) (x : Fin d → ℝ) : dx i G (x, 0) = 0 := by
  have hd : HasFDerivAt G (fderiv ℝ G (x, 0)) (x, 0) :=
    (differentiableAt_of_smoothW hW hG (hF x)).hasFDerivAt
  have hγ : HasDerivAt (fun s : ℝ => (x + s • (Pi.single i (1:ℝ) : Fin d → ℝ), (0:ℝ)))
      (Pi.single i (1:ℝ), (0:ℝ)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => x + s • (Pi.single i (1:ℝ) : Fin d → ℝ))
        (Pi.single i (1:ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i (1:ℝ) : Fin d → ℝ)).const_add x
    exact h1.prodMk (hasDerivAt_const _ _)
  have h1 := hd.comp_hasDerivAt_of_eq (x := (0:ℝ)) hγ (by simp)
  have h2 : HasDerivAt (G ∘ fun s : ℝ => (x + s • (Pi.single i (1:ℝ) : Fin d → ℝ), (0:ℝ))) 0 0 := by
    have : (G ∘ fun s : ℝ => (x + s • (Pi.single i (1:ℝ) : Fin d → ℝ), (0:ℝ))) = fun _ => 0 :=
      funext fun s => h0 _
    rw [this]; exact hasDerivAt_const _ _
  exact h1.unique h2

theorem dt_add_eqOn {F G : (Fin d → ℝ) × ℝ → ℝ} (hF' : ContDiffOn ℝ ∞ F W)
    (hG : ContDiffOn ℝ ∞ G W) :
    EqOn (dt (fun q => F q + G q)) (fun q => dt F q + dt G q) W := fun p hp => by
  unfold dt
  rw [fderiv_fun_add (differentiableAt_of_smoothW hW hF' hp) (differentiableAt_of_smoothW hW hG hp)]
  rfl

theorem dt_sub_eqOn {F G : (Fin d → ℝ) × ℝ → ℝ} (hF' : ContDiffOn ℝ ∞ F W)
    (hG : ContDiffOn ℝ ∞ G W) :
    EqOn (dt (fun q => F q - G q)) (fun q => dt F q - dt G q) W := fun p hp => by
  unfold dt
  rw [fderiv_fun_sub (differentiableAt_of_smoothW hW hF' hp) (differentiableAt_of_smoothW hW hG hp)]
  rfl

theorem dt_mul_eqOn {F G : (Fin d → ℝ) × ℝ → ℝ} (hF' : ContDiffOn ℝ ∞ F W)
    (hG : ContDiffOn ℝ ∞ G W) :
    EqOn (dt (fun q => F q * G q)) (fun q => dt F q * G q + F q * dt G q) W := fun p hp => by
  unfold dt
  rw [fderiv_fun_mul (differentiableAt_of_smoothW hW hF' hp) (differentiableAt_of_smoothW hW hG hp)]
  show F p * (fderiv ℝ G p) (0, 1) + G p * (fderiv ℝ F p) (0, 1) = _
  ring

theorem dt_congr {F G : (Fin d → ℝ) × ℝ → ℝ} (h : EqOn F G W) : EqOn (dt F) (dt G) W :=
  fun p hp => by
    unfold dt
    rw [(Filter.eventuallyEq_of_mem (hW.mem_nhds hp) h).fderiv_eq]

theorem dx_sub_eqOn (i : Fin d) {F G : (Fin d → ℝ) × ℝ → ℝ} (hF' : ContDiffOn ℝ ∞ F W)
    (hG : ContDiffOn ℝ ∞ G W) :
    EqOn (dx i (fun q => F q - G q)) (fun q => dx i F q - dx i G q) W := fun p hp => by
  unfold dx
  rw [fderiv_fun_sub (differentiableAt_of_smoothW hW hF' hp) (differentiableAt_of_smoothW hW hG hp)]
  rfl

theorem dx_congr (i : Fin d) {F G : (Fin d → ℝ) × ℝ → ℝ} (h : EqOn F G W) :
    EqOn (dx i F) (dx i G) W :=
  fun p hp => by
    unfold dx
    rw [(Filter.eventuallyEq_of_mem (hW.mem_nhds hp) h).fderiv_eq]

theorem dtIter_congr {F G : (Fin d → ℝ) × ℝ → ℝ} (h : EqOn F G W) (k : ℕ) :
    EqOn (dt^[k] F) (dt^[k] G) W := by
  induction k generalizing F G with
  | zero => simpa using h
  | succ k ih => simpa only [Function.iterate_succ_apply] using ih (dt_congr hW h)

theorem dtIter_add {F G : (Fin d → ℝ) × ℝ → ℝ} (hF' : ContDiffOn ℝ ∞ F W)
    (hG : ContDiffOn ℝ ∞ G W) (k : ℕ) :
    EqOn (dt^[k] (fun q => F q + G q)) (fun q => dt^[k] F q + dt^[k] G q) W := by
  induction k generalizing F G with
  | zero => intro p _; simp
  | succ k ih =>
    intro p hp
    simp only [Function.iterate_succ_apply]
    rw [dtIter_congr hW (dt_add_eqOn hW hF' hG) k hp]
    exact ih (smoothW_dt hW hF') (smoothW_dt hW hG) hp

theorem dtIter_sub {F G : (Fin d → ℝ) × ℝ → ℝ} (hF' : ContDiffOn ℝ ∞ F W)
    (hG : ContDiffOn ℝ ∞ G W) (k : ℕ) :
    EqOn (dt^[k] (fun q => F q - G q)) (fun q => dt^[k] F q - dt^[k] G q) W := by
  induction k generalizing F G with
  | zero => intro p _; simp
  | succ k ih =>
    intro p hp
    simp only [Function.iterate_succ_apply]
    rw [dtIter_congr hW (dt_sub_eqOn hW hF' hG) k hp]
    exact ih (smoothW_dt hW hF') (smoothW_dt hW hG) hp

theorem iteratedDeriv_slice {G : (Fin d → ℝ) × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G W) (j : ℕ)
    (x : Fin d → ℝ) {t : ℝ} (ht : (x, t) ∈ W) :
    iteratedDeriv j (fun s => G (x, s)) t = (dt^[j] G) (x, t) := by
  induction j generalizing G t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hopen : IsOpen {s : ℝ | (x, s) ∈ W} :=
      hW.preimage (continuous_const.prodMk continuous_id)
    have hev : deriv (fun s => G (x, s)) =ᶠ[𝓝 t] fun s => dt G (x, s) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      have hd := differentiableAt_of_smoothW hW hG hs
      have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : Fin d → ℝ), (1 : ℝ)) s :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id s)
      exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq (x := s) h1 rfl).deriv
    rw [hev.iteratedDeriv_eq]
    exact ih (smoothW_dt hW hG) ht

end ops

/-- Normal-vanishing to order `m` along the face. -/
def Zr : ℕ → ((Fin d → ℝ) × ℝ → ℝ) → Prop
  | 0, G => ∀ x, G (x, 0) = 0
  | m + 1, G => (∀ x, G (x, 0) = 0) ∧ Zr m (dt G)

theorem dt_zero : dt (fun _ : (Fin d → ℝ) × ℝ => (0:ℝ)) = fun _ => 0 := by
  funext p; simp [dt]

theorem Zr_zero (m : ℕ) : Zr m (fun _ : (Fin d → ℝ) × ℝ => (0:ℝ)) := by
  induction m with
  | zero => intro x; rfl
  | succ m ih => exact ⟨fun x => rfl, by rw [dt_zero]; exact ih⟩

section zr
variable {W : Set ((Fin d → ℝ) × ℝ)} (hW : IsOpen W) (hF : ∀ x : Fin d → ℝ, (x, (0:ℝ)) ∈ W)
include hW hF

theorem Zr_mono (m : ℕ) : ∀ {G : (Fin d → ℝ) × ℝ → ℝ}, Zr (m + 1) G → Zr m G := by
  induction m with
  | zero => intro G h; exact h.1
  | succ m ih => intro G h; exact ⟨h.1, ih h.2⟩

theorem Zr_congr (m : ℕ) : ∀ {G H : (Fin d → ℝ) × ℝ → ℝ}, EqOn G H W → Zr m G → Zr m H := by
  induction m with
  | zero => intro G H h hG x; rw [← h (hF x)]; exact hG x
  | succ m ih =>
    intro G H h hG
    exact ⟨fun x => by rw [← h (hF x)]; exact hG.1 x, ih (dt_congr hW h) hG.2⟩

theorem Zr_add (m : ℕ) : ∀ {G H : (Fin d → ℝ) × ℝ → ℝ}, ContDiffOn ℝ ∞ G W →
    ContDiffOn ℝ ∞ H W → Zr m G → Zr m H → Zr m (fun q => G q + H q) := by
  induction m with
  | zero => intro G H _ _ hG hH x; simp [hG x, hH x]
  | succ m ih =>
    intro G H sG sH hG hH
    refine ⟨fun x => by simp [hG.1 x, hH.1 x], ?_⟩
    exact Zr_congr hW hF m (dt_add_eqOn hW sG sH).symm
      (ih (smoothW_dt hW sG) (smoothW_dt hW sH) hG.2 hH.2)

theorem Zr_mul (m : ℕ) : ∀ {f G : (Fin d → ℝ) × ℝ → ℝ}, ContDiffOn ℝ ∞ f W →
    ContDiffOn ℝ ∞ G W → Zr m G → Zr m (fun q => f q * G q) := by
  induction m with
  | zero => intro f G _ _ hG x; simp [hG x]
  | succ m ih =>
    intro f G sf sG hG
    refine ⟨fun x => by simp [hG.1 x], ?_⟩
    have h1 : Zr m (fun q => dt f q * G q) := ih (smoothW_dt hW sf) sG (Zr_mono hW hF m hG)
    have h2 : Zr m (fun q => f q * dt G q) := ih sf (smoothW_dt hW sG) hG.2
    exact Zr_congr hW hF m (dt_mul_eqOn hW sf sG).symm
      (Zr_add hW hF m ((smoothW_dt hW sf).mul sG) (sf.mul (smoothW_dt hW sG)) h1 h2)

theorem Zr_dx (i : Fin d) (m : ℕ) : ∀ {G : (Fin d → ℝ) × ℝ → ℝ}, ContDiffOn ℝ ∞ G W →
    Zr m G → Zr m (dx i G) := by
  induction m with
  | zero => intro G sG hG x; exact dx_vanish_face hW hF sG hG i x
  | succ m ih =>
    intro G sG hG
    refine ⟨fun x => dx_vanish_face hW hF sG hG.1 i x, ?_⟩
    have h1 : Zr m (dx i (dt G)) := ih (smoothW_dt hW sG) hG.2
    refine Zr_congr hW hF m ?_ h1
    intro p hp
    exact (dt_dx_comm hW sG i hp).symm

theorem Zr_sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → (Fin d → ℝ) × ℝ → ℝ)
    (hs : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) W) (hz : ∀ i ∈ s, Zr m (f i)) :
    ContDiffOn ℝ ∞ (fun q => ∑ i ∈ s, f i q) W ∧ Zr m (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using contDiffOn_const, Zr_zero m⟩
  | insert a s ha ih =>
    have := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      (fun i hi => hz i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact ⟨(hs a (Finset.mem_insert_self _ _)).add this.1,
      Zr_add hW hF m (hs a (Finset.mem_insert_self _ _)) this.1 (hz a (Finset.mem_insert_self _ _))
        this.2⟩

theorem Zr_iterate (m : ℕ) : ∀ {G : (Fin d → ℝ) × ℝ → ℝ}, Zr m G → ∀ x, (dt^[m] G) (x, 0) = 0 := by
  induction m with
  | zero => intro G h x; exact h x
  | succ m ih => intro G h x; rw [Function.iterate_succ_apply]; exact ih h.2 x

theorem Zr_of_iterate (m : ℕ) : ∀ {G : (Fin d → ℝ) × ℝ → ℝ},
    (∀ j ≤ m, ∀ x, (dt^[j] G) (x, 0) = 0) → Zr m G := by
  induction m with
  | zero => intro G h x; simpa using h 0 le_rfl x
  | succ m ih =>
    intro G h
    refine ⟨fun x => by simpa using h 0 (by omega) x, ih (fun j hj x => ?_)⟩
    rw [← Function.iterate_succ_apply]; exact h (j+1) (by omega) x

end zr

/-- Coefficients of the abstract operator `L c = -c_tt - γ c_t - ν⁻¹ ∑ ∂_i(β_ij ∂_j c) + ρ c`. -/
structure Coef (d : ℕ) where
  γ : (Fin d → ℝ) × ℝ → ℝ
  ν : (Fin d → ℝ) × ℝ → ℝ
  ρ : (Fin d → ℝ) × ℝ → ℝ
  β : Fin d → Fin d → (Fin d → ℝ) × ℝ → ℝ

/-- The operator `c ↦ -Δ c + ρ c` in boundary normal form (divergence form tangentially). -/
noncomputable def Lop (K : Coef d) (c : (Fin d → ℝ) × ℝ → ℝ) : (Fin d → ℝ) × ℝ → ℝ :=
  fun p => - dt (dt c) p - K.γ p * dt c p
    - (K.ν p)⁻¹ * ∑ i, ∑ j, dx i (fun q => K.β i j q * dx j c q) p + K.ρ p * c p

/-- Smoothness hypotheses on the coefficients near the face. -/
structure Coef.Good (K : Coef d) (W : Set ((Fin d → ℝ) × ℝ)) : Prop where
  open_W : IsOpen W
  face : ∀ x : Fin d → ℝ, (x, (0:ℝ)) ∈ W
  γ_smooth : ContDiffOn ℝ ∞ K.γ W
  ν_smooth : ContDiffOn ℝ ∞ K.ν W
  ν_ne : ∀ p ∈ W, K.ν p ≠ 0
  ρ_smooth : ContDiffOn ℝ ∞ K.ρ W
  β_smooth : ∀ i j, ContDiffOn ℝ ∞ (K.β i j) W

section lop
variable {K : Coef d} {W : Set ((Fin d → ℝ) × ℝ)} (hK : K.Good W)
include hK

theorem Lop_smooth {c : (Fin d → ℝ) × ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c W) :
    ContDiffOn ℝ ∞ (Lop K c) W := by
  have hW := hK.open_W
  have h1 := smoothW_dt hW hc
  have h2 := smoothW_dt hW h1
  have h3 : ContDiffOn ℝ ∞ (fun q => ∑ i, ∑ j, dx i (fun r => K.β i j r * dx j c r) q) W :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      smoothW_dx hW i ((hK.β_smooth i j).mul (smoothW_dx hW j hc))
  have h4 : ContDiffOn ℝ ∞ (fun q => (K.ν q)⁻¹) W := hK.ν_smooth.inv hK.ν_ne
  unfold Lop
  exact (((h2.neg).sub (hK.γ_smooth.mul h1)).sub (h4.mul h3)).add (hK.ρ_smooth.mul hc)

/-- If `d` vanishes to order `k+1` along the face, then `∂_t^k (L d) = -∂_t^{k+2} d` there. -/
theorem Lop_vanish {k : ℕ} {e : (Fin d → ℝ) × ℝ → ℝ} (he : ContDiffOn ℝ ∞ e W)
    (hz : ∀ j ≤ k + 1, ∀ x, (dt^[j] e) (x, 0) = 0) (x : Fin d → ℝ) :
    (dt^[k] (Lop K e)) (x, 0) = - (dt^[k + 2] e) (x, 0) := by
  have hW := hK.open_W
  have hF := hK.face
  have hZ : Zr (k + 1) e := Zr_of_iterate hW hF (k + 1) hz
  have hZ' : Zr k (dt e) := hZ.2
  have hZk : Zr k e := Zr_mono hW hF k hZ
  have hde := smoothW_dt hW he
  -- the three remainder terms
  have T1 : Zr k (fun q => (-K.γ q) * dt e q) := Zr_mul hW hF k hK.γ_smooth.neg hde hZ'
  have hdx : ∀ i j, ContDiffOn ℝ ∞ (fun r => K.β i j r * dx j e r) W := fun i j =>
    (hK.β_smooth i j).mul (smoothW_dx hW j he)
  have hdxz : ∀ i j, Zr (k+1) (fun r => K.β i j r * dx j e r) := fun i j =>
    Zr_mul hW hF (k+1) (hK.β_smooth i j) (smoothW_dx hW j he) (Zr_dx hW hF j (k+1) he hZ)
  have S1 : ∀ i ∈ (Finset.univ : Finset (Fin d)), ContDiffOn ℝ ∞
      (fun q => ∑ j, dx i (fun r => K.β i j r * dx j e r) q) W ∧
      Zr k (fun q => ∑ j, dx i (fun r => K.β i j r * dx j e r) q) := fun i _ =>
    let H := Zr_sum hW hF (Finset.univ : Finset (Fin d)) k
      (fun j => dx i (fun r => K.β i j r * dx j e r))
      (fun j _ => smoothW_dx hW i (hdx i j))
      (fun j _ => Zr_dx hW hF i k (hdx i j) (Zr_mono hW hF k (hdxz i j)))
    H
  have S2 := Zr_sum hW hF (Finset.univ : Finset (Fin d)) k
    (fun i => fun q => ∑ j, dx i (fun r => K.β i j r * dx j e r) q)
    (fun i hi => (S1 i hi).1) (fun i hi => (S1 i hi).2)
  have h4 : ContDiffOn ℝ ∞ (fun q => (K.ν q)⁻¹) W := hK.ν_smooth.inv hK.ν_ne
  have T2 : Zr k (fun q => (-(K.ν q)⁻¹) * ∑ i, ∑ j, dx i (fun r => K.β i j r * dx j e r) q) :=
    Zr_mul hW hF k h4.neg S2.1 S2.2
  have T3 : Zr k (fun q => K.ρ q * e q) := Zr_mul hW hF k hK.ρ_smooth he hZk
  have hsm1 : ContDiffOn ℝ ∞ (fun q => (-K.γ q) * dt e q) W := hK.γ_smooth.neg.mul hde
  have hsm2 : ContDiffOn ℝ ∞
      (fun q => (-(K.ν q)⁻¹) * ∑ i, ∑ j, dx i (fun r => K.β i j r * dx j e r) q) W :=
    h4.neg.mul S2.1
  have T12 := Zr_add hW hF k hsm1 hsm2 T1 T2
  have hD : Zr k (fun q => ((-K.γ q) * dt e q + (-(K.ν q)⁻¹) *
      ∑ i, ∑ j, dx i (fun r => K.β i j r * dx j e r) q) + K.ρ q * e q) :=
    Zr_add hW hF k (hsm1.add hsm2) (hK.ρ_smooth.mul he) T12 T3
  have hLe : ContDiffOn ℝ ∞ (Lop K e) W := Lop_smooth hK he
  have hdd : ContDiffOn ℝ ∞ (dt (dt e)) W := smoothW_dt hW hde
  have hEq : EqOn (fun q => Lop K e q + dt (dt e) q) (fun q => ((-K.γ q) * dt e q +
      (-(K.ν q)⁻¹) * ∑ i, ∑ j, dx i (fun r => K.β i j r * dx j e r) q) + K.ρ q * e q) W := by
    intro q _; simp only [Lop]; ring
  have hZsum : Zr k (fun q => Lop K e q + dt (dt e) q) := Zr_congr hW hF k hEq.symm hD
  have h0 := Zr_iterate hW hF k hZsum x
  rw [dtIter_add hW hLe hdd k (hF x)] at h0
  have hit : dt^[k] (dt (dt e)) = dt^[k + 2] e :=
    ((Function.iterate_succ_apply dt (k+1) e).trans (Function.iterate_succ_apply dt k (dt e))).symm
  beta_reduce at h0
  rw [hit] at h0
  linarith

end lop

section exist
variable {K : Coef d} {W : Set ((Fin d → ℝ) × ℝ)} (hK : K.Good W)
include hK

/-- `L` is additive (subtractive) on functions smooth near the face. -/
theorem Lop_sub {c c' : (Fin d → ℝ) × ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c W)
    (hc' : ContDiffOn ℝ ∞ c' W) :
    EqOn (Lop K (fun q => c q - c' q)) (fun q => Lop K c q - Lop K c' q) W := by
  have hW := hK.open_W
  intro p hp
  have e1 : EqOn (dt (fun q => c q - c' q)) (fun q => dt c q - dt c' q) W := dt_sub_eqOn hW hc hc'
  have e2 : dt (dt (fun q => c q - c' q)) p = dt (dt c) p - dt (dt c') p := by
    rw [dt_congr hW e1 hp]
    exact dt_sub_eqOn hW (smoothW_dt hW hc) (smoothW_dt hW hc') hp
  have e3 : ∀ i j, dx i (fun q => K.β i j q * dx j (fun q => c q - c' q) q) p =
      dx i (fun q => K.β i j q * dx j c q) p - dx i (fun q => K.β i j q * dx j c' q) p := by
    intro i j
    have h1 : EqOn (fun q => K.β i j q * dx j (fun q => c q - c' q) q)
        (fun q => K.β i j q * dx j c q - K.β i j q * dx j c' q) W := by
      intro q hq
      simp only
      rw [dx_sub_eqOn hW j hc hc' hq]; ring
    rw [dx_congr hW i h1 hp]
    exact dx_sub_eqOn hW i ((hK.β_smooth i j).mul (smoothW_dx hW j hc))
      ((hK.β_smooth i j).mul (smoothW_dx hW j hc')) hp
  have e4 : dt (fun q => c q - c' q) p = dt c p - dt c' p := e1 hp
  simp only [Lop]
  rw [e2, e4]
  simp only [e3, Finset.sum_sub_distrib]
  have : (c p - c' p) = c p - c' p := rfl
  ring

/-- The invariant `∂_t^k (L c) + ∂_t^{k+2} c` depends only on the jets of `c` up to order `k+1`. -/
theorem Lop_jet_invariant {c c' : (Fin d → ℝ) × ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c W)
    (hc' : ContDiffOn ℝ ∞ c' W) {k : ℕ}
    (hjet : ∀ j ≤ k + 1, ∀ x, (dt^[j] c) (x, 0) = (dt^[j] c') (x, 0)) (x : Fin d → ℝ) :
    (dt^[k] (Lop K c)) (x, 0) + (dt^[k + 2] c) (x, 0) =
      (dt^[k] (Lop K c')) (x, 0) + (dt^[k + 2] c') (x, 0) := by
  have hW := hK.open_W
  have hF := hK.face
  have hd : ContDiffOn ℝ ∞ (fun q => c q - c' q) W := hc.sub hc'
  have hz : ∀ j ≤ k + 1, ∀ x, (dt^[j] (fun q => c q - c' q)) (x, 0) = 0 := by
    intro j hj x
    rw [dtIter_sub hW hc hc' j (hF x)]
    simp [hjet j hj x]
  have h1 := Lop_vanish hK hd hz x
  rw [dtIter_congr hW (Lop_sub hK hc hc') k (hF x),
    dtIter_sub hW (Lop_smooth hK hc) (Lop_smooth hK hc') k (hF x),
    dtIter_sub hW hc hc' (k + 2) (hF x)] at h1
  simp only at h1
  linarith

/-- Borel extension chosen for a smooth family. -/
noncomputable def borelFun {d : ℕ} (b : ℕ → (Fin d → ℝ) → ℝ) (hb : ∀ i, ContDiff ℝ ∞ (b i)) :
    (Fin d → ℝ) × ℝ → ℝ :=
  Classical.choose (Borel.borel_parametric b hb)

omit hK in
theorem borelFun_contDiff (b : ℕ → (Fin d → ℝ) → ℝ) (hb : ∀ i, ContDiff ℝ ∞ (b i)) :
    ContDiff ℝ ∞ (borelFun b hb) := (Classical.choose_spec (Borel.borel_parametric b hb)).1

theorem borelFun_jet (b : ℕ → (Fin d → ℝ) → ℝ) (hb : ∀ i, ContDiff ℝ ∞ (b i)) (j : ℕ)
    (x : Fin d → ℝ) : (dt^[j] (borelFun b hb)) (x, 0) = b j x := by
  have := (Classical.choose_spec (Borel.borel_parametric b hb)).2 j x
  rw [← this]
  exact (iteratedDeriv_slice hK.open_W (borelFun_contDiff b hb).contDiffOn j x (hK.face x)).symm

/-- The recursion map: the next jet coefficient in terms of a smooth family. -/
noncomputable def Psi (K : Coef d) (k : ℕ) (b : ℕ → (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ := by
  classical
  exact if hb : ∀ i, ContDiff ℝ ∞ (b i) then
    fun x => (dt^[k] (Lop K (borelFun b hb))) (x, 0) + (dt^[k + 2] (borelFun b hb)) (x, 0)
  else fun _ => 0

theorem Psi_smooth (k : ℕ) {b : ℕ → (Fin d → ℝ) → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i)) :
    ContDiff ℝ ∞ (Psi K k b) := by
  have hW := hK.open_W
  have hFc := (borelFun_contDiff b hb).contDiffOn (s := W)
  have hline : ContDiff ℝ ∞ (fun x : Fin d → ℝ => (x, (0:ℝ))) := contDiff_id.prodMk contDiff_const
  have h1 : ContDiff ℝ ∞ (fun x : Fin d → ℝ => (dt^[k] (Lop K (borelFun b hb))) (x, 0)) :=
    (smoothW_iter_dt hW (Lop_smooth hK hFc) k).comp_contDiff hline hK.face
  have h2 : ContDiff ℝ ∞ (fun x : Fin d → ℝ => (dt^[k + 2] (borelFun b hb)) (x, 0)) :=
    (smoothW_iter_dt hW hFc (k + 2)).comp_contDiff hline hK.face
  unfold Psi
  rw [dif_pos hb]
  exact h1.add h2

/-- The jet coefficients, by strong recursion. -/
noncomputable def aSeq (K : Coef d) : ℕ → (Fin d → ℝ) → ℝ
  | 0 => fun _ => 1
  | 1 => fun _ => 0
  | k + 2 => Psi K k (fun i => if h : i < k + 2 then aSeq K i else fun _ => 0)
termination_by n => n
decreasing_by exact h

theorem aSeq_smooth : ∀ n, ContDiff ℝ ∞ (aSeq K n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [aSeq]; exact contDiff_const
    | 1, _ => rw [aSeq]; exact contDiff_const
    | k + 2, ih =>
      rw [aSeq]
      refine Psi_smooth hK k (fun i => ?_)
      by_cases h : i < k + 2
      · simp only [h, dif_pos]; exact ih i h
      · simp only [h, dif_neg, not_false_eq_true]; exact contDiff_const

/-- **B3** `normal_laplacian_jets`.  For the abstract normal-form operator
`L c = -c_tt - γ c_t - ν⁻¹ ∑ ∂_i(β_ij ∂_j c) + ρ c` there is a smooth `c` with `c = 1` and
`∂_t c = 0` on the face such that all normal jets of `L c` vanish on the face. -/
theorem exists_flat_normal_jets :
    ∃ c : (Fin d → ℝ) × ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ x, c (x, 0) = 1) ∧ (∀ x, dt c (x, 0) = 0) ∧
      ∀ k x, (dt^[k] (Lop K c)) (x, 0) = 0 := by
  have hW := hK.open_W
  have hA := aSeq_smooth hK
  set c := borelFun (aSeq K) hA with hc
  have hcs : ContDiff ℝ ∞ c := borelFun_contDiff _ hA
  have hjet : ∀ j x, (dt^[j] c) (x, 0) = aSeq K j x := fun j x => borelFun_jet hK _ hA j x
  refine ⟨c, hcs, fun x => by simpa [aSeq] using hjet 0 x, fun x => ?_, fun k x => ?_⟩
  · have := hjet 1 x
    simpa [aSeq] using this
  · set b : ℕ → (Fin d → ℝ) → ℝ := fun i => if h : i < k + 2 then aSeq K i else fun _ => 0 with hb
    have hbs : ∀ i, ContDiff ℝ ∞ (b i) := by
      intro i
      by_cases h : i < k + 2
      · simp only [hb, h, dif_pos]; exact hA i
      · simp only [hb, h, dif_neg, not_false_eq_true]; exact contDiff_const
    have hFs := borelFun_contDiff b hbs
    have hinv := Lop_jet_invariant hK (c := c) (c' := borelFun b hbs) hcs.contDiffOn hFs.contDiffOn
      (k := k) (fun j hj x => by
        rw [hjet j x, borelFun_jet hK b hbs j x]
        simp only [hb, show j < k + 2 by omega, dif_pos]) x
    have hpsi : Psi K k b x = aSeq K (k + 2) x := by
      conv_rhs => rw [aSeq]
    have hpsi' : Psi K k b x = (dt^[k] (Lop K (borelFun b hbs))) (x, 0) +
        (dt^[k + 2] (borelFun b hbs)) (x, 0) := by
      unfold Psi; rw [dif_pos hbs]
    rw [← hpsi', hpsi, ← hjet (k + 2) x] at hinv
    linarith

end exist

/-! ## Collar specialization -/

theorem contDiff_det_of_entries {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {M : α → Matrix (Fin d) (Fin d) ℝ} (h : ∀ i j, ContDiff ℝ ∞ (fun p => M p i j)) :
    ContDiff ℝ ∞ (fun p => (M p).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

theorem contDiff_adjugate_entry {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {M : α → Matrix (Fin d) (Fin d) ℝ} (h : ∀ i j, ContDiff ℝ ∞ (fun p => M p i j)) (i j : Fin d) :
    ContDiff ℝ ∞ (fun p => (M p).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_det_of_entries fun a b => ?_
  simp only [Matrix.updateRow_apply]
  by_cases ha : a = j
  · simp only [ha, if_true]
    by_cases hb : b = i
    · simp [hb, Pi.single_apply]; exact contDiff_const
    · simp [Pi.single_apply, hb]; exact contDiff_const
  · simp only [ha, if_false]; exact h a b

/-- The face neighbourhood on which `det h > 0`. -/
def domC (C : Collar d) : Set ((Fin d → ℝ) × ℝ) := {p | 0 < (C.h p.1 p.2).det}

theorem isOpen_domC (C : Collar d) : IsOpen (domC C) :=
  isOpen_lt continuous_const (Continuous.matrix_det (continuous_matrix fun i j =>
    (C.h_smooth i j).continuous))

theorem face_domC (C : Collar d) (x : Fin d → ℝ) : (x, (0:ℝ)) ∈ (domC C) :=
  (C.h_pos x 0 le_rfl).det_pos

theorem detC_smooth (C : Collar d) :
    ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ => (C.h p.1 p.2).det) :=
  contDiff_det_of_entries C.h_smooth

theorem volC_smoothOn (C : Collar d) :
    ContDiffOn ℝ ∞ (fun p : (Fin d → ℝ) × ℝ => C.vol p.1 p.2) (domC C) := fun p hp =>
  (((detC_smooth C).contDiffAt (x := p)).sqrt (ne_of_gt hp)).contDiffWithinAt

theorem volC_pos (C : Collar d) {p} (hp : p ∈ (domC C)) : 0 < C.vol p.1 p.2 :=
  Real.sqrt_pos.2 hp

theorem invC_smoothOn (C : Collar d) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun p : (Fin d → ℝ) × ℝ => (C.h p.1 p.2)⁻¹ i j) (domC C) := by
  intro p hp
  have hadj := contDiff_adjugate_entry (M := fun p : (Fin d → ℝ) × ℝ => C.h p.1 p.2)
    C.h_smooth i j
  have hdet := detC_smooth C
  have : ∀ q : (Fin d → ℝ) × ℝ, (C.h q.1 q.2)⁻¹ i j = ((C.h q.1 q.2).det)⁻¹ * (C.h q.1 q.2).adjugate i j := by
    intro q
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp
  simp only [this]
  exact ((hdet.contDiffAt.inv (ne_of_gt hp)).mul hadj.contDiffAt).contDiffWithinAt


/-- Coefficients of the Laplacian of a collar in normal form. -/
def collarCoef (C : Collar d) : Coef d where
  γ p := dt (fun q : (Fin d → ℝ) × ℝ => C.vol q.1 q.2) p / C.vol p.1 p.2
  ν p := C.vol p.1 p.2
  ρ p := (C.q p.1 p.2).re
  β i j p := C.vol p.1 p.2 * (C.h p.1 p.2)⁻¹ i j

/-- The Laplace--Beltrami operator of `g = dt² + h(x,t)` in the collar coordinates:
`Δ f = f_tt + (∂_t log vol) f_t + vol⁻¹ ∂_i (vol h^{ij} ∂_j f)`. -/
def lapC (C : Collar d) (F : (Fin d → ℝ) × ℝ → ℝ) : (Fin d → ℝ) × ℝ → ℝ := fun p =>
  dt (dt F) p + (dt (fun q : (Fin d → ℝ) × ℝ => C.vol q.1 q.2) p / C.vol p.1 p.2) * dt F p
    + (C.vol p.1 p.2)⁻¹ * ∑ i, ∑ j,
      dx i (fun q => C.vol q.1 q.2 * (C.h q.1 q.2)⁻¹ i j * dx j F q) p

theorem Lop_collarCoef (C : Collar d) (F : (Fin d → ℝ) × ℝ → ℝ) :
    Lop (collarCoef C) F = fun p => - lapC C F p + (C.q p.1 p.2).re * F p := by
  funext p
  simp only [Lop, lapC, collarCoef]
  ring

theorem collarCoef_good (C : Collar d) : (collarCoef C).Good (domC C) where
  open_W := isOpen_domC C
  face := face_domC C
  γ_smooth := by
    have hv := volC_smoothOn C
    exact (smoothW_dt (isOpen_domC C) hv).div hv (fun p hp => (volC_pos C hp).ne')
  ν_smooth := volC_smoothOn C
  ν_ne := fun p hp => (volC_pos C hp).ne'
  ρ_smooth := (Complex.reCLM.contDiff.comp C.q_smooth).contDiffOn
  β_smooth := fun i j => (volC_smoothOn C).mul (invC_smoothOn C i j)

/-- **B3** `normal_laplacian_jets` for a collar `C`.  There is a smooth `c` with `c = 1` and
`∂_t c = 0` on the face such that every normal derivative of `-Δ_C c + (Re q) c` vanishes on the
face `t = 0`. -/
theorem collar_normal_laplacian_jets (C : Collar d) :
    ∃ c : (Fin d → ℝ) × ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ x, c (x, 0) = 1) ∧
      (∀ x, deriv (fun t => c (x, t)) 0 = 0) ∧
      ∀ (k : ℕ) (x : Fin d → ℝ),
        iteratedDeriv k (fun t => - lapC C c (x, t) + (C.q x t).re * c (x, t)) 0 = 0 := by
  have hK := collarCoef_good C
  obtain ⟨c, hc, h1, h2, h3⟩ := exists_flat_normal_jets hK
  refine ⟨c, hc, h1, fun x => ?_, fun k x => ?_⟩
  · have := iteratedDeriv_slice hK.open_W hc.contDiffOn 1 x (hK.face x)
    simpa [iteratedDeriv_one, h2 x] using this
  · have e : (fun t => - lapC C c (x, t) + (C.q x t).re * c (x, t)) =
        fun t => Lop (collarCoef C) c (x, t) := by
      funext t; rw [Lop_collarCoef]
    rw [e, iteratedDeriv_slice hK.open_W (Lop_smooth hK hc.contDiffOn) k x (hK.face x)]
    exact h3 k x

end Normal
end LocalCalderon.GlobalN1
