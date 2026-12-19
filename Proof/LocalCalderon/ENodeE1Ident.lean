module
public import Proof.LocalCalderon.ENodeE1Comm
public import Proof.LocalCalderon.ENodeE1Reg
import Mathlib

/-! # E1 support: the commutator identity for a cut-off weak solution

For an operator `T = e12J A b σ + c` along the directions `σ`, a cutoff `Θ` smooth on an open `V`
and locally constant off a set `D`, and `H` with weak derivative `DH` on an open `O ⊇ D`:
`∫ Θ H Tφ = ∫ H T(Θφ) + ∫ F φ` with `F = -∑ₖ Wₖ ∂ₖH - (∑ₖ ∂ₖWₖ + V) H` (`e12_ident`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.PU
open scoped ContDiff Topology

variable {n : ℕ}

/-- The commutator error `F = -∑ₖ Wₖ ∂ₖH - (∑ₖ ∂ₖWₖ + V) H`. -/
def e12F (A : P n → Matrix (Fin n) (Fin n) ℂ) (b : P n → Fin n → ℂ) (σ : Fin n → Fin n ⊕ Fin n)
    (Θ H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) (p : P n) : ℂ :=
  -(∑ k, e12W A Θ σ k p * DH p (dirv (σ k))) -
    (∑ k, pd (e12W A Θ σ k) (σ k) p + e12V A b Θ σ p) * H p

theorem e12_contDiff_mul {V : Set (P n)} (hV : IsOpen V) {f φ : P n → ℂ}
    (hf : ContDiffOn ℝ ∞ f V) (hφ : ContDiff ℝ ∞ φ) (hφV : tsupport φ ⊆ V) :
    ContDiff ℝ ∞ (fun q => f q * φ q) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ V
  · exact (hf.contDiffAt (hV.mem_nhds hp)).mul hφ.contDiffAt
  · have h0 : φ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hφV h)
    refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [h0] with q hq
    simp [hq]

theorem e12_tsupport_mul_sub {V D : Set (P n)} {f φ : P n → ℂ} (hφV : tsupport φ ⊆ V)
    (hf : ∀ p ∈ V, p ∉ D → f =ᶠ[𝓝 p] 0) : tsupport (fun q => f q * φ q) ⊆ D := by
  intro p hp
  by_contra hpD
  have hpV : p ∈ V := hφV (tsupport_mul_subset_right (f := f) hp)
  have : (fun q => f q * φ q) =ᶠ[𝓝 p] 0 := by
    filter_upwards [hf p hpV hpD] with q hq
    simp [hq]
  exact notMem_tsupport_iff_eventuallyEq.mpr this hp

theorem e12_locInt_of_l2 {O : Set (P n)} (hO : IsOpen O) {H : P n → ℂ} (hH : L2LocOn O H) :
    LocallyIntegrableOn H O := by
  rw [locallyIntegrableOn_iff hO.isLocallyClosed]
  intro K hKO hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (hH K hKO hK).integrable (by norm_num)

theorem e12_W_contDiffOn {V : Set (P n)} (hV : IsOpen V) {A : P n → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i k, ContDiffOn ℝ ∞ (fun p => A p i k) V) {Θ : P n → ℂ} (hΘ : ContDiffOn ℝ ∞ Θ V)
    (σ : Fin n → Fin n ⊕ Fin n) (k : Fin n) : ContDiffOn ℝ ∞ (e12W A Θ σ k) V := by
  unfold e12W
  exact ContDiffOn.sum fun i _ => ((hA i k).add (hA k i)).mul (contDiffOn_pd hV hΘ _)

theorem e12_V_contDiffOn {V : Set (P n)} (hV : IsOpen V) {A : P n → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i k, ContDiffOn ℝ ∞ (fun p => A p i k) V) {b : P n → Fin n → ℂ}
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun p => b p i) V) {Θ : P n → ℂ} (hΘ : ContDiffOn ℝ ∞ Θ V)
    (σ : Fin n → Fin n ⊕ Fin n) : ContDiffOn ℝ ∞ (e12V A b Θ σ) V := by
  unfold e12V
  refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun k _ =>
    (hA i k).mul (contDiffOn_pd hV (contDiffOn_pd hV hΘ _) _)).neg.add
    (ContDiffOn.sum fun i _ => (hb i).mul (contDiffOn_pd hV hΘ _))

theorem e12_W_ev_zero {A : P n → Matrix (Fin n) (Fin n) ℂ} {Θ : P n → ℂ} {p : P n} {c : ℂ}
    (h : Θ =ᶠ[𝓝 p] fun _ => c) (σ : Fin n → Fin n ⊕ Fin n) (k : Fin n) :
    e12W A Θ σ k =ᶠ[𝓝 p] 0 := by
  have h1 : ∀ i, pd Θ (σ i) =ᶠ[𝓝 p] fun _ => 0 := fun i => e12_pd_eventually_zero h _
  filter_upwards [eventually_all.2 h1] with q hq
  simp [e12W, hq]

theorem e12_V_ev_zero {A : P n → Matrix (Fin n) (Fin n) ℂ} {b : P n → Fin n → ℂ} {Θ : P n → ℂ}
    {p : P n} {c : ℂ} (h : Θ =ᶠ[𝓝 p] fun _ => c) (σ : Fin n → Fin n ⊕ Fin n) :
    e12V A b Θ σ =ᶠ[𝓝 p] 0 := by
  have h1 : ∀ i, pd Θ (σ i) =ᶠ[𝓝 p] fun _ => 0 := fun i => e12_pd_eventually_zero h _
  have h2 : ∀ i k, pd (pd Θ (σ k)) (σ i) =ᶠ[𝓝 p] fun _ => 0 := fun i k =>
    e12_pd_eventually_zero (h1 k) _
  filter_upwards [eventually_all.2 h1, eventually_all.2 fun i => eventually_all.2 (h2 i)]
    with q hq hq2
  simp [e12V, hq, hq2]

theorem e12_pd_ev_zero {f : P n → ℂ} {p : P n} (h : f =ᶠ[𝓝 p] 0) (s : Fin n ⊕ Fin n) :
    pd f s =ᶠ[𝓝 p] 0 := by
  have := e12_pd_eventually_zero (c := 0) (h.trans (by rfl)) s
  exact this

/-- Integrability of `u · X` for `u` locally integrable on `O` and `X = fφ` smooth with support
in `D ⊆ O`. -/
theorem e12_int_cs {O : Set (P n)} {u : P n → ℂ} (hu : LocallyIntegrableOn u O) {X : P n → ℂ}
    (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (hXO : tsupport X ⊆ O) :
    Integrable (fun p => u p * X p) :=
  ENodeE1Reg.integrable_mul_csP hu hX.continuous hXc hXO

theorem e12_ident {O V D : Set (P n)} (hO : IsOpen O) (hV : IsOpen V) (hDO : D ⊆ O)
    {A : P n → Matrix (Fin n) (Fin n) ℂ} {b : P n → Fin n → ℂ} {c : P n → ℂ}
    {σ : Fin n → Fin n ⊕ Fin n}
    (hA : ∀ i k, ContDiffOn ℝ ∞ (fun p => A p i k) V) (hb : ∀ i, ContDiffOn ℝ ∞ (fun p => b p i) V)
    {T : (P n → ℂ) → P n → ℂ}
    (hT : ∀ ψ, ContDiff ℝ ∞ ψ → ∀ p ∈ V, T ψ p = e12J A b σ ψ p + c p * ψ p)
    (hT0 : ∀ ψ, ContDiff ℝ ∞ ψ → ∀ p, ψ =ᶠ[𝓝 p] 0 → T ψ p = 0)
    {Θ : P n → ℂ} (hΘ : ContDiffOn ℝ ∞ Θ V)
    (hloc : ∀ p ∈ V, p ∉ D → ∃ c : ℂ, Θ =ᶠ[𝓝 p] fun _ => c)
    {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ}
    (hHw : TauCeti.HasWeakFDerivOn volume ⟨O, hO⟩ H DH) (hHi : LocallyIntegrableOn H O)
    (hDHi : ∀ v, LocallyIntegrableOn (fun p => DH p v) O)
    {φ : P n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V)
    (hint : Integrable (fun p => H p * T (fun q => Θ q * φ q) p)) :
    Integrable (fun p => Θ p * H p * T φ p) ∧
    ∫ p, Θ p * H p * T φ p =
      (∫ p, H p * T (fun q => Θ q * φ q) p) + ∫ p, e12F A b σ Θ H DH p * φ p := by
  have hW : ∀ k, ContDiffOn ℝ ∞ (e12W A Θ σ k) V := fun k => e12_W_contDiffOn hV hA hΘ σ k
  have hVv : ContDiffOn ℝ ∞ (e12V A b Θ σ) V := e12_V_contDiffOn hV hA hb hΘ σ
  have hpW : ∀ k, ContDiffOn ℝ ∞ (pd (e12W A Θ σ k) (σ k)) V := fun k => contDiffOn_pd hV (hW k) _
  -- local vanishing off `D`
  have hWz : ∀ k, ∀ p ∈ V, p ∉ D → e12W A Θ σ k =ᶠ[𝓝 p] 0 := fun k p hp hpD => by
    obtain ⟨c, hc⟩ := hloc p hp hpD; exact e12_W_ev_zero hc σ k
  have hVz : ∀ p ∈ V, p ∉ D → (e12V A b Θ σ) =ᶠ[𝓝 p] 0 := fun p hp hpD => by
    obtain ⟨c, hc⟩ := hloc p hp hpD; exact e12_V_ev_zero hc σ
  have hpWz : ∀ k, ∀ p ∈ V, p ∉ D → pd (e12W A Θ σ k) (σ k) =ᶠ[𝓝 p] 0 := fun k p hp hpD =>
    e12_pd_ev_zero (hWz k p hp hpD) _
  -- the smooth compactly supported test pieces, supported in `D ⊆ O`
  have hX : ∀ f : P n → ℂ, ContDiffOn ℝ ∞ f V → (∀ p ∈ V, p ∉ D → f =ᶠ[𝓝 p] 0) →
      ContDiff ℝ ∞ (fun q => f q * φ q) ∧ HasCompactSupport (fun q => f q * φ q) ∧
        tsupport (fun q => f q * φ q) ⊆ O := fun f hf hfz =>
    ⟨e12_contDiff_mul hV hf hφ hφV, hφc.mul_left, (e12_tsupport_mul_sub hφV hfz).trans hDO⟩
  have hXW := fun k => hX (e12W A Θ σ k) (hW k) (hWz k)
  have hXV := hX (e12V A b Θ σ) hVv hVz
  have hXpW := fun k => hX (pd (e12W A Θ σ k) (σ k)) (hpW k) (hpWz k)
  -- the pointwise identity
  set G : Fin n → P n → ℂ := fun k p =>
    H p * pd (fun q => e12W A Θ σ k q * φ q) (σ k) p + DH p (dirv (σ k)) * (e12W A Θ σ k p * φ p)
  have hpt : ∀ p, Θ p * H p * T φ p =
      H p * T (fun q => Θ q * φ q) p + e12F A b σ Θ H DH p * φ p + ∑ k, G k p := by
    intro p
    by_cases hp : p ∈ V
    · have hΘp : ContDiffAt ℝ ∞ Θ p := hΘ.contDiffAt (hV.mem_nhds hp)
      have hψ : ContDiff ℝ ∞ (fun q => Θ q * φ q) := e12_contDiff_mul hV hΘ hφ hφV
      have hcomm := e12_J_comm A b σ (hΘp.of_le (by simp)) (hφ.contDiffAt.of_le (by simp)) (p := p)
      have hprod : ∀ k, pd (fun q => e12W A Θ σ k q * φ q) (σ k) p =
          pd (e12W A Θ σ k) (σ k) p * φ p + e12W A Θ σ k p * pd φ (σ k) p := fun k =>
        e12_pd_mul (((hW k).contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp))
          (hφ.differentiable (by simp) p) _
      have e1 : e12J A b σ (fun q => Θ q * φ q) p = Θ p * e12J A b σ φ p +
          (-(∑ k, e12W A Θ σ k p * pd φ (σ k) p) + e12V A b Θ σ p * φ p) := by
        rw [← hcomm]; ring
      have hG : ∑ k, G k p = H p * φ p * (∑ k, pd (e12W A Θ σ k) (σ k) p) +
          H p * (∑ k, e12W A Θ σ k p * pd φ (σ k) p) +
          φ p * (∑ k, e12W A Θ σ k p * DH p (dirv (σ k))) := by
        simp only [G, hprod, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hT φ hφ p hp, hT _ hψ p hp, e1, hG]
      simp only [e12F]
      ring
    · have h0 : φ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hφV h)
      have h0' : (fun q => Θ q * φ q) =ᶠ[𝓝 p] 0 := by
        filter_upwards [h0] with q hq; simp [hq]
      have hφp : φ p = 0 := h0.self_of_nhds
      have hk : ∀ k, pd (fun q => e12W A Θ σ k q * φ q) (σ k) p = 0 := fun k => by
        have : (fun q => e12W A Θ σ k q * φ q) =ᶠ[𝓝 p] 0 := by
          filter_upwards [h0] with q hq; simp [hq]
        exact (e12_pd_ev_zero this _).self_of_nhds
      simp [hT0 φ hφ p h0, hT0 _ (e12_contDiff_mul hV hΘ hφ hφV) p h0', hφp, G, hk]
  -- integrability of the pieces
  have hDHk : ∀ k, LocallyIntegrableOn (fun p => DH p (dirv (σ k))) O := fun k => hDHi _
  have hGi : ∀ k, Integrable (G k) := by
    intro k
    obtain ⟨h1, h2, h3⟩ := hXW k
    have hd : ContDiff ℝ ∞ (fun p => pd (fun q => e12W A Θ σ k q * φ q) (σ k) p) := by
      unfold pd; exact (h1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hdc : HasCompactSupport (fun p => pd (fun q => e12W A Θ σ k q * φ q) (σ k) p) := by
      unfold pd; exact h2.fderiv_apply (𝕜 := ℝ) _
    have hds : tsupport (fun p => pd (fun q => e12W A Θ σ k q * φ q) (σ k) p) ⊆ O := by
      unfold pd; exact (tsupport_fderiv_apply_subset ℝ _).trans h3
    exact (e12_int_cs hHi hd hdc hds).add (e12_int_cs (hDHk k) h1 h2 h3)
  have hGint : ∀ k, ∫ p, G k p = 0 := by
    intro k
    obtain ⟨h1, h2, h3⟩ := hXW k
    have hibp := ENodeE1Reg.ibp_fderivP hHw (dirv (σ k)) h1 h2 h3
    have hd : ContDiff ℝ ∞ (fun p => pd (fun q => e12W A Θ σ k q * φ q) (σ k) p) := by
      unfold pd; exact (h1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hdc : HasCompactSupport (fun p => pd (fun q => e12W A Θ σ k q * φ q) (σ k) p) := by
      unfold pd; exact h2.fderiv_apply (𝕜 := ℝ) _
    have hds : tsupport (fun p => pd (fun q => e12W A Θ σ k q * φ q) (σ k) p) ⊆ O := by
      unfold pd; exact (tsupport_fderiv_apply_subset ℝ _).trans h3
    simp only [G]
    rw [integral_add (e12_int_cs hHi hd hdc hds) (e12_int_cs (hDHk k) h1 h2 h3)]
    unfold pd
    rw [hibp]; ring
  have hFi : Integrable (fun p => e12F A b σ Θ H DH p * φ p) := by
    have e : (fun p => e12F A b σ Θ H DH p * φ p) = fun p =>
        -(∑ k, DH p (dirv (σ k)) * (e12W A Θ σ k p * φ p)) -
          (∑ k, H p * (pd (e12W A Θ σ k) (σ k) p * φ p) + H p * (e12V A b Θ σ p * φ p)) := by
      funext p
      have h1 : ∑ k, DH p (dirv (σ k)) * (e12W A Θ σ k p * φ p) =
          (∑ k, e12W A Θ σ k p * DH p (dirv (σ k))) * φ p := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      have h2 : ∑ k, H p * (pd (e12W A Θ σ k) (σ k) p * φ p) =
          (∑ k, pd (e12W A Θ σ k) (σ k) p) * H p * φ p := by
        rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2]; simp only [e12F]; ring
    rw [e]
    refine (integrable_finsetSum _ fun k _ => ?_).neg.sub
      ((integrable_finsetSum _ fun k _ => ?_).add ?_)
    · obtain ⟨h1, h2, h3⟩ := hXW k; exact e12_int_cs (hDHk k) h1 h2 h3
    · obtain ⟨h1, h2, h3⟩ := hXpW k; exact e12_int_cs hHi h1 h2 h3
    · obtain ⟨h1, h2, h3⟩ := hXV; exact e12_int_cs hHi h1 h2 h3
  have hsum : Integrable (fun p => ∑ k, G k p) := integrable_finsetSum _ fun k _ => hGi k
  have hIF : Integrable (fun p => H p * T (fun q => Θ q * φ q) p +
      e12F A b σ Θ H DH p * φ p) := hint.add hFi
  have hall : Integrable (fun p => H p * T (fun q => Θ q * φ q) p +
      e12F A b σ Θ H DH p * φ p + ∑ k, G k p) := hIF.add hsum
  refine ⟨hall.congr (Eventually.of_forall fun p => (hpt p).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hIF hsum,
    integral_add hint hFi, integral_finsetSum _ fun k _ => hGi k]
  simp [hGint]

end LocalCalderon.Thm21.E12
