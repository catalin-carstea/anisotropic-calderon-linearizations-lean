module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.PropGermH2
import Mathlib
import Proof.LocalCalderon.Thm21Carleman
import Proof.LocalCalderon.InteriorH2
import Proof.LocalCalderon.PropGermBalance
import Proof.LocalCalderon.ProductUCPTranspose

/-! The interpolation inequality C2 (TeX 2580–2626) in abstract form: a cut-off `χ` whose
derivatives live where the weight `ψ` is small or inside a compact `Sc ⊂ S`, combined with the
Carleman estimate `carleman_strict`, interior `H²` regularity and the balancing lemma. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PG
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ContDiff

variable {n : ℕ}

theorem integral_sq_eq {F : Type*} [NormedAddCommGroup F] {μ : Measure (E n)} {f : E n → F}
    (hf : MemLp f 2 μ) : ∫ x, ‖f x‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun x => by positivity
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

theorem fderiv_eq_zero_of_notMem_tsupport {χ : E n → ℝ} {x : E n} (hx : x ∉ tsupport χ) :
    fderiv ℝ χ x = 0 ∧ fderiv ℝ (fderiv ℝ χ) x = 0 := by
  have hev : ∀ᶠ y in 𝓝 x, y ∉ tsupport χ :=
    (isClosed_tsupport χ).isOpen_compl.mem_nhds hx
  have h1 : ∀ y, y ∉ tsupport χ → fderiv ℝ χ y = 0 := fun y hy => by
    have : χ =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hy
    rw [this.fderiv_eq]; simp
  refine ⟨h1 x hx, ?_⟩
  have : fderiv ℝ χ =ᶠ[𝓝 x] fun _ => 0 := hev.mono fun y hy => h1 y hy
  rw [this.fderiv_eq]; simp

/-- Pointwise bound for the commutator. -/
def commBd (L : Op n) (χ : E n → ℝ) (x : E n) : ℝ :=
  (∑ i, ∑ k, ‖L.a x i k‖ * (2 * ‖fderiv ℝ χ x‖ + ‖fderiv ℝ (fderiv ℝ χ) x‖)) +
    ∑ i, ‖L.b x i‖ * ‖fderiv ℝ χ x‖

theorem norm_axis (i : Fin n) : ‖(axis i : E n)‖ = 1 := by
  simp [axis]

theorem norm_comm_le (L : Op n) (χ : E n → ℝ) (u : E n → ℂ) (Du : E n → E n →L[ℝ] ℂ)
    (x : E n) : ‖comm L χ u Du x‖ ≤ commBd L χ x * (‖Du x‖ + ‖u x‖) := by
  have hD : ∀ i, ‖Du x (axis i)‖ ≤ ‖Du x‖ := fun i => by
    simpa [norm_axis] using (Du x).le_opNorm (axis i)
  have hc : ∀ i, ‖fderiv ℝ χ x (axis i)‖ ≤ ‖fderiv ℝ χ x‖ := fun i => by
    simpa [norm_axis] using (fderiv ℝ χ x).le_opNorm (axis i)
  have hc2 : ∀ i k, ‖fderiv ℝ (fderiv ℝ χ) x (axis i) (axis k)‖ ≤
      ‖fderiv ℝ (fderiv ℝ χ) x‖ := fun i k => by
    simpa [norm_axis] using (fderiv ℝ (fderiv ℝ χ) x).le_opNorm₂ (axis i) (axis k)
  have pDu : 0 ≤ ‖Du x‖ := norm_nonneg _
  have pu : 0 ≤ ‖u x‖ := norm_nonneg _
  have pc : 0 ≤ ‖fderiv ℝ χ x‖ := norm_nonneg _
  have pc2 : 0 ≤ ‖fderiv ℝ (fderiv ℝ χ) x‖ := ContinuousLinearMap.opNorm_nonneg _
  have t1 : ∀ i k, ‖L.a x i k * (fderiv ℝ χ x (axis i) • Du x (axis k) +
      fderiv ℝ χ x (axis k) • Du x (axis i) +
      fderiv ℝ (fderiv ℝ χ) x (axis i) (axis k) • u x)‖ ≤
      ‖L.a x i k‖ * (2 * ‖fderiv ℝ χ x‖ + ‖fderiv ℝ (fderiv ℝ χ) x‖) * (‖Du x‖ + ‖u x‖) := by
    intro i k
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_smul, norm_smul, norm_smul]
    have a1 := mul_le_mul (hc i) (hD k) (norm_nonneg _) pc
    have a2 := mul_le_mul (hc k) (hD i) (norm_nonneg _) pc
    have a3 := mul_le_mul (hc2 i k) (le_refl ‖u x‖) (norm_nonneg _) pc2
    nlinarith [mul_nonneg pc pu, mul_nonneg pc2 pDu]
  have t2 : ∀ i, ‖L.b x i * (fderiv ℝ χ x (axis i) • u x)‖ ≤
      ‖L.b x i‖ * ‖fderiv ℝ χ x‖ * (‖Du x‖ + ‖u x‖) := by
    intro i
    rw [norm_mul, norm_smul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have a1 := mul_le_mul (hc i) (le_rfl : ‖u x‖ ≤ ‖u x‖) (norm_nonneg _) pc
    nlinarith [mul_nonneg pc pDu]
  unfold comm commBd
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine add_le_add ?_ ?_
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => t1 i k)
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => t2 i)

-- Adapted from Proof/LocalCalderon/PropGermBalance.lean (anisotropic-calderon-linearizations)
/-- `balance` with the constant chosen before the data. -/
theorem balance_unif_with_bound {C τ₀ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) :
    ∀ X a B : ℝ, 0 ≤ X → 0 ≤ a → 0 ≤ B → X ≤ B →
      (∀ τ : ℝ, τ₀ ≤ τ → X ≤ C * (Real.exp (α * τ) * a + Real.exp (-(β * τ)) * B)) →
      X ≤ max (2 * C) (Real.exp (β * max τ₀ 0)) *
        a ^ (β / (α + β)) * B ^ (1 - β / (α + β)) := by
  intro X a B hX ha hB hXB h
  set σ := β / (α + β) with hσ
  have hαβ : 0 < α + β := by linarith
  have hσ0 : 0 < σ := div_pos hβ hαβ
  have hσ1 : σ < 1 := by rw [hσ, div_lt_one hαβ]; linarith
  have hσ' : 1 - σ = α / (α + β) := by rw [hσ]; field_simp; ring
  by_cases haz : a = 0
  · -- let `τ → ∞`
    subst haz
    have hX0 : X ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      -- choose τ large with C * exp(-βτ) * B < ε
      have hlim : Filter.Tendsto (fun τ : ℝ => C * (Real.exp (-(β * τ)) * B)) Filter.atTop
          (nhds 0) := by
        have : Filter.Tendsto (fun τ : ℝ => Real.exp (-(β * τ))) Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun τ : ℝ => β * τ) Filter.atTop Filter.atTop :=
            Filter.Tendsto.const_mul_atTop hβ Filter.tendsto_id
          exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
        simpa using (this.mul_const B).const_mul C
      obtain ⟨T, hT⟩ := (Filter.eventually_atTop.1 ((hlim.eventually (gt_mem_nhds hε)).and
        (Filter.eventually_ge_atTop τ₀)))
      have := h T (hT T le_rfl).2
      have h2 := (hT T le_rfl).1
      simp only [mul_zero, zero_add] at this
      linarith
    have : X = 0 := le_antisymm hX0 hX
    rw [this, Real.zero_rpow hσ0.ne']
    simp
  by_cases hBz : B = 0
  · subst hBz
    have : X = 0 := le_antisymm hXB hX
    rw [this]
    exact mul_nonneg (mul_nonneg (le_trans (by positivity) (le_max_left _ _))
      (Real.rpow_nonneg ha _)) (Real.rpow_nonneg le_rfl _)
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hBz)
  set τs := Real.log (B / a) / (α + β) with hτs
  have hkey1 : Real.exp (α * τs) * a = a ^ σ * B ^ (1 - σ) := by
    have e1 : Real.exp (α * τs) = (B / a) ^ (α / (α + β)) := by
      rw [Real.rpow_def_of_pos (div_pos hBpos hapos), hτs]; congr 1; field_simp
    rw [e1, Real.div_rpow hBpos.le hapos.le, hσ']
    have : a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
    have h3 : a ^ (α / (α + β)) * a ^ σ = a := by
      rw [← Real.rpow_add hapos, hσ]
      have : α / (α + β) + β / (α + β) = 1 := by field_simp
      rw [this, Real.rpow_one]
    field_simp
    nlinarith [h3]
  have hkey2 : Real.exp (-(β * τs)) * B = a ^ σ * B ^ (1 - σ) := by
    have e1 : Real.exp (-(β * τs)) = (B / a) ^ (-σ) := by
      rw [Real.rpow_def_of_pos (div_pos hBpos hapos), hτs, hσ]; congr 1; field_simp
    rw [e1, Real.rpow_neg (div_pos hBpos hapos).le, Real.div_rpow hBpos.le hapos.le]
    have h3 : B ^ σ * B ^ (1 - σ) = B := by
      rw [← Real.rpow_add hBpos]; simp
    have hbs : 0 < B ^ σ := Real.rpow_pos_of_pos hBpos _
    have has : 0 < a ^ σ := Real.rpow_pos_of_pos hapos _
    rw [inv_div]
    field_simp
    nlinarith [h3]
  by_cases hτ : τ₀ ≤ τs
  · have := h τs hτ
    rw [hkey1, hkey2] at this
    have hK : 0 ≤ a ^ σ * B ^ (1 - σ) :=
      mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hB _)
    calc X ≤ C * (a ^ σ * B ^ (1 - σ) + a ^ σ * B ^ (1 - σ)) := this
      _ = (2 * C) * (a ^ σ * B ^ (1 - σ)) := by ring
      _ ≤ max (2 * C) (Real.exp (β * max τ₀ 0)) * (a ^ σ * B ^ (1 - σ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hK
      _ = _ := by ring
  · push Not at hτ
    have hlog : Real.log (B / a) < (α + β) * τ₀ := by
      have := (div_lt_iff₀ hαβ).1 hτ
      linarith
    have hBa : B < Real.exp ((α + β) * τ₀) * a := by
      have h1 : B / a < Real.exp ((α + β) * τ₀) := by
        rw [← Real.exp_log (div_pos hBpos hapos)]
        exact Real.exp_lt_exp.2 hlog
      rwa [div_lt_iff₀ hapos] at h1
    have hBσ : B ^ σ ≤ Real.exp (β * τ₀) * a ^ σ := by
      calc B ^ σ ≤ (Real.exp ((α + β) * τ₀) * a) ^ σ :=
            Real.rpow_le_rpow hBpos.le hBa.le hσ0.le
        _ = Real.exp ((α + β) * τ₀ * σ) * a ^ σ := by
            rw [Real.mul_rpow (Real.exp_pos _).le hapos.le, ← Real.exp_mul]
        _ = Real.exp (β * τ₀) * a ^ σ := by
            congr 2; rw [hσ]; field_simp
    have h3 : B ^ σ * B ^ (1 - σ) = B := by
      rw [← Real.rpow_add hBpos]; simp
    have hB1 : 0 ≤ B ^ (1 - σ) := Real.rpow_nonneg hB _
    have hexp : Real.exp (β * τ₀) ≤ Real.exp (β * max τ₀ 0) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ.le)
    calc X ≤ B := hXB
      _ = B ^ σ * B ^ (1 - σ) := h3.symm
      _ ≤ (Real.exp (β * τ₀) * a ^ σ) * B ^ (1 - σ) := mul_le_mul_of_nonneg_right hBσ hB1
      _ ≤ (Real.exp (β * max τ₀ 0) * a ^ σ) * B ^ (1 - σ) := by
          refine mul_le_mul_of_nonneg_right ?_ hB1
          exact mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg ha _)
      _ ≤ max (2 * C) (Real.exp (β * max τ₀ 0)) * a ^ σ * B ^ (1 - σ) := by
          have : 0 ≤ a ^ σ * B ^ (1 - σ) :=
            mul_nonneg (Real.rpow_nonneg ha _) hB1
          nlinarith [le_max_right (2 * C) (Real.exp (β * max τ₀ 0))]


theorem balance_unif {C τ₀ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ X a B : ℝ, 0 ≤ X → 0 ≤ a → 0 ≤ B → X ≤ B →
      (∀ τ : ℝ, τ₀ ≤ τ → X ≤ C * (Real.exp (α * τ) * a + Real.exp (-(β * τ)) * B)) →
      X ≤ C' * a ^ (β / (α + β)) * B ^ (1 - β / (α + β)) :=
  ⟨max (2 * C) (Real.exp (β * max τ₀ 0)), le_trans (by positivity) (le_max_left _ _),
    balance_unif_with_bound hα hβ hC⟩

theorem vws_of_l2sol {L : Op n} {Ω : Set (E n)} {w : E n → ℂ} (hw : L2Sol L.appT Ω w) :
    VeryWeakSol L Ω w 0 := by
  refine ⟨fun K hK _ => hw.1.mono_measure (Measure.restrict_mono hK le_rfl),
    fun φ hφ hφc hφs => ?_⟩
  have := hw.2 φ hφ hφc hφs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at this
  · simpa using this
  · intro x hx
    have : x ∉ tsupport φ := fun h => hx (hφs h)
    simp [(PU.app_appT_zero L this).2]

/-- `H²` control of `‖Du‖_{L²(T)}` by `‖w‖_{L²(S)}` for solutions of `L w = 0`. -/
theorem h2_bound {T T' S : Set (E n)} {C : ℝ}
    {w : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hC : eLpNorm D2u 2 (volume.restrict T) + eLpNorm Du 2 (volume.restrict T) ≤
      ENNReal.ofReal C * (eLpNorm (0 : E n → ℂ) 2 (volume.restrict T') +
        eLpNorm w 2 (volume.restrict T')))
    (hT'S : T' ⊆ S) (hwS : MemLp w 2 (volume.restrict S)) :
    (eLpNorm Du 2 (volume.restrict T)).toReal ≤
      max C 0 * (eLpNorm w 2 (volume.restrict S)).toReal := by
  rw [eLpNorm_zero, zero_add] at hC
  have h1 : eLpNorm Du 2 (volume.restrict T) ≤
      ENNReal.ofReal C * eLpNorm w 2 (volume.restrict S) :=
    le_add_self.trans (hC.trans (by
      gcongr))
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwS.eLpNorm_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at h2

theorem toReal_eLpNorm_mono {w : E n → ℂ} {T S : Set (E n)} (hTS : T ⊆ S)
    (hwS : MemLp w 2 (volume.restrict S)) :
    (eLpNorm w 2 (volume.restrict T)).toReal ≤ (eLpNorm w 2 (volume.restrict S)).toReal :=
  ENNReal.toReal_mono hwS.eLpNorm_ne_top (eLpNorm_mono_measure _ (Measure.restrict_mono hTS le_rfl))

set_option maxHeartbeats 2000000 in
/-- The interpolation bound with the Carleman, local gradient and
commutator constants retained. -/
theorem interp_cutoff_with_bounds {L : Op n} {Ω : Opens (E n)} (hL : L.Admissible Ω)
    {ψ χ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hχ : ContDiff ℝ ∞ χ) {K Sc O S : Set (E n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hχK : tsupport χ ⊆ K) (hO : IsOpen O)
    (hOΩ : O ⊆ Ω) (hSc : IsCompact Sc) (hSΩ : S ⊆ Ω) (hScS : Sc ⊆ S)
    {bbot bO btop : ℝ} (h1 : bbot < bO) (h2 : bO < btop) (hχO : ∀ x ∈ O, χ x = 1)
    (hψO : ∀ x ∈ O, bO ≤ ψ x) (hψK : ∀ x ∈ K, ψ x ≤ btop)
    (hcut : ∀ x ∈ K, x ∉ Sc → bbot < ψ x →
      fderiv ℝ χ x = 0 ∧ fderiv ℝ (fderiv ℝ χ) x = 0)
    {Cc τ₀ C1 C2 M : ℝ}
    (hcar : ∀ τ ≥ τ₀, ∀ w Dw D2w, H2Loc Ω w Dw D2w → tsupport w ⊆ K →
      τ ^ 3 * (∫ x in (Ω : Set (E n)), Real.exp (2 * τ * ψ x) * ‖w x‖ ^ 2) +
        τ * (∫ x in (Ω : Set (E n)), Real.exp (2 * τ * ψ x) *
          ∑ i, ‖Dw x (axis i) + (τ * d1 ψ i x : ℝ) * w x‖ ^ 2) ≤
      Cc * ∫ x in (Ω : Set (E n)), Real.exp (2 * τ * ψ x) * ‖L.jet w Dw D2w x‖ ^ 2)
    (hgrad : ∀ w Du D2u, L2Sol L.appT Ω w → H2Loc Ω w Du D2u →
      (eLpNorm Du 2 (volume.restrict Sc)).toReal ≤ max C1 0 * (eLpNorm w 2 (volume.restrict S)).toReal ∧
      (eLpNorm Du 2 (volume.restrict K)).toReal ≤ max C2 0 * (eLpNorm w 2 (volume.restrict (Ω : Set (E n)))).toReal)
    (hM : ∀ x ∈ K, ‖commBd L χ x‖ ≤ M) :
    let D := max Cc 0 * (2 * M ^ 2) * (max C1 0 ^ 2 + max C2 0 ^ 2 + 1)
    let C' := max (2 * Real.sqrt D) (Real.exp ((bO - bbot) * max (max τ₀ 1) 0))
    ∀ w, L2Sol L.appT Ω w →
      (eLpNorm w 2 (volume.restrict O)).toReal ≤
        C' * (eLpNorm w 2 (volume.restrict S)).toReal ^ ((bO - bbot) / (btop - bbot)) *
          (eLpNorm w 2 (volume.restrict (Ω : Set (E n)))).toReal ^ (1 - (bO - bbot) / (btop - bbot)) := by
  have hScΩ : Sc ⊆ Ω := hScS.trans hSΩ
  set D : ℝ := max Cc 0 * (2 * M ^ 2) * (max C1 0 ^ 2 + max C2 0 ^ 2 + 1) with hDdef
  have hD : 0 ≤ D := by positivity
  have hbal := balance_unif_with_bound (C := Real.sqrt D) (τ₀ := max τ₀ 1)
    (α := btop - bO) (β := bO - bbot) (by linarith) (by linarith) (Real.sqrt_nonneg _)
  have hσ : (bO - bbot) / (btop - bO + (bO - bbot)) = (bO - bbot) / (btop - bbot) := by
    ring_nf
  dsimp only []
  intro w hw
  rw [← hσ]
  have hvws := vws_of_l2sol hw
  have hf0 : L2Loc (Ω : Set (E n)) (0 : E n → ℂ) := fun _ _ _ => MemLp.zero
  obtain ⟨Du, D2u, hH2, hjet⟩ := interiorH2 n L Ω hL w 0 hf0 hvws
  have hwΩ : MemLp w 2 (volume.restrict (Ω : Set (E n))) := hw.1
  have hwS : MemLp w 2 (volume.restrict S) := hwΩ.mono_measure (Measure.restrict_mono hSΩ le_rfl)
  have hwO : MemLp w 2 (volume.restrict O) := hwΩ.mono_measure (Measure.restrict_mono hOΩ le_rfl)
  set X := (eLpNorm w 2 (volume.restrict O)).toReal with hXdef
  set a := (eLpNorm w 2 (volume.restrict S)).toReal with hadef
  set B := (eLpNorm w 2 (volume.restrict (Ω : Set (E n)))).toReal with hBdef
  have hXB : X ≤ B := toReal_eLpNorm_mono hOΩ hwΩ
  obtain ⟨hDuSc, hDuK⟩ := hgrad w Du D2u hw hH2
  have hwSc := toReal_eLpNorm_mono hScS hwS
  have hwK := toReal_eLpNorm_mono hKΩ hwΩ
  -- `∫_T (‖Du‖² + ‖w‖²)` through `L²` norms
  set G : E n → ℝ := fun x => ‖Du x‖ ^ 2 + ‖w x‖ ^ 2 with hGdef
  have hG : ∀ T : Set (E n), IsCompact T → T ⊆ Ω →
      Integrable (T.indicator G) (volume.restrict (Ω : Set (E n))) ∧
      ∫ x in (Ω : Set (E n)), T.indicator G x =
        (eLpNorm Du 2 (volume.restrict T)).toReal ^ 2 +
          (eLpNorm w 2 (volume.restrict T)).toReal ^ 2 := by
    intro T hT hTΩ
    have hTm : MeasurableSet T := hT.isClosed.measurableSet
    have hDuT : MemLp Du 2 (volume.restrict T) := hH2.1.2.1 T hTΩ hT
    have hwT : MemLp w 2 (volume.restrict T) :=
      hwΩ.mono_measure (Measure.restrict_mono hTΩ le_rfl)
    have i1 := (memLp_two_iff_integrable_sq_norm hDuT.aestronglyMeasurable).1 hDuT
    have i2 := (memLp_two_iff_integrable_sq_norm hwT.aestronglyMeasurable).1 hwT
    have hres : (volume.restrict (Ω : Set (E n))).restrict T = volume.restrict T := by
      rw [Measure.restrict_restrict hTm, inter_eq_left.2 hTΩ]
    refine ⟨(integrable_indicator_iff hTm).2 ?_, ?_⟩
    · rw [IntegrableOn, hres]; exact i1.add i2
    · rw [integral_indicator hTm, hres, integral_add i1 i2, integral_sq_eq hDuT,
        integral_sq_eq hwT]
  obtain ⟨hGSi, hGS⟩ := hG Sc hSc hScΩ
  obtain ⟨hGKi, hGK⟩ := hG K hK hKΩ
  -- cut-off bound
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.intro hK fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hχK h)
  refine hbal X a B ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hXB ?_
  intro τ hτ
  have hτ0 : τ₀ ≤ τ := (le_max_left _ _).trans hτ
  have hτ1 : 1 ≤ τ := (le_max_right _ _).trans hτ
  have hc := hcar τ hτ0 (fun x => χ x • w x) (cD χ w Du) (cD2 χ w Du D2u) (h2loc_smul hH2 hχ)
    ((tsupport_smul_subset_left χ w).trans hχK)
  -- lower bound
  have hint : Integrable (fun x => Real.exp (2 * τ * ψ x) * ‖χ x • w x‖ ^ 2)
      (volume.restrict (Ω : Set (E n))) := by
    obtain ⟨Cb, hCb⟩ := Continuous.bounded_above_of_compact_support
      (f := fun x => Real.exp (2 * τ * ψ x) * χ x ^ 2) (by fun_prop)
      (HasCompactSupport.intro hK fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport fun h => hx (hχK h)])
    refine Integrable.mono' (((memLp_two_iff_integrable_sq_norm hwΩ.aestronglyMeasurable).1 hwΩ).const_mul Cb)
      ?_ (Eventually.of_forall fun x => ?_)
    · exact (by fun_prop : Continuous fun x => Real.exp (2 * τ * ψ x)).aestronglyMeasurable.mul
        ((hχ.continuous.aestronglyMeasurable.smul hwΩ.aestronglyMeasurable).norm.pow 2)
    · have := hCb x
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right this (by positivity)
  have hlow : Real.exp (2 * τ * bO) * X ^ 2 ≤
      ∫ x in (Ω : Set (E n)), Real.exp (2 * τ * ψ x) * ‖χ x • w x‖ ^ 2 := by
    have e1 : Real.exp (2 * τ * bO) * X ^ 2 =
        ∫ x in O, Real.exp (2 * τ * bO) * ‖w x‖ ^ 2 := by
      rw [integral_const_mul, integral_sq_eq hwO]
    rw [e1]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      (hint.mono_measure (Measure.restrict_mono hOΩ le_rfl)) ?_).trans
      (setIntegral_mono_set hint (Eventually.of_forall fun x => by positivity)
        (Eventually.of_forall hOΩ))
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    rw [hχO x hx, one_smul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [hψO x hx]))
      (by positivity)
  -- upper bound
  have hup : ∫ x in (Ω : Set (E n)), Real.exp (2 * τ * ψ x) *
      ‖L.jet (fun x => χ x • w x) (cD χ w Du) (cD2 χ w Du D2u) x‖ ^ 2 ≤
      2 * M ^ 2 * (Real.exp (2 * τ * btop) * ((eLpNorm Du 2 (volume.restrict Sc)).toReal ^ 2 +
          (eLpNorm w 2 (volume.restrict Sc)).toReal ^ 2) +
        Real.exp (2 * τ * bbot) * ((eLpNorm Du 2 (volume.restrict K)).toReal ^ 2 +
          (eLpNorm w 2 (volume.restrict K)).toReal ^ 2)) := by
    rw [← hGS, ← hGK, ← integral_const_mul, ← integral_const_mul, ← integral_add
      (hGSi.const_mul _) (hGKi.const_mul _), ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      (((hGSi.const_mul _).add (hGKi.const_mul _)).const_mul _) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hjet] with x hxΩ hx0
    rw [jet_smul L hχ, hx0]
    simp only [Pi.zero_apply, smul_zero, zero_add]
    have hGn : 0 ≤ G x := by positivity
    have hiS : 0 ≤ Sc.indicator G x := indicator_nonneg (fun _ _ => by positivity) x
    have hiK : 0 ≤ K.indicator G x := indicator_nonneg (fun _ _ => by positivity) x
    have hRHS : 0 ≤ 2 * M ^ 2 * (Real.exp (2 * τ * btop) * Sc.indicator G x +
        Real.exp (2 * τ * bbot) * K.indicator G x) := by positivity
    by_cases hxK : x ∈ K
    · have hb : ‖comm L χ w Du x‖ ≤ M * (‖Du x‖ + ‖w x‖) :=
        (norm_comm_le L χ w Du x).trans (mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (by have := hM x hxK; rwa [Real.norm_eq_abs] at this))
          (by positivity))
      have hsq : ‖comm L χ w Du x‖ ^ 2 ≤ 2 * M ^ 2 * G x := by
        have := pow_le_pow_left₀ (norm_nonneg _) hb 2
        refine this.trans ?_
        simp only [hGdef]
        nlinarith [sq_nonneg (‖Du x‖ - ‖w x‖), sq_nonneg M]
      by_cases hxS : x ∈ Sc
      · have he : Real.exp (2 * τ * ψ x) ≤ Real.exp (2 * τ * btop) :=
          Real.exp_le_exp.2 (by nlinarith [hψK x hxK])
        rw [indicator_of_mem hxS, indicator_of_mem hxK]
        calc Real.exp (2 * τ * ψ x) * ‖comm L χ w Du x‖ ^ 2
            ≤ Real.exp (2 * τ * btop) * (2 * M ^ 2 * G x) :=
              mul_le_mul he hsq (by positivity) (by positivity)
          _ ≤ _ := by nlinarith [Real.exp_pos (2 * τ * bbot)]
      · by_cases hψb : bbot < ψ x
        · obtain ⟨e1, e2⟩ := hcut x hxK hxS hψb
          rw [comm_eq_zero L w Du e1 e2, norm_zero, zero_pow two_ne_zero, mul_zero]
          exact hRHS
        · have he : Real.exp (2 * τ * ψ x) ≤ Real.exp (2 * τ * bbot) :=
            Real.exp_le_exp.2 (by nlinarith)
          rw [indicator_of_notMem hxS, indicator_of_mem hxK]
          calc Real.exp (2 * τ * ψ x) * ‖comm L χ w Du x‖ ^ 2
              ≤ Real.exp (2 * τ * bbot) * (2 * M ^ 2 * G x) :=
                mul_le_mul he hsq (by positivity) (by positivity)
            _ = _ := by ring
    · obtain ⟨e1, e2⟩ := fderiv_eq_zero_of_notMem_tsupport (fun h => hxK (hχK h))
      rw [comm_eq_zero L w Du e1 e2, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact hRHS
  -- combine
  have hgr : 0 ≤ τ * ∫ x in (Ω : Set (E n)), Real.exp (2 * τ * ψ x) *
      ∑ i, ‖cD χ w Du x (axis i) + (τ * d1 ψ i x : ℝ) * (χ x • w x)‖ ^ 2 :=
    mul_nonneg (by linarith) (integral_nonneg fun x => by positivity)
  have hI3 : 0 ≤ ∫ x in (Ω : Set (E n)), Real.exp (2 * τ * ψ x) *
      ‖L.jet (fun x => χ x • w x) (cD χ w Du) (cD2 χ w Du D2u) x‖ ^ 2 :=
    integral_nonneg fun x => by positivity
  set E0 := Real.exp (2 * τ * bO) with hE0
  set Ea := Real.exp ((btop - bO) * τ) with hEa
  set Eb := Real.exp (-((bO - bbot) * τ)) with hEb
  have eT : Real.exp (2 * τ * btop) = E0 * Ea ^ 2 := by
    rw [hE0, hEa, sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have eB : Real.exp (2 * τ * bbot) = E0 * Eb ^ 2 := by
    rw [hE0, hEb, sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hE0p : 0 < E0 := Real.exp_pos _
  have hEa0 : 0 ≤ Ea := (Real.exp_pos _).le
  have hEb0 : 0 ≤ Eb := (Real.exp_pos _).le
  set dS := (eLpNorm Du 2 (volume.restrict Sc)).toReal
  set wS := (eLpNorm w 2 (volume.restrict Sc)).toReal
  set dK := (eLpNorm Du 2 (volume.restrict K)).toReal
  set wK := (eLpNorm w 2 (volume.restrict K)).toReal
  have p1 : 0 ≤ dS := ENNReal.toReal_nonneg
  have p2 : 0 ≤ wS := ENNReal.toReal_nonneg
  have p3 : 0 ≤ dK := ENNReal.toReal_nonneg
  have p4 : 0 ≤ wK := ENNReal.toReal_nonneg
  have pa : 0 ≤ a := ENNReal.toReal_nonneg
  have pB : 0 ≤ B := ENNReal.toReal_nonneg
  have pX : 0 ≤ X := ENNReal.toReal_nonneg
  have q1 : dS ^ 2 + wS ^ 2 ≤ (max C1 0 ^ 2 + max C2 0 ^ 2 + 1) * a ^ 2 := by
    have := pow_le_pow_left₀ p1 hDuSc 2
    have := pow_le_pow_left₀ p2 hwSc 2
    nlinarith [sq_nonneg (max C2 0 * a), mul_pow (max C1 0) a 2]
  have q2 : dK ^ 2 + wK ^ 2 ≤ (max C1 0 ^ 2 + max C2 0 ^ 2 + 1) * B ^ 2 := by
    have := pow_le_pow_left₀ p3 hDuK 2
    have := pow_le_pow_left₀ p4 hwK 2
    nlinarith [sq_nonneg (max C1 0 * B), mul_pow (max C2 0) B 2]
  have hCc : Cc * (∫ x in (Ω : Set (E n)), Real.exp (2 * τ * ψ x) *
      ‖L.jet (fun x => χ x • w x) (cD χ w Du) (cD2 χ w Du D2u) x‖ ^ 2) ≤
      max Cc 0 * (2 * M ^ 2 * (Real.exp (2 * τ * btop) * (dS ^ 2 + wS ^ 2) +
        Real.exp (2 * τ * bbot) * (dK ^ 2 + wK ^ 2))) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hI3).trans
      (mul_le_mul_of_nonneg_left hup (le_max_right _ _))
  have hmain : τ ^ 3 * (E0 * X ^ 2) ≤ E0 * (D * (Ea ^ 2 * a ^ 2 + Eb ^ 2 * B ^ 2)) := by
    have h3 : 0 ≤ τ ^ 3 := by positivity
    have s1 := mul_le_mul_of_nonneg_left hlow h3
    have s2 : max Cc 0 * (2 * M ^ 2 * (Real.exp (2 * τ * btop) * (dS ^ 2 + wS ^ 2) +
        Real.exp (2 * τ * bbot) * (dK ^ 2 + wK ^ 2))) ≤
        E0 * (D * (Ea ^ 2 * a ^ 2 + Eb ^ 2 * B ^ 2)) := by
      rw [eT, eB, hDdef]
      have hk : 0 ≤ max Cc 0 * (2 * M ^ 2) := by positivity
      have r1 := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ E0 * Ea ^ 2)
      have r2 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ E0 * Eb ^ 2)
      have := mul_le_mul_of_nonneg_left (add_le_add r1 r2) hk
      nlinarith [this]
    linarith [hc, hgr, hCc, s1, s2]
  have hX2 : X ^ 2 ≤ (Real.sqrt D * (Ea * a + Eb * B)) ^ 2 := by
    have t1 : τ ^ 3 * X ^ 2 ≤ D * (Ea ^ 2 * a ^ 2 + Eb ^ 2 * B ^ 2) := by
      have := hmain
      rw [show τ ^ 3 * (E0 * X ^ 2) = E0 * (τ ^ 3 * X ^ 2) by ring] at this
      exact le_of_mul_le_mul_left this hE0p
    have t2 : X ^ 2 ≤ τ ^ 3 * X ^ 2 := by
      have : 1 ≤ τ ^ 3 := one_le_pow₀ hτ1
      nlinarith [sq_nonneg X]
    rw [mul_pow, Real.sq_sqrt hD]
    have hcr := mul_nonneg (mul_nonneg hEa0 pa) (mul_nonneg hEb0 pB)
    have hsq : Ea ^ 2 * a ^ 2 + Eb ^ 2 * B ^ 2 ≤ (Ea * a + Eb * B) ^ 2 := by nlinarith [hcr]
    have : D * (Ea ^ 2 * a ^ 2 + Eb ^ 2 * B ^ 2) ≤ D * (Ea * a + Eb * B) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hD
    linarith
  exact (sq_le_sq₀ pX (by positivity)).1 hX2

set_option maxHeartbeats 2000000 in
/-- **C2, abstract form.** Interpolation from a cut-off adapted to a strictly pseudoconvex
weight. -/
theorem interp_cutoff {L : Op n} {Ω : Opens (E n)} (hL : L.Admissible Ω)
    {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : SmoothElliptic Ω g)
    (hgL : ∀ x ∈ Ω, L.a x = cplx (g x)⁻¹) {ψ χ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hχ : ContDiff ℝ ∞ χ) {K Sc O S : Set (E n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hχK : tsupport χ ⊆ K) (hstrict : ∀ x ∈ K, StrictAt g ψ x) (hO : IsOpen O)
    (hOΩ : O ⊆ Ω) (hSc : IsCompact Sc) (hS : IsOpen S) (hSΩ : S ⊆ Ω) (hScS : Sc ⊆ S)
    {bbot bO btop : ℝ} (h1 : bbot < bO) (h2 : bO < btop) (hχO : ∀ x ∈ O, χ x = 1)
    (hψO : ∀ x ∈ O, bO ≤ ψ x) (hψK : ∀ x ∈ K, ψ x ≤ btop)
    (hcut : ∀ x ∈ K, x ∉ Sc → bbot < ψ x →
      fderiv ℝ χ x = 0 ∧ fderiv ℝ (fderiv ℝ χ) x = 0) :
    Interp L.appT Ω S O ((bO - bbot) / (btop - bbot)) := by
  obtain ⟨Cc, τ₀, hcar⟩ := carleman_strict hL g hg hgL ψ hψ hK hKΩ hstrict
  obtain ⟨Sc', hSc'c, hScint, hSc'S⟩ := exists_compact_between hSc hS hScS
  obtain ⟨K', hK'c, hKint, hK'Ω⟩ := exists_compact_between hK Ω.isOpen hKΩ
  obtain ⟨C1, hC1⟩ := interiorH2Estimate n L Ω hL Sc Sc' hSc hSc'c (hSc'S.trans hSΩ) hScint
  obtain ⟨C2, hC2⟩ := interiorH2Estimate n L Ω hL K K' hK hK'c hK'Ω hKint
  -- the commutator coefficients are bounded on `K`
  have hmc : ContinuousOn (commBd L χ) K := by
    have ha := fun i k => ((hL.1 i k).continuousOn.mono hKΩ).norm
    have hb := fun i => ((hL.2.1 i).continuousOn.mono hKΩ).norm
    have h1c : Continuous fun x => ‖fderiv ℝ χ x‖ := (hχ.continuous_fderiv (by simp)).norm
    have h2c : Continuous fun x => ‖fderiv ℝ (fderiv ℝ χ) x‖ :=
      (continuous_norm (E := E n →L[ℝ] E n →L[ℝ] ℝ)).comp
        ((hχ.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp))
    unfold commBd
    exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ =>
      (ha i k).mul ((continuous_const.mul h1c).add h2c).continuousOn).add
      (continuousOn_finsetSum _ fun i _ => (hb i).mul h1c.continuousOn)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hmc
  refine ⟨_, interp_cutoff_with_bounds (C1 := C1) (C2 := C2) hL hψ hχ hK hKΩ hχK hO hOΩ hSc hSΩ hScS
    h1 h2 hχO hψO hψK hcut hcar ?_ hM⟩
  intro w Du D2u hw hH2
  have hf0 : L2Loc (Ω : Set (E n)) (0 : E n → ℂ) := fun _ _ _ => MemLp.zero
  have hvws := vws_of_l2sol hw
  have hwS : MemLp w 2 (volume.restrict S) := hw.1.mono_measure (Measure.restrict_mono hSΩ le_rfl)
  exact ⟨h2_bound (hC1 w 0 Du D2u hf0 hvws hH2) hSc'S hwS,
    h2_bound (hC2 w 0 Du D2u hf0 hvws hH2) hK'Ω hw.1⟩

end LocalCalderon.Thm21.PG
