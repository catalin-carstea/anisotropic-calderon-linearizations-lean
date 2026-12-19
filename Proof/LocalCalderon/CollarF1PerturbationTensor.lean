module

public import Proof.LocalCalderon.CollarF1PerturbationJets
public import Proof.LocalCalderon.CollarF1ProductDivergence
import Proof.LocalCalderon.CollarBGUEikonal
import Proof.LocalCalderon.CollarD4XEnd
import Proof.LocalCalderon.CollarD4XExp
import Proof.LocalCalderon.CollarD4Scale
import Proof.LocalCalderon.CollarD4J
import Proof.LocalCalderon.CollarD5Tangent
import Proof.LocalCalderon.CollarF1BoundaryFlux
import Proof.LocalCalderon.CollarF1Scale
import Proof.LocalCalderon.CollarD1Radius
import Proof.LocalCalderon.CollarCurvJet
import Proof.LocalCalderon.CollarD5LocalProp
import Proof.LocalCalderon.CollarD5Perturb
import Proof.LocalCalderon.CollarD4IdxColl
import Proof.LocalCalderon.LemCubicCalculus
import Proof.LocalCalderon.CollarCurvMetricEnt
import Proof.LocalCalderon.CollarD5Dual
import Proof.LocalCalderon.CollarD4IdxCalc
public import Proof.LocalCalderon.PropGermC4Bridge
import Mathlib
public import Proof.LocalCalderon.CollarF1IndexAlgebra

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set
variable {n : ℕ}

private theorem mul_bound_using_squares {d v A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hε : 0 ≤ ε) (h : (d * v) ^ 2 ≤ ε ^ 2 * (A * B)) :
    |d * v| ≤ ε * (A + B) := by
  have hm : ε ^ 2 * (A * B) ≤ (ε * (A + B)) ^ 2 := by
    calc
      _ ≤ ε ^ 2 * (A + B) ^ 2 := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg hA hB, sq_nonneg A, sq_nonneg B]) (sq_nonneg _)
      _ = _ := by ring
  exact (sq_le_sq.mp (h.trans hm)).trans_eq (abs_of_nonneg (by positivity))

/-- The Laplace difference in the equal-metric Rellich bulk is absorbed by the
longitudinal and index contributions and the weighted gradient squares. -/
theorem equal_metric_divergence_small (K : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
    ∀ p ∈ C.Near m s,
    let h := C.h m s 0
    let l := C.ell m s
    let Eₓ := WithLp.toLp 2 (dxGrad h l p)
    let T := -WithLp.toLp 2 (dyGrad h l p)
    let η₂ := l p ^ 2 * C.r m s p.2 ^ 2 * C.β m s p.2
    1 ≤ l p → ∀ U V : E n,
    let P := gIn h p.1 U U
    let Q := gIn h p.2 V V
    let H := l p * prodHess h h l p U V
    let S := (gIn h p.1 U Eₓ - gIn h p.2 V T) ^ 2 + H
    |l p * (lap h (fun x => l (x, p.2)) p.1 - lap h (fun y => l (p.1, y)) p.2) * (P - Q)|
      ≤ ε * (S + η₂ * (P + Q)) := by
  obtain ⟨c, hc, mI, hI⟩ := equal_metric_index_control (n := n) K
  obtain ⟨a, mD, hD⟩ := D4X.ends (n := n) K
  set k : ℝ := min 1 c
  have hk : 0 < k := lt_min one_pos hc
  set B : ℝ := 1 + (2 * n * |a| * (Real.sqrt (D4Local.Lg n K)) ^ 2)
  have hB : 1 ≤ B := by dsimp [B]; exact le_add_of_nonneg_right (by positivity)
  set δ : ℝ := min 1 (ε * k / (2 * B))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨mS, hS⟩ := D4Local.energy_scales_small (n := n) K δ hδ
  refine ⟨mI + mD + mS, ?_⟩
  intro m hm s hs C hC p hp
  dsimp only
  intro hL U V
  set h := C.h m s 0
  set l := C.ell m s
  set L := l p
  set r := C.r m s p.2
  set β := C.β m s p.2
  set η₂ := L ^ 2 * r ^ 2 * β
  have hr : 0 < r := BG.Collar_r_pos C hs.1 p.2
  obtain ⟨hβ, -, hsc⟩ := hS m (by omega) s hs C hC p hp
  change 1 ≤ β at hβ
  change L * r * β ^ 2 ≤ δ at hsc
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hβ2 : β ≤ β ^ 2 := by nlinarith [mul_nonneg hβ0 (sub_nonneg.mpr hβ)]
  have hβsq : β ≤ (β ^ 2) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hβ)]
  have hη : η₂ ≤ 1 := calc
    _ ≤ (L * r * β ^ 2) ^ 2 := by
      dsimp [η₂]
      linear_combination (L ^ 2 * r ^ 2) * hβsq
    _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity)
      (hsc.trans (min_le_left _ _)) 2
    _ = 1 := one_pow _
  obtain ⟨hH, -, hdif, -⟩ := hI m (by omega) s hs C hC p hp hη U V
  obtain ⟨hn, ⟨-, -, hx⟩, -, -, hy⟩ := hD m (by omega) s hs C hC p hp
  set P := gIn h p.1 U U
  set Q := gIn h p.2 V V
  set S := (gIn h p.1 U (WithLp.toLp 2 (dxGrad h l p)) -
    gIn h p.2 V (-WithLp.toLp 2 (dyGrad h l p))) ^ 2 + L * prodHess h h l p U V
  have hPQ : 0 ≤ P + Q := add_nonneg (hn U).1 (hn V).2
  have hS0 : 0 ≤ S := add_nonneg (sq_nonneg _) hH
  change (P - Q) ^ 2 ≤ 2 * (S / k) * (P + Q) at hdif
  set d := lap h (fun x => l (x, p.2)) p.1 - lap h (fun y => l (p.1, y)) p.2
  have hd : |L * d| ≤ B * (L * r * β) ^ 2 := by
    have hb : |d| ≤ |lap h (fun x => l (x, p.2)) p.1 - (n - 1) / L| +
        |lap h (fun y => l (p.1, y)) p.2 - (n - 1) / L| := by
      convert abs_sub_le (lap h (fun x => l (x, p.2)) p.1) ((n - 1) / L)
        (lap h (fun y => l (p.1, y)) p.2) using 1
      rw [abs_sub_comm ((n - 1) / L)]
    rw [abs_mul, abs_of_nonneg hL0]
    calc
      _ ≤ L * (2 * n * a * (r * D4X.bS K C m s p.2) ^ 2 * L) := by
        gcongr
        linarith [hb, hx, hy]
      _ = (2 * n * a * (Real.sqrt (D4Local.Lg n K)) ^ 2) * (L * r * β) ^ 2 := by
        unfold D4X.bS
        change L * (2 * n * a * (r * (Real.sqrt (D4Local.Lg n K) * β)) ^ 2 * L) = _
        ring
      _ ≤ _ := by
        gcongr
        calc
          _ ≤ 2 * n * |a| * (Real.sqrt (D4Local.Lg n K)) ^ 2 := by gcongr; exact le_abs_self _
          _ ≤ B := by dsimp [B]; linarith
  have hsmall : |L * d| ≤ ε * k / 2 * (L * r) := by
    calc
      _ ≤ B * (L * r * β) ^ 2 := hd
      _ = B * (L * r * β ^ 2) * (L * r) := by ring
      _ ≤ B * (ε * k / (2 * B)) * (L * r) := by
        gcongr
        exact hsc.trans (min_le_right _ _)
      _ = _ := by field_simp
  have hq : (L * d) ^ 2 ≤ (ε * k / 2 * (L * r)) ^ 2 := by
    rw [← sq_abs (L * d)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsmall 2
  have heta : (L * r) ^ 2 ≤ η₂ := by
    dsimp [η₂]
    linear_combination (L ^ 2 * r ^ 2) * hβ
  have hk1 : k ≤ 1 := min_le_left _ _
  have hf : (ε * k / 2 * (L * r)) ^ 2 ≤ (ε ^ 2 * k / 2) * η₂ := by
    calc
      _ = (ε ^ 2 * k / 2) * (k / 2 * (L * r) ^ 2) := by ring
      _ ≤ _ := by
        gcongr
        exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans heta
  apply mul_bound_using_squares hS0 (mul_nonneg (by positivity) hPQ) hε.le
  calc
    _ = (L * d) ^ 2 * (P - Q) ^ 2 := by ring
    _ ≤ ((ε ^ 2 * k / 2) * η₂) * (2 * (S / k) * (P + Q)) :=
      mul_le_mul (hq.trans hf) hdif (sq_nonneg _) (by positivity)
    _ = ε ^ 2 * (S * (η₂ * (P + Q))) := by field_simp

end LocalCalderon.Thm21.Geom.Energy

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set Filter D4X D4Local Metric
open scoped ContDiff Topology Matrix
variable {n : ℕ}

private theorem eikonal_rescale_germ {h k : MetricField n} {y x : E n} {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : IsRescale h k y a b)
    {D f : E n → ℝ} (hD : DifferentiableAt ℝ D (aff y b x))
    (hf : f =ᶠ[𝓝 x] fun z => (a * b)⁻¹ * D (aff y b z))
    (heik : gInner k (aff y b x) (gradVec k D (aff y b x)) (gradVec k D (aff y b x)) = 1) :
    gInner h x (gradVec h f x) (gradVec h f x) = 1 := by
  rw [gradVec_congr hf]
  change gInner h x (gradVec h (fun z => (fun ξ => (a * b)⁻¹ * D ξ) (aff y b z)) x) _ = _
  have hg (g : MetricField n) (z : E n) (F : E n → ℝ) (hF : DifferentiableAt ℝ F z)
      (d : ℝ) : gradVec g (fun z => d * F z) z = d • gradVec g F z := by
    funext i
    simp only [gradVec, d1, fderiv_const_mul hF, smul_eq_mul,
      Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      change (g z)⁻¹ i j * (d * (fderiv ℝ F z) (axis j)) = _
      ring
  rw [gradVec_rescale ha hr (hD.const_mul _), hg _ _ _ hD, smul_smul,
    gInner_rescale hr, D1.gInner_smul_left, D1.gInner_smul_right, heik]
  field_simp

/-- The equal-metric right eikonal equation on a full neighborhood of each
near pair, including pairs on the outer boundary of the Near condition. -/
theorem tangentialAlpha_self_germ (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
    ∀ p ∈ C.Near m s, tangentialAlpha (C.h m s 0) (C.ell m s) =ᶠ[𝓝 p] fun _ => 1 := by
  obtain ⟨Λ, B, ρ, Cj, mp, hΛ, _, _, Hp⟩ := D4X.near_pack (n := n) K
  obtain ⟨R, hR, H⟩ := BG.uniform_distance_eikonal (n := n) Λ B hΛ
  have hLg : 0 < Real.sqrt (Lg n K) := Real.sqrt_pos.mpr (by linarith [one_le_Lg' (n := n) K])
  obtain ⟨ms, Hs⟩ := near_scaled_small (n := n) K (R / Real.sqrt (Lg n K)) (by positivity)
  refine ⟨mp + ms, fun m hm s hs C hC p hp => ?_⟩
  obtain ⟨_, G, _, _, _, _, Hgerm⟩ := Hp m (by omega) s hs C hC p hp
  set a := C.r m s p.2
  set b := bS K C m s p.2
  let k := kS K C m s p.2
  let h := C.h m s 0
  have hr := isRescale_kS K C m s p.2 G.a_pos.ne' G.b_pos.ne'
  let z := aff p.2 b
  have hz : Continuous z := by dsimp [z]; unfold aff; fun_prop
  have h1 : z p.1 ∈ ball (0 : E n) R := by
    have hh := (lt_div_iff₀ hLg).mp (Hs m (by omega) s hs C hC p hp)
    rw [mem_ball_zero_iff]
    change ‖b • (p.1 - p.2)‖ < R
    rw [norm_smul, Real.norm_of_nonneg G.b_pos.le]
    change (Real.sqrt (Lg n K) * C.β m s p.2) * ‖p.1 - p.2‖ < R
    convert hh using 1; ring
  have h2 : z p.2 ∈ ball (0 : E n) R := by
    change aff p.2 b p.2 ∈ _
    rw [aff_self]
    exact mem_ball_self hR
  have hdiag : ∀ᶠ q : P n in 𝓝 p, q.1 ≠ q.2 :=
    (isClosed_diagonal.isOpen_compl.mem_nhds hp.2.1)
  filter_upwards [(hz.comp continuous_fst).continuousAt.eventually (isOpen_ball.mem_nhds h1),
    (hz.comp continuous_snd).continuousAt.eventually (isOpen_ball.mem_nhds h2),
    hdiag, Hgerm.eventuallyEq_nhds] with q hq1 hq2 hqne hqg
  have he : z q.2 ≠ z q.1 := by
    intro he
    apply hqne
    have hsub : b • (q.2 - q.1) = (0 : E n) := by
      change b • (q.2 - p.2) = b • (q.1 - p.2) at he
      rw [show q.2 - q.1 = (q.2 - p.2) - (q.1 - p.2) by abel, smul_sub, he, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left G.b_pos.ne')).symm
  obtain ⟨hD, heik⟩ := H k G.smooth G.symm G.ell G.jets (z q.2, z q.1) hq2 hq1 he
  let D : E n → ℝ := fun u => dB k (u, z q.1)
  have hd : DifferentiableAt ℝ D (z q.2) :=
    show DifferentiableAt ℝ ((fun q : P n => dB k q) ∘ (fun u : E n => (u, z q.1))) (z q.2) from
      (hD.differentiableAt (by simp)).comp (z q.2) (differentiableAt_id.prodMk (differentiableAt_const _))
  have hf : (fun w => C.ell m s (q.1, w)) =ᶠ[𝓝 q.2] fun w => (a * b)⁻¹ * D (z w) := by
    have hslice : Continuous (fun w : E n => (q.1, w)) := by fun_prop
    filter_upwards [hslice.continuousAt.eventually hqg] with w hw
    dsimp [D, z]
    rw [hw, dB_comm]
  exact eikonal_rescale_germ G.a_pos.ne' G.b_pos.ne' hr hd hf heik


private theorem alpha_eq_inv_quad {g : MetricField n} {l : P n → ℝ} {p : P n}
    (hl : DifferentiableAt ℝ l p) (hg : (g p.2).PosDef) :
    tangentialAlpha g l p = ∑ i, ∑ j, (g p.2)⁻¹ i j * (PG.ry l p i * PG.ry l p j) := by
  unfold tangentialAlpha dyGrad
  rw [gradNorm_eq _ _ _ hg]
  simp only [← ry_fderiv_slice hl]

/-- Alpha differs from one by contracting the inverse metric difference
against the right differential of the distance. This equality holds as a germ. -/
theorem tangentialAlpha_sub_one_germ {g h : MetricField n} {l : P n → ℝ} {p : P n}
    (hl : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ l q)
    (hg : ∀ᶠ q in 𝓝 p, (g q.2).PosDef)
    (hh : ∀ᶠ q in 𝓝 p, (h q.2).PosDef)
    (he : tangentialAlpha h l =ᶠ[𝓝 p] fun _ => 1) :
    (fun q => tangentialAlpha g l q - 1) =ᶠ[𝓝 p]
      fun q => ∑ i, ∑ j, ((g q.2)⁻¹ - (h q.2)⁻¹) i j * (PG.ry l q i * PG.ry l q j) := by
  filter_upwards [hl, hg, hh, he] with q hq hqg hqh hqe
  rw [← hqe, alpha_eq_inv_quad hq hqg, alpha_eq_inv_quad hq hqh, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.sub_apply]; ring

private theorem abs_mul3_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * (b * c)| ≤ A * (B * C) := by
  rw [abs_mul, abs_mul]
  have hA := (abs_nonneg a).trans ha
  have hB := (abs_nonneg b).trans hb
  gcongr

/-- Coordinate contraction estimate for the scalar metric coefficient and its differential. -/
theorem tangentialAlpha_jet_bound {g h : MetricField n} {l : P n → ℝ} {p : P n}
    (hl : ContDiffAt ℝ 2 l p)
    (hg : ∀ᶠ q in 𝓝 p, (g q.2).PosDef) (hh : ∀ᶠ q in 𝓝 p, (h q.2).PosDef)
    (he : tangentialAlpha h l =ᶠ[𝓝 p] fun _ => 1)
    {r L A B : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hfirst : ∀ i, |PG.ry l p i| ≤ A / r)
    (hsecond : ∀ i w, |fderiv ℝ (fun q => PG.ry l q i) p w| ≤ A / (L * r ^ 2) * ‖w‖)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun q : P n => ((g q.2)⁻¹ - (h q.2)⁻¹) i j) p)
    (hval : ∀ i j, |((g p.2)⁻¹ - (h p.2)⁻¹) i j| ≤ B * r ^ 4)
    (hder : ∀ i j w, |fderiv ℝ (fun q : P n => ((g q.2)⁻¹ - (h q.2)⁻¹) i j) p w|
      ≤ B * r ^ 3 / L * ‖w‖) :
    |tangentialAlpha g l p - 1| ≤ (n : ℝ) ^ 2 * B * A ^ 2 * r ^ 2 ∧
    ∀ w, |fderiv ℝ (tangentialAlpha g l) p w| ≤
      3 * (n : ℝ) ^ 2 * B * A ^ 2 * (r / L) * ‖w‖ := by
  let D := fun (i j : Fin n) (q : P n) => ((g q.2)⁻¹ - (h q.2)⁻¹) i j
  let R := fun (i : Fin n) (q : P n) => PG.ry l q i
  let F := fun q : P n => ∑ i, ∑ j, D i j q * (R i q * R j q)
  have hR (i : Fin n) : DifferentiableAt ℝ (R i) p :=
    ((hl.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hEq : (fun q => tangentialAlpha g l q - 1) =ᶠ[𝓝 p] F :=
    tangentialAlpha_sub_one_germ ((hl.eventually (by norm_num)).mono
      fun _ hq => hq.differentiableAt (by norm_num)) hg hh he
  constructor
  · have hv : tangentialAlpha g l p - 1 = F p := hEq.self_of_nhds
    rw [hv]
    calc
      _ ≤ n * (n * (B * r ^ 4 * (A / r * (A / r)))) :=
        D1.cc_abs_sum_le fun i => D1.cc_abs_sum_le fun j =>
          abs_mul3_le (hval i j) (hfirst i) (hfirst j)
      _ = _ := by field_simp
  · intro w
    have hEq' : tangentialAlpha g l =ᶠ[𝓝 p] fun q => F q + 1 := by
      filter_upwards [hEq] with q hq
      change tangentialAlpha g l q - 1 = F q at hq
      linarith
    rw [hEq'.fderiv_eq, fderiv_add_const]
    have hformula : fderiv ℝ F p w =
        ∑ i, ∑ j, (fderiv ℝ (D i j) p w * (R i p * R j p) +
          D i j p * (fderiv ℝ (R i) p w * R j p) +
          D i j p * (R i p * fderiv ℝ (R j) p w)) := by
      unfold F
      rw [Idx.fderiv_sum_apply Finset.univ (f := fun i q => ∑ j, D i j q * (R i q * R j q)) (fun i _ => DifferentiableAt.fun_sum fun j _ =>
        (hdiff i j).mul ((hR i).mul (hR j)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Idx.fderiv_sum_apply Finset.univ (f := fun j q => D i j q * (R i q * R j q)) (fun j _ => (hdiff i j).mul ((hR i).mul (hR j)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      change fderiv ℝ (fun q => D i j q * (R i q * R j q)) p w = _
      have hij : DifferentiableAt ℝ (D i j) p := hdiff i j
      have hprod : DifferentiableAt ℝ (fun q => R i q * R j q) p := (hR i).mul (hR j)
      rw [fderiv_fun_mul hij hprod, fderiv_fun_mul (hR i) (hR j)]
      simp
      ring
    rw [hformula]
    calc
      _ ≤ n * (n * ((B * r ^ 3 / L * ‖w‖) * (A / r * (A / r)) +
        B * r ^ 4 * ((A / (L * r ^ 2) * ‖w‖) * (A / r)) +
        B * r ^ 4 * ((A / r) * (A / (L * r ^ 2) * ‖w‖)))) := by
        apply D1.cc_abs_sum_le
        intro i
        apply D1.cc_abs_sum_le
        intro j
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_mul3_le (hder i j w) (hfirst i) (hfirst j))
            (abs_mul3_le (hval i j) (hsecond i w) (hfirst j))))
          (abs_mul3_le (hval i j) (hfirst i) (hsecond j w)))
      _ = _ := by field_simp; ring


theorem h_posDef_on (C : Collar n) {m : ℕ} {s : ℝ} {y : E n} (j : Fin 2)
    (hs : 0 < s) (hy : y ∈ C.Ω) : (C.h m s j y).PosDef := by
  unfold Collar.h
  have hr := BG.Collar_r_pos C (m := m) hs y
  exact (D1.cc_gam_posDef C j hy).smul (by positivity)

private theorem h_posDef_eventually (C : Collar n) {m : ℕ} {s : ℝ} {p : P n}
    (hs : 0 < s) (hy : p.2 ∈ C.Ωc) (j : Fin 2) : ∀ᶠ q in 𝓝 p, (C.h m s j q.2).PosDef := by
  filter_upwards [continuous_snd.continuousAt.eventually (C.Ωc.isOpen.mem_nhds hy)] with q hq
  exact h_posDef_on C j hs (C.Ωc_sub hq)

private theorem inverse_diff_differentiableAt {K : ℕ → ℝ} (C : Collar n)
    (hC : C.Bounded K) {m : ℕ} {s : ℝ} (hs : 0 < s) {y : E n} (hy : y ∈ C.Ωc)
    (i j : Fin n) :
    DifferentiableAt ℝ (fun z => ((C.h m s 1 z)⁻¹ - (C.h m s 0 z)⁻¹) i j) y := by
  have hev : (fun z => ((C.h m s 1 z)⁻¹ - (C.h m s 0 z)⁻¹) i j) =ᶠ[𝓝 y]
      fun z => Real.exp (2 * C.vr m s z) * ((C.gam 1 z)⁻¹ - (C.gam 0 z)⁻¹) i j := by
    filter_upwards [C.Ωc.isOpen.mem_nhds hy] with z hz
    rw [D1.cc_inv_h C hC hs hy 1 (C.Ωc_sub hz), D1.cc_inv_h C hC hs hy 0 (C.Ωc_sub hz),
      ← smul_sub, Matrix.smul_apply, smul_eq_mul, D1.cc_exp_two_vr C m hs]
  have hvr : DifferentiableAt ℝ (C.vr m s) y :=
    (D1.cc_vr_contDiffAt C hC hs hy).differentiableAt (by simp)
  exact ((hvr.const_mul 2).exp.mul (D1.cc_Δ_diff C hC hs hy i j)).congr_of_eventuallyEq hev

/-- Uniform bounds for the actual unequal-metric alpha coefficient and its
differential, with the latter measured in Euclidean coordinates. -/
theorem tangentialAlpha_collar_jets (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ A > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n,
    C.Bounded K → C.MetricBound C₀ m s → ∀ p ∈ C.Near m s,
    let l := C.ell m s
    let L := l p
    let r := C.r m s p.2
    let α := tangentialAlpha (C.h m s 1) l
    1 ≤ L → |α p - 1| ≤ A * r ^ 2 ∧
      ∀ w, |fderiv ℝ α p w| ≤ A * (r / L) * ‖w‖ := by
  obtain ⟨Ae, me, He⟩ := ell_coordinate_jets (n := n) K
  obtain ⟨ma, Ha⟩ := tangentialAlpha_self_germ (n := n) K
  obtain ⟨mf, Hf⟩ := ell_smooth_germ (n := n) K
  obtain ⟨ms, Hs⟩ := energy_scales_small (n := n) K 1 (by norm_num)
  obtain ⟨Cv, Hv⟩ := D1.jet_bound (n := n) K 1 le_rfl
  set B : ℝ := |C₀| * (1 + 2 * |Cv|) * (1 + n)
  have hB : 0 ≤ B := by positivity
  refine ⟨1 + 3 * n ^ 2 * B * Ae ^ 2, by positivity, 2 + me + ma + mf + ms, ?_⟩
  intro m hm s hs C hC hM p hp
  dsimp only
  intro hL
  set l := C.ell m s
  set L := l p
  set r := C.r m s p.2
  set β := C.β m s p.2
  have hr : 0 < r := BG.Collar_r_pos C hs.1 p.2
  have hLp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨hβ, -, hscale⟩ := Hs m (by omega) s hs C hC p hp
  change 1 ≤ β at hβ
  change L * r * β ^ 2 ≤ 1 at hscale
  have hβ0 := zero_le_one.trans hβ
  have hβ2 : β ≤ β ^ 2 := by nlinarith [mul_nonneg hβ0 (sub_nonneg.mpr hβ)]
  have hscale' : L * r * β ≤ 1 :=
    (mul_le_mul_of_nonneg_left hβ2 (by positivity)).trans hscale
  have hy := hp.1
  rw [C.Y_def] at hy
  have hyc := hy.1
  have ht : C.t p.2 ≤ 1 / 16 := by
    have hh := (abs_le.mp hy.2.2).2
    unfold Collar.t
    linarith [C.t₀_small]
  obtain ⟨f, hf, heq⟩ := Hf m (by omega) s hs C hC p hp
  have hl : ContDiffAt ℝ 2 l p :=
    (hf.contDiffAt.of_le (by simp)).congr_of_eventuallyEq heq.symm
  have hfirst (i : Fin n) : |PG.ry l p i| ≤ Ae / r := by
    have hh := (He m (by omega) s hs C hC p hp (ey i) (ey i)).1
    have haxis : ‖(ey i : P n)‖ = 1 := by simp [ey, Prod.norm_mk, cubic_norm_axis]
    simpa only [PG.ry, haxis, mul_one, div_eq_mul_inv] using hh
  have hsecond (i : Fin n) (w : P n) :
      |fderiv ℝ (fun q => PG.ry l q i) p w| ≤ Ae / (L * r ^ 2) * ‖w‖ := by
    have hh := (He m (by omega) s hs C hC p hp w (ey i)).2
    have haxis : ‖(ey i : P n)‖ = 1 := by simp [ey, Prod.norm_mk, cubic_norm_axis]
    simpa only [PG.ry, haxis, mul_one, div_eq_mul_inv] using hh
  have hΔ₀ (i j : Fin n) := (hM p.2 hp.1 i j).1.trans
    (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg r))
  have hΔ₁ (i j : Fin n) := (hM p.2 hp.1 i j).2.trans
    (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg r))
  have hv (k : Fin n) : |d1 (C.vr m s) k p.2| ≤ |Cv| * β := by
    have hv' := Hv m (by omega) s hs C hC p.2 hyc ht
    rw [pow_one] at hv'
    exact (D1.cc_abs_d1_le_one _ _ _).trans
      (hv'.trans (mul_le_mul_of_nonneg_right (le_abs_self Cv) hβ0))
  have hD (i j : Fin n) := inverse_diff_differentiableAt C hC (m := m) hs.1 hyc i j
  have hdiff (i j : Fin n) :
      DifferentiableAt ℝ (fun q : P n => ((C.h m s 1 q.2)⁻¹ - (C.h m s 0 q.2)⁻¹) i j) p :=
    (hD i j).comp p differentiableAt_snd
  have hval (i j : Fin n) : |((C.h m s 1 p.2)⁻¹ - (C.h m s 0 p.2)⁻¹) i j| ≤ B * r ^ 4 := by
    calc
      _ ≤ r ^ 2 * (|C₀| * r ^ 2) := D1.cc_D_entry C hC hs.1 hyc hΔ₀ i j
      _ = |C₀| * r ^ 4 := by ring
      _ ≤ _ := by
        gcongr
        calc
          _ ≤ |C₀| * (1 + 2 * |Cv|) := le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (by positivity))
          _ ≤ B := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hder (i j : Fin n) (w : P n) :
      |fderiv ℝ (fun q : P n => ((C.h m s 1 q.2)⁻¹ - (C.h m s 0 q.2)⁻¹) i j) p w|
        ≤ B * r ^ 3 / L * ‖w‖ := by
    let D : E n → ℝ := fun z => ((C.h m s 1 z)⁻¹ - (C.h m s 0 z)⁻¹) i j
    have hfder : fderiv ℝ (D ∘ Prod.snd) p w = fderiv ℝ D p.2 w.2 :=
      congrArg (fun F : P n →L[ℝ] ℝ => F w)
        ((hD i j).hasFDerivAt.comp p hasFDerivAt_snd).fderiv
    change |fderiv ℝ (D ∘ Prod.snd) p w| ≤ _
    rw [hfder, D1.cc_fderiv_apply]
    calc
      _ ≤ n * (‖w‖ * (r ^ 2 * (|C₀| * r ^ 2) * (1 + 2 * (|Cv| * β)))) := by
        apply D1.cc_abs_sum_le
        intro k
        rw [abs_mul]
        exact mul_le_mul
          ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w.2 k : |w.2 k| ≤ ‖w.2‖).trans
            (norm_snd_le w))
          (D1.cc_d1D_entry C hC hs.1 hyc hΔ₀ hΔ₁ hv i j k) (abs_nonneg _) (norm_nonneg _)
      _ ≤ n * (‖w‖ * (r ^ 2 * (|C₀| * r ^ 2) * ((1 + 2 * |Cv|) * β))) := by
        gcongr
        linarith
      _ = (|C₀| * (1 + 2 * |Cv|) * n) * (L * r * β) * r ^ 3 / L * ‖w‖ := by
        field_simp
      _ ≤ B * 1 * r ^ 3 / L * ‖w‖ := by
        gcongr
        · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ = _ := by rw [mul_one]
  obtain ⟨hvα, hdα⟩ := tangentialAlpha_jet_bound hl
    (h_posDef_eventually C hs.1 hyc 1) (h_posDef_eventually C hs.1 hyc 0)
    (Ha m (by omega) s hs C hC p hp) hr hLp hfirst hsecond hdiff hval hder
  constructor
  · refine hvα.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith [show 0 ≤ (n : ℝ) ^ 2 * B * Ae ^ 2 by positivity]
  · intro w
    refine (hdα w).trans ?_
    gcongr
    linarith


theorem h_entry_differentiableAt {K : ℕ → ℝ} (C : Collar n)
    (hC : C.Bounded K) {m : ℕ} {s : ℝ} (hs : 0 < s) {y : E n} (hy : y ∈ C.Ωc)
    (j : Fin 2) (i k : Fin n) : DifferentiableAt ℝ (fun z => C.h m s j z i k) y := by
  have hyΩ := C.Ωc_sub hy
  have hgm : ContDiffAt ℝ ∞ (fun z => C.gm j z i k) y :=
    (C.gm_smooth j i k y hyΩ).contDiffAt (C.Ω.isOpen.mem_nhds hyΩ)
  have hv := D1.cc_vr_contDiffAt C hC (m := m) hs hy
  rw [D1.cc_h_conf' C m hs]
  unfold D1.ccConf Collar.gam
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hq : ContDiff ℝ ∞ (fun z : E n => z C.vert) :=
    (EuclideanSpace.proj C.vert : E n →L[ℝ] ℝ).contDiff
  exact (((contDiffAt_const.mul hv).exp).mul
    ((contDiffAt_const.mul (contDiffAt_const.mul hq.contDiffAt)).exp.mul hgm)).differentiableAt (by simp)

theorem h_symm_eventually (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s)
    {y : E n} (hy : y ∈ C.Ωc) (j : Fin 2) :
    ∀ᶠ z in 𝓝 y, (C.h m s j z).transpose = C.h m s j z := by
  filter_upwards [C.Ωc.isOpen.mem_nhds hy] with z hz
  exact (h_posDef_on C j hs (C.Ωc_sub hz)).isHermitian

/-- Squared divergence bound for the unequal-metric tangential flux. -/
theorem tangential_divergence_small (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ M > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
    ∀ C : Collar n, C.Bounded K → C.MetricBound C₀ m s → ∀ p ∈ C.Near m s,
    let h := C.h m s 0
    let g := C.h m s 1
    let l := C.ell m s
    let r := C.r m s p.2
    1 ≤ l p → ∀ u : P n → ℝ, ContDiffAt ℝ 2 u p →
    let P := gIn h p.1 (WithLp.toLp 2 (dxGrad h u p)) (WithLp.toLp 2 (dxGrad h u p))
    (covDiv (blockMetric h g) (energyFlux (tangentialA h g l) (u ∘ (PU.pe n).symm))
      (PU.pe n p)) ^ 2 ≤
      M * ((lap h (fun x => u (x,p.2)) p.1) ^ 2 + (lap g (fun y => u (p.1,y)) p.2) ^ 2)
      + ε * r ^ 2 * C.β m s p.2 * P := by
  obtain ⟨A, hA, mA, HA⟩ := tangentialAlpha_collar_jets (n := n) K C₀
  obtain ⟨Λ, B, ρ, CJ, mP, hΛ, hρ, hρ4, HP⟩ := D4X.near_pack (n := n) K
  obtain ⟨mF, HF⟩ := ell_smooth_germ (n := n) K
  obtain ⟨mS, HS⟩ := energy_scales_small (n := n) K 1 (by norm_num)
  refine ⟨3 * (1 + A) ^ 2, by positivity, fun ε hε => ?_⟩
  let δ := min 1 (Real.sqrt (ε / (3 * A ^ 2 * Λ)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨mR, HR⟩ := radius_small_at_Y (n := n) hδ
  refine ⟨mA + mP + mF + mS + mR, ?_⟩
  intro m hm s hs C hC hM p hp
  dsimp only
  intro hL u hu
  set h := C.h m s 0
  set g := C.h m s 1
  set l := C.ell m s
  set L := l p
  set r := C.r m s p.2
  set β := C.β m s p.2
  set α := tangentialAlpha g l
  set V := WithLp.toLp 2 (dxGrad h u p)
  set P := gIn h p.1 V V
  have hr : 0 < r := BG.Collar_r_pos C hs.1 p.2
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hrδ : r ≤ δ := (HR m (by omega) s hs C p.2 hp.1).le
  have hr1 : r ≤ 1 := hrδ.trans (min_le_left _ _)
  have hβ := (HS m (by omega) s hs C hC p hp).1
  change 1 ≤ β at hβ
  obtain ⟨hα, hdα⟩ := HA m (by omega) s hs C hC hM p hp hL
  obtain ⟨f, hf, hfeq⟩ := HF m (by omega) s hs C hC p hp
  have hl : ContDiffAt ℝ 2 l p :=
    (hf.contDiffAt.of_le (by simp)).congr_of_eventuallyEq hfeq.symm
  obtain ⟨_, G, hξρ, _, _, _, _⟩ := HP m (by omega) s hs C hC p hp
  set b := bS K C m s p.2
  set ξ := aff p.2 b p.1
  have hξ : ξ ∈ ball (0 : E n) 1 := mem_ball_zero_iff.mpr (hξρ.trans_le (hρ4.trans (by norm_num)))
  have hx : p.1 ∈ C.Ωc := by
    have hx := G.sub hξ
    change p.2 + b⁻¹ • ξ ∈ C.Ωc at hx
    rwa [show p.2 + b⁻¹ • ξ = p.1 by
      dsimp [ξ]; unfold aff
      rw [smul_smul, inv_mul_cancel₀ G.b_pos.ne', one_smul]
      abel] at hx
  have hy := hp.1
  rw [C.Y_def] at hy
  have hxp := h_posDef_on C (m := m) 0 hs.1 (C.Ωc_sub hx)
  have hyp := h_posDef_on C (m := m) 1 hs.1 (C.Ωc_sub hy.1)
  have hxd := h_entry_differentiableAt C hC (m := m) hs.1 hx 0
  have hyd := h_entry_differentiableAt C hC (m := m) hs.1 hy.1 1
  have hD := covDiv_tangentialA (g₁ := h) (g₂ := g) hxp.det_pos hyp.det_pos
    (h_symm_eventually C hs.1 hx 0) (h_symm_eventually C hs.1 hy.1 1) hxd hyd hl hu
  have hαd := tangentialAlpha_differentiableAt hyd hyp.det_pos.ne' hl
  have hcor : coordDot (fun i => d1 (fun x => α (x,p.2)) i p.1) (dxGrad h u p)
      = fderiv ℝ α p (V, 0) := by
    have hfr : fderiv ℝ (fun x => α (x,p.2)) p.1 V = fderiv ℝ α p (V, 0) := by
      exact congrArg (fun F : E n →L[ℝ] ℝ => F V)
        (hαd.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
    rw [← hfr, D1.cc_fderiv_apply]
    unfold coordDot
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hαabs : |α p| ≤ 1 + A := calc
    _ ≤ |α p - 1| + 1 := by
      simpa using abs_sub_le (α p) 1 0
    _ ≤ A * r ^ 2 + 1 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hA.le (show 0 ≤ 1 - r ^ 2 by nlinarith)]
  have hαsq : α p ^ 2 ≤ (1 + A) ^ 2 := by
    rw [← sq_abs (α p)]
    exact pow_le_pow_left₀ (abs_nonneg _) hαabs 2
  have hVind := D4X.norm_sq_le_gIn G.a_pos hΛ
    (isRescale_kS K C m s p.2 G.a_pos.ne' G.b_pos.ne') (fun v => (G.ell ξ hξ v).1) V
  change ‖V‖ ^ 2 ≤ r ^ 2 * Λ * P at hVind
  have hP : 0 ≤ P := nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans hVind) (by positivity : 0 < r ^ 2 * Λ)
  set T := fderiv ℝ α p (V, 0)
  have hT : T ^ 2 ≤ (A * (r / L)) ^ 2 * ‖V‖ ^ 2 := by
    have hT' : |T| ≤ A * (r / L) * ‖V‖ := by
      simpa only [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] using hdα (V, 0)
    rw [← sq_abs T, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hT' 2
  have hr2 : r ^ 2 ≤ ε / (3 * A ^ 2 * Λ) := by
    have hlt := hrδ.trans (min_le_right _ _)
    exact (pow_le_pow_left₀ hr.le hlt 2).trans_eq (Real.sq_sqrt (by positivity))
  have hsmall : 3 * T ^ 2 ≤ ε * r ^ 2 * β * P := calc
    _ ≤ 3 * ((A * (r / L)) ^ 2 * (r ^ 2 * Λ * P)) :=
      mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left hVind (sq_nonneg _))) (by norm_num)
    _ = (3 * A ^ 2 * Λ * r ^ 2) * (r ^ 2 * P) / L ^ 2 := by ring
    _ ≤ ε * (r ^ 2 * P) / L ^ 2 := by
      gcongr
      exact (le_div_iff₀' (by positivity)).mp hr2
    _ ≤ ε * (r ^ 2 * P) / 1 := by
      gcongr
      simpa using pow_le_pow_left₀ zero_le_one hL 2
    _ ≤ _ := by
      rw [div_one, show ε * (r ^ 2 * P) = ε * r ^ 2 * 1 * P by ring]
      gcongr
  rw [hD, hcor]
  let X := lap h (fun x => u (x,p.2)) p.1
  let Y := lap g (fun y => u (p.1,y)) p.2
  change (α p * X - Y + T) ^ 2 ≤ 3 * (1 + A) ^ 2 * (X ^ 2 + Y ^ 2) + _
  have hA2 : 1 ≤ (1 + A) ^ 2 := by nlinarith [sq_nonneg A]
  calc
    _ ≤ 3 * ((α p * X) ^ 2 + Y ^ 2 + T ^ 2) := by
      nlinarith [sq_nonneg (α p * X + Y), sq_nonneg (α p * X - T), sq_nonneg (Y + T)]
    _ ≤ 3 * (1 + A) ^ 2 * (X ^ 2 + Y ^ 2) + 3 * T ^ 2 := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hαsq (sq_nonneg X),
        mul_le_mul_of_nonneg_right hA2 (sq_nonneg Y)]
    _ ≤ _ := add_le_add_right hsmall _


/-- The product flux as a pair of vectors for use in directional derivatives. -/
def tangentialDirection (h g : MetricField n) (l u : P n → ℝ) (p : P n) : P n :=
  (tangentialAlpha g l p • WithLp.toLp 2 (dxGrad h u p), -WithLp.toLp 2 (dyGrad g u p))

theorem energyFlux_eq_tangentialDirection (h g : MetricField n) (l : P n → ℝ)
    {u : P n → ℝ} {p : P n} (hu : DifferentiableAt ℝ u p) :
    energyFlux (tangentialA h g l) (u ∘ (PU.pe n).symm) (PU.pe n p) =
      fun i => PU.pe n (tangentialDirection h g l u p) i := by
  funext i
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
  rw [tangentialA_energyFlux h g l hu]
  cases a with
  | inl i => rw [finSumFinEquiv_apply_left, PU.pe_castAdd]; rfl
  | inr i => rw [finSumFinEquiv_apply_right, PU.pe_natAdd]; rfl

private theorem covector_pair_pe (V : P n) {l : P n → ℝ} {p : P n}
    (hl : DifferentiableAt ℝ l p) :
    coordDot (fun i => d1 (l ∘ (PU.pe n).symm) i (PU.pe n p)) (fun i => PU.pe n V i) =
      fderiv ℝ l p V := by
  have hcomp : fderiv ℝ (l ∘ (PU.pe n).symm) (PU.pe n p) (PU.pe n V) =
      fderiv ℝ l p V := by
    have H : DifferentiableAt ℝ l ((PU.pe n).symm (PU.pe n p)) := by simpa using hl
    rw [(H.hasFDerivAt.comp (PU.pe n p) (PU.pe n).symm.hasFDerivAt).fderiv]
    simp
  rw [← hcomp, D1.cc_fderiv_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem tangentialA_symmetric (h g : MetricField n) (l : P n → ℝ) (p : P n)
    (hh : (h p.1).transpose = h p.1) (hg : (g p.2).transpose = g p.2) :
    ∀ i j, tangentialA h g l (PU.pe n p) i j = tangentialA h g l (PU.pe n p) j i := by
  have hh' : ((h p.1)⁻¹).transpose = (h p.1)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hh]
  have hg' : ((g p.2)⁻¹).transpose = (g p.2)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hg]
  intro i j
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
  rw [tangentialA_entries, tangentialA_entries]
  cases a <;> cases b <;> simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply,
    Matrix.neg_apply]
  · congr 1
    exact (congrFun (congrFun hh' _ ) _).symm
  · congr 1
    exact (congrFun (congrFun hg' _ ) _).symm

/-- The scalar transport in the Rellich current is the distance differential
evaluated on the actual unequal-metric flux of the test function. -/
theorem tangential_transport_eq (h g : MetricField n) {l u : P n → ℝ} {p : P n}
    (hh : (h p.1).transpose = h p.1) (hg : (g p.2).transpose = g p.2)
    (hl : DifferentiableAt ℝ l p) (hu : DifferentiableAt ℝ u p) :
    coordDot (energyFlux (tangentialA h g l) (l ∘ (PU.pe n).symm) (PU.pe n p))
      (fun i => d1 (u ∘ (PU.pe n).symm) i (PU.pe n p)) =
        fderiv ℝ l p (tangentialDirection h g l u p) := by
  rw [show coordDot (energyFlux (tangentialA h g l) (l ∘ (PU.pe n).symm) (PU.pe n p))
      (fun i => d1 (u ∘ (PU.pe n).symm) i (PU.pe n p)) =
      coordDot (fun i => d1 (u ∘ (PU.pe n).symm) i (PU.pe n p))
        (energyFlux (tangentialA h g l) (l ∘ (PU.pe n).symm) (PU.pe n p)) from
    Finset.sum_congr rfl fun i _ => mul_comm _ _]
  rw [show coordDot (fun i => d1 (u ∘ (PU.pe n).symm) i (PU.pe n p))
        (energyFlux (tangentialA h g l) (l ∘ (PU.pe n).symm) (PU.pe n p)) =
      coordDot (fun i => d1 (l ∘ (PU.pe n).symm) i (PU.pe n p))
        (energyFlux (tangentialA h g l) (u ∘ (PU.pe n).symm) (PU.pe n p)) from
    energyFlux_pair_symm (tangentialA_symmetric h g l p hh hg) _ _]
  rw [energyFlux_eq_tangentialDirection h g l hu, covector_pair_pe _ hl]


theorem covD2_tangentialA_contraction (h g : MetricField n) {l F U : P n → ℝ} {p : P n}
    (hh : (h p.1).det ≠ 0) (hg : (g p.2).det ≠ 0)
    (hs₁ : ∀ᶠ x in 𝓝 p.1, (h x).transpose = h x)
    (hs₂ : ∀ᶠ y in 𝓝 p.2, (g y).transpose = g y)
    (hd₁ : ∀ i j, DifferentiableAt ℝ (fun x => h x i j) p.1)
    (hd₂ : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) p.2)
    (hα : DifferentiableAt ℝ (tangentialAlpha g l) p)
    (hF : DifferentiableAt ℝ F p) (hU : DifferentiableAt ℝ U p) (W : P n) :
    (∑ i, (PU.pe n W) i * (∑ j, ∑ k, covD2 (blockMetric h g) (tangentialA h g l)
      (PU.pe n p) i j k * d1 (F ∘ (PU.pe n).symm) j (PU.pe n p) *
      d1 (U ∘ (PU.pe n).symm) k (PU.pe n p))) =
      fderiv ℝ (tangentialAlpha g l) p W *
        coordDot (fun j => d1 (fun x => F (x,p.2)) j p.1) (dxGrad h U p) := by
  let α := tangentialAlpha g l
  have H (i : Fin (n+n)) :
      (∑ j, ∑ k, covD2 (blockMetric h g) (tangentialA h g l) (PU.pe n p) i j k *
        d1 (F ∘ (PU.pe n).symm) j (PU.pe n p) * d1 (U ∘ (PU.pe n).symm) k (PU.pe n p)) =
        d1 (α ∘ (PU.pe n).symm) i (PU.pe n p) *
          coordDot (fun j => d1 (fun x => F (x,p.2)) j p.1) (dxGrad h U p) := by
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp_rw [← finSumFinEquiv.sum_comp (g := fun k => _ * _ * d1 (U ∘ (PU.pe n).symm) k (PU.pe n p))]
    simp only [Fintype.sum_sum_type, covD2_tangentialA h g l p hh hg hs₁ hs₂ hd₁ hd₂ hα,
      zero_mul, Finset.sum_const_zero, add_zero, d1_comp_pe_symm_real_slice hF,
      d1_comp_pe_symm_real_slice hU]
    unfold coordDot dxGrad gradVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change d1 (α ∘ (PU.pe n).symm) (finSumFinEquiv a) (PU.pe n p) * _ * _ * _ = _
    ring
  simp_rw [H, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  rw [← covector_pair_pe W hα]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _


theorem tangential_fluxEnergy_eq (h g : MetricField n) (l : P n → ℝ)
    {u : P n → ℝ} {p : P n} (hu : DifferentiableAt ℝ u p) :
    fluxEnergy (tangentialA h g l) (u ∘ (PU.pe n).symm) (PU.pe n p) =
      fderiv ℝ u p (tangentialDirection h g l u p) := by
  unfold fluxEnergy
  rw [energyFlux_eq_tangentialDirection h g l hu, covector_pair_pe _ hu]

/-- The mixed and quadratic Rellich contractions of the differentiated
coefficient, expressed by derivatives of the single coefficient alpha. -/
theorem tangentialRellich_coefficient_errors (h g : MetricField n) {l u : P n → ℝ} {p : P n}
    (hh : (h p.1).PosDef) (hg : (g p.2).PosDef)
    (hs₁ : ∀ᶠ x in 𝓝 p.1, (h x).transpose = h x)
    (hs₂ : ∀ᶠ y in 𝓝 p.2, (g y).transpose = g y)
    (hd₁ : ∀ i j, DifferentiableAt ℝ (fun x => h x i j) p.1)
    (hd₂ : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) p.2)
    (hl : ContDiffAt ℝ 2 l p) (hu : DifferentiableAt ℝ u p) :
    let A := tangentialA h g l
    let q := PU.pe n p
    let F := energyFlux A (u ∘ (PU.pe n).symm) q
    let X := energyFlux A (l ∘ (PU.pe n).symm) q
    let du := fun i => d1 (u ∘ (PU.pe n).symm) i q
    let dl := fun i => d1 (l ∘ (PU.pe n).symm) i q
    let C := covD2 (blockMetric h g) A q
    let α := tangentialAlpha g l
    let U := dxGrad h u p
    let L := dxGrad h l p
    (∑ i, (∑ j, (∑ k, C i j k * dl k) * du j) * F i) =
      fderiv ℝ α p (tangentialDirection h g l u p) * gInner h p.1 L U ∧
    (∑ i, X i * (∑ j, ∑ k, C i j k * du j * du k)) =
      fderiv ℝ α p (tangentialDirection h g l l p) * gInner h p.1 U U := by
  dsimp only
  have hl' := hl.differentiableAt (by norm_num)
  have hα := tangentialAlpha_differentiableAt hd₂ hg.det_pos.ne' hl
  let HC (F U : P n → ℝ) := covD2_tangentialA_contraction h g (F := F) (U := U) hh.det_pos.ne' hg.det_pos.ne' hs₁ hs₂ hd₁ hd₂ hα
  constructor
  · rw [energyFlux_eq_tangentialDirection h g l hu]
    convert HC u l hu hl' (tangentialDirection h g l u p) using 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    · simp only [dxGrad, cotangent_grad_eq_inner hh]
  · rw [energyFlux_eq_tangentialDirection h g l hl', HC u u hu hu]
    simp only [dxGrad, cotangent_grad_eq_inner hh]


/-- The dimensionless bulk from the weighted Rellich identity. -/
def tangentialBulk (k : ℝ) (h g : MetricField n) (l u : P n → ℝ) (p : P n) : ℝ :=
  let a := tangentialA h g l
  let q := PU.pe n p
  let fl := l ∘ (PU.pe n).symm
  let fu := u ∘ (PU.pe n).symm
  let X := energyFlux a fl
  let F := energyFlux a fu q
  let du := fun i => d1 fu i q
  let dl := fun i => d1 fl i q
  let C := covD2 (blockMetric h g) a q
  2 * (k-1) * (coordDot (X q) du) ^ 2 + 2 * l p * covHess (blockMetric h g) fl q F F -
    l p * covDiv (blockMetric h g) X q * fluxEnergy a fu q +
    2 * l p * (∑ i, (∑ j, (∑ k, C i j k * dl k) * du j) * F i) -
    l p * ∑ i, X q i * (∑ j, ∑ k, C i j k * du j * du k)

theorem tangentialBulk_reduced (k : ℝ) (h g : MetricField n) {l u : P n → ℝ} {p : P n}
    (hh : (h p.1).PosDef) (hg : (g p.2).PosDef)
    (hs₁ : ∀ᶠ x in 𝓝 p.1, (h x).transpose = h x)
    (hs₂ : ∀ᶠ y in 𝓝 p.2, (g y).transpose = g y)
    (hd₁ : ∀ i j, DifferentiableAt ℝ (fun x => h x i j) p.1)
    (hd₂ : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) p.2)
    (hl : ContDiffAt ℝ 2 l p) (hu : DifferentiableAt ℝ u p) :
    let α := tangentialAlpha g l
    let F := tangentialDirection h g l u p
    let X := tangentialDirection h g l l p
    let U := dxGrad h u p
    let L := dxGrad h l p
    let d := l p * covDiv (blockMetric h g) (energyFlux (tangentialA h g l)
      (l ∘ (PU.pe n).symm)) (PU.pe n p)
    tangentialBulk k h g l u p =
      2 * (k-1) * (fderiv ℝ l p F) ^ 2 + 2 * (l p * prodHess h g l p F.1 F.2) -
      d * fderiv ℝ u p F + l p * (2 * fderiv ℝ α p F * gInner h p.1 L U -
        fderiv ℝ α p X * gInner h p.1 U U) := by
  dsimp only
  have hL := hl.differentiableAt (by norm_num)
  obtain ⟨h₁,h₂⟩ := tangentialRellich_coefficient_errors h g hh hg hs₁ hs₂ hd₁ hd₂ hl hu
  unfold tangentialBulk
  dsimp only
  rw [tangential_transport_eq h g hh.isHermitian hg.isHermitian hL hu,
    tangential_fluxEnergy_eq h g l hu, h₁, h₂, energyFlux_eq_tangentialDirection h g l hu]
  have hH := covHess_blockMetric h g hl hh.det_pos.ne' hg.det_pos.ne' hd₁ hd₂
    (tangentialDirection h g l u p).1 (tangentialDirection h g l u p).2
  rw [show (((tangentialDirection h g l u p).1, (tangentialDirection h g l u p).2) : P n) =
    tangentialDirection h g l u p from Prod.eta _] at hH
  rw [hH]
  ring

end LocalCalderon.Thm21.Geom.Energy
