module

public import Proof.LocalCalderon.CollarF1CurrentIntegrals
public import Proof.LocalCalderon.CollarF1IndexAlgebra
public import Proof.LocalCalderon.CollarF1PrincipalEnergy
import Proof.LocalCalderon.CollarF1BulkAssembly
import Proof.LocalCalderon.CollarD5Tangent
import Proof.LocalCalderon.CollarD4XRad
import Proof.LocalCalderon.CollarF1Scale
import Proof.LocalCalderon.CollarD4J
import Proof.LocalCalderon.CollarD5Dual
import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set Filter MeasureTheory D4Local TauCeti
open scoped ContDiff Topology
variable {n : ℕ}

private theorem two_mul_lower {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    -(t * x ^ 2 + t⁻¹ * y ^ 2) ≤ 2 * x * y := by
  have h := mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg (t * x + y))
  have he : t⁻¹ * (t * x + y) ^ 2 = t * x ^ 2 + 2 * x * y + t⁻¹ * y ^ 2 := by
    field_simp
    ring
  rw [he] at h
  linarith

private theorem tangent_scalar_lower {c M ε θ δ L S η P Q F v P_u B : ℝ}
    (hM : 0 < M) (hθ : 0 < θ) (hδ : 0 < δ) (hL : 0 < L)
    (hS : 0 ≤ S) (hη : 0 ≤ η) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hθsmall : θ * M ≤ ε / 2) (hδsmall : δ + θ⁻¹ * δ ≤ ε / 2)
    (hB : c * S ≤ B + δ * (S + η * (P + Q)))
    (hv : v ^ 2 ≤ M * (S + η * (P + Q)))
    (hPu : (L * P_u) ^ 2 ≤ M * (L ^ 2 * F) + δ * η * P) :
    c * S - ε * (S + η * (P + Q)) - θ⁻¹ * M * (L ^ 2 * F) ≤ 2 * L * v * P_u + B := by
  have hE : 0 ≤ S + η * (P + Q) := by positivity
  have hYP := two_mul_lower hθ v (L * P_u)
  have h₁ := mul_le_mul_of_nonneg_left hv hθ.le
  have h₂ := mul_le_mul_of_nonneg_left hPu (inv_nonneg.mpr hθ.le)
  have h₃ : η * P ≤ S + η * (P + Q) := by nlinarith only [hS, mul_nonneg hη hQ]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (inv_nonneg.mpr hθ.le) hδ.le)
  have h₅ := mul_le_mul_of_nonneg_right hθsmall hE
  have h₆ := mul_le_mul_of_nonneg_right hδsmall hE
  nlinarith only [hYP, h₁, h₂, h₄, h₅, h₆, hB]

private theorem radial_scalar_lower {ε L a W k B P v F N S c Q lapx : ℝ}
    (hε : 0 < ε) (hL : 0 < L) (ha : 0 ≤ a) (hW : 1 ≤ W)
    (hk : 0 ≤ k) (hQ : 0 ≤ Q) (hS : 0 ≤ S) (hc : 0 < c)
    (hη : a * L ^ 2 ≤ 1) (hB : B ^ 2 ≤ P) (hF : lapx ^ 2 ≤ F)
    (ht : a * (P - B ^ 2) ≤ S / c)
    (hN : N = W * S + W * a * (P + Q))
    (hBulk : W * P - 2 * k * W * (P - B ^ 2) ≤ v) :
    W * a * P - (2 * k / c) * (W * S) - ε * N - ε⁻¹ * W * F ≤
      a * (2 * (W - 1) * L * B * lapx + v) := by
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hP : 0 ≤ P := (sq_nonneg B).trans hB
  have hY := two_mul_lower hε B (L * lapx)
  have hYa := mul_le_mul_of_nonneg_left hY (mul_nonneg ha (sub_nonneg.mpr hW))
  have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * k * W by positivity)
  have hBulk' := mul_le_mul_of_nonneg_left hBulk ha
  have hP' : a * (W - 1) * ε * B ^ 2 ≤ ε * N := by
    calc
      _ ≤ a * W * ε * P := by gcongr <;> linarith
      _ ≤ _ := by
        rw [hN]
        nlinarith only [mul_nonneg (mul_nonneg hW0 ha) (mul_nonneg hε.le hQ),
          mul_nonneg hε.le (mul_nonneg hW0 hS)]
  have hLap : a * (W - 1) * ε⁻¹ * (L * lapx) ^ 2 ≤ ε⁻¹ * W * F := by
    have h₀ := mul_le_mul_of_nonneg_right hη (sq_nonneg lapx)
    have h₁ : a * L ^ 2 * lapx ^ 2 ≤ F := (by simpa only [one_mul] using h₀ : _ ≤ lapx ^ 2).trans hF
    calc
      _ = (W - 1) * ε⁻¹ * (a * L ^ 2 * lapx ^ 2) := by ring
      _ ≤ W * ε⁻¹ * F := by gcongr <;> linarith [hF, sq_nonneg lapx]
      _ = _ := by ring
  have ht'' : 2 * k * W * (S / c) = (2 * k / c) * (W * S) := by ring
  rw [ht''] at ht'
  nlinarith only [hYa, hP', hLap, ht', hBulk']

private theorem hardy_scalar_lower {a W L u B P E : ℝ}
    (ha : 0 ≤ a) (hW : 0 ≤ W) (hL : 0 < L) (hB : B ^ 2 ≤ P)
    (hE : W / L ^ 2 ≤ E) :
    (W * a / L ^ 2 * u ^ 2) / 2 - 2 * (W * a * P) ≤
      a * (u ^ 2 * E + 2 * u * (W / L) * B) := by
  have hY := two_mul_lower (show (0 : ℝ) < 1/2 by norm_num) (u / L) B
  norm_num at hY
  have hYa := mul_le_mul_of_nonneg_left hY (mul_nonneg hW ha)
  have hE' := mul_le_mul_of_nonneg_left hE (mul_nonneg ha (sq_nonneg u))
  have hB' := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * (W * a) by positivity)
  rw [div_pow] at hYa
  simp only [div_eq_mul_inv] at hYa hE' ⊢
  nlinarith only [hYa, hE', hB']

def realPrincipalGradientDensity (C : Collar n) (m : ℕ) (s : ℝ) (u : P n → ℝ) (p : P n) : ℝ :=
  let h := C.h m s 0
  let g := C.h m s 1
  (Jg h p.1 * Jg g p.2) * (C.W₀ m s p * radialEnergyWeight C m s p.2 * principalGradientSq h u p)

def realPrincipalMassDensity (C : Collar n) (m : ℕ) (s : ℝ) (u : P n → ℝ) (p : P n) : ℝ :=
  let h := C.h m s 0
  let g := C.h m s 1
  (Jg h p.1 * Jg g p.2) * (C.W₀ m s p * radialEnergyWeight C m s p.2 / (C.ell m s p) ^ 2 * u p ^ 2)

def realPrincipalLaplaceDensity (C : Collar n) (m : ℕ) (s : ℝ) (u : P n → ℝ) (p : P n) : ℝ :=
  let h := C.h m s 0
  let g := C.h m s 1
  (Jg h p.1 * Jg g p.2) * (C.W₀ m s p *
    ((lap h (fun x => u (x,p.2)) p.1) ^ 2 + (lap g (fun y => u (p.1,y)) p.2) ^ 2))

theorem principal_pointwise_currents (K : ℕ → ℝ) (hn : 2 ≤ n) (C₀ : ℝ) :
    ∃ a b q D : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < q ∧ 0 ≤ D ∧
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      C.MetricBound C₀ m s → ∀ p ∈ C.Ωs m s, ∀ u : P n → ℝ, ContDiffAt ℝ 2 u p →
      q * (realPrincipalGradientDensity C m s u p + realPrincipalMassDensity C m s u p) ≤
        tangentDivergence C m s u p + a * radialDivergence C m s u p +
          b * hardyDivergence C m s u p + D * realPrincipalLaplaceDensity C m s u p := by
  let k := (n : ℝ) - 1/2
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : 1 < k := by dsimp [k]; linarith
  obtain ⟨cT, hcT, B, hB, htan⟩ := tangential_metric_errors (n := n) K C₀ k hk
  obtain ⟨cI, hcI, mI, hInd⟩ := equal_metric_index_control (n := n) K
  let M := max 3 (max (1 + 2 / min 1 cI) (2 * k / cI))
  have hM : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 3).trans (le_max_left _ _)
  obtain ⟨a, b, q, ε, ha, hb, hq, hε, hcombine⟩ := combine_multiplier_bulk hcT hM
  let θ := ε / (2 * B)
  let δ := (ε/2) / (1 + θ⁻¹)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hθs : θ * B ≤ ε/2 := by dsimp [θ]; field_simp; norm_num
  have hδs : δ + θ⁻¹ * δ ≤ ε/2 := by
    rw [← one_add_mul]
    dsimp [δ]
    have hp : 0 < 1 + θ⁻¹ := by positivity
    rw [mul_comm, div_mul_cancel₀ _ hp.ne']
  let C_F := max (θ⁻¹ * B) ε⁻¹
  have hCF : 0 ≤ C_F := (inv_nonneg.mpr hε.le).trans (le_max_right _ _)
  obtain ⟨mT, hT⟩ := htan δ hδ
  obtain ⟨mR, hR⟩ := radial_hardy_collar_bounds (n := n) K hn
  obtain ⟨mG, hG⟩ := energy_domain_geometry (n := n) K hn
  obtain ⟨mS, hScale⟩ := energy_scales_small (n := n) K 1 one_pos
  refine ⟨a,b,q,(1+a)*C_F,ha,hb,hq,by positivity,
    mI+mT+mR+mG+mS, fun m hm s hs C hC hMB p hp u hu => ?_⟩
  let h := C.h m s 0
  let g := C.h m s 1
  let l := C.ell m s
  let L := l p
  let r := C.r m s p.2
  let β := C.β m s p.2
  let A := radialEnergyWeight C m s p.2
  let η := L ^ 2 * r ^ 2 * β
  let W := C.W₀ m s p
  let ρ := Jg h p.1 * Jg g p.2
  let U := WithLp.toLp 2 (dxGrad h u p)
  let V := WithLp.toLp 2 (dyGrad h u p)
  let P := gIn h p.1 U U
  let Q := gIn h p.2 V V
  let Bx := coordDot (fun i => d1 (fun x => l (x,p.2)) i p.1) (dxGrad h u p)
  let S := (fderiv ℝ l p (U,-V)) ^ 2 + L * prodHess h h l p U (-V)
  let F_x := lap h (fun x => u (x,p.2)) p.1
  let F_y := lap g (fun y => u (p.1,y)) p.2
  let F := F_x ^ 2 + F_y ^ 2
  let S_w := W / L ^ 2 * S
  let R := W * A * P
  let N := S_w + W * A * (P+Q)
  let H := W * A / L ^ 2 * u p ^ 2
  have hLle : 1 < L := hp.2.2.1
  have hL : 0 < L := zero_lt_one.trans hLle
  have hρ : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hW1 : 1 ≤ W := Real.one_le_rpow hLle.le (by change 0 ≤ (n : ℝ) - 1/2; linarith)
  have hW : 0 ≤ W := zero_le_one.trans hW1
  obtain ⟨_, _, hGeom⟩ := hG m (by omega) s hs C hC
  have hpU : p ∈ energyIntegrationDomain C m s :=
    ((hG m (by omega) s hs C hC).2.1) ⟨subset_closure hp, hp.1, hp.2.2.2⟩
  obtain ⟨_, hNear, hx, hy, _, hl⟩ := hGeom p hpU
  have hl2 := hl.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hd := hl2.differentiableAt (by norm_num)
  obtain ⟨hβ, _, hsmall⟩ := hScale m (by omega) s hs C hC p hNear
  have hr := BG.Collar_r_pos C (m := m) hs.1 p.2
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (zero_le_one.trans hβ)
  have hηeq : η = L ^ 2 * A := by
    change L ^ 2 * r ^ 2 * β = L ^ 2 * (r ^ 2 * β)
    ring
  have hη : 0 ≤ η := hηeq ▸ mul_nonneg (sq_nonneg L) hA
  have hη1 : η ≤ 1 := by
    have h₀ : 0 ≤ L * r ^ 1 * β := by positivity
    have h₁ : L * r * β ≤ 1 := by
      have hb2 : β ≤ β ^ 2 := by nlinarith only [hβ, sq_nonneg (β - 1)]
      have hh := mul_le_mul_of_nonneg_left hb2 (mul_nonneg hL.le hr.le)
      exact hh.trans hsmall
    have h₂ : (L * r * β) ^ 2 ≤ 1 := by
      exact pow_le_one₀ (by simpa only [pow_one] using h₀) h₁
    have h₃ : η ≤ (L * r * β) ^ 2 := by
      rw [hηeq]
      change L ^ 2 * (r ^ 2 * β) ≤ (L * r * β) ^ 2
      have hb2 : β ≤ β ^ 2 := by nlinarith only [hβ, sq_nonneg (β - 1)]
      have hh := mul_le_mul_of_nonneg_left hb2 (mul_nonneg (sq_nonneg L) (sq_nonneg r))
      nlinarith only [hh]
    exact h₃.trans h₂
  have hxP := (collar_h_smoothElliptic C m hs.1 0).2 _ hx
  have hyP := (collar_h_smoothElliptic C m hs.1 0).2 _ hy
  have hP : 0 ≤ P := by
    rw [show P = gInner h p.1 (dxGrad h u p) (dxGrad h u p) from rfl, PG.gInner_eq]
    simpa using hxP.posSemidef.dotProduct_mulVec_nonneg (dxGrad h u p)
  have hQ : 0 ≤ Q := by
    rw [show Q = gInner h p.2 (dyGrad h u p) (dyGrad h u p) from rfl, PG.gInner_eq]
    simpa using hyP.posSemidef.dotProduct_mulVec_nonneg (dyGrad h u p)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hB₀ : Bx = gIn h p.1 U (WithLp.toLp 2 (dxGrad h l p)) := by
    change coordDot (fun i => d1 (fun x => l (x,p.2)) i p.1)
      (gradVec h (fun x => u (x,p.2)) p.1) =
      gInner h p.1 (dxGrad h u p) (dxGrad h l p)
    rw [cotangent_grad_eq_inner hxP]
    rfl
  have hQneg : gIn h p.2 (-V) (-V) = Q := by rw [D4X.gIn_neg_left, D4X.gIn_neg_right, neg_neg]
  have hdx : fderiv ℝ l p (U,-V) =
      gIn h p.1 U (WithLp.toLp 2 (dxGrad h l p)) -
        gIn h p.2 (-V) (-WithLp.toLp 2 (dyGrad h l p)) := by
    rw [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hd,
      fderiv_eq_pair_grad hxP, fderiv_eq_pair_grad hyP, D4X.gIn_neg_right, sub_neg_eq_add]
    rfl
  obtain ⟨hS₀, htRad, _, hBalance⟩ := hInd m (by omega) s hs C hC p hNear hη1 U (-V)
  have hS : 0 ≤ S := add_nonneg (sq_nonneg _) hS₀
  let Z₀ := gIn h p.1 U (WithLp.toLp 2 (dxGrad h l p)) -
    gIn h p.2 (-V) (-WithLp.toLp 2 (dyGrad h l p))
  have heS : S = Z₀ ^ 2 + L * prodHess h h l p U (-V) := by
    dsimp [S, Z₀]
    rw [hdx]
  change η * (P - (gIn h p.1 U (WithLp.toLp 2 (dxGrad h l p))) ^ 2) ≤
    (Z₀ ^ 2 + L * prodHess h h l p U (-V)) / cI at htRad
  rw [← heS, ← hB₀] at htRad
  change η * (P + gIn h p.2 (-V) (-V)) ≤
    3 * η * P + 2 * ((Z₀ ^ 2 + L * prodHess h h l p U (-V)) / min 1 cI) at hBalance
  rw [← heS, hQneg] at hBalance
  have htrans : A * (P - Bx ^ 2) ≤ (S / L ^ 2) / cI := by
    rw [div_right_comm]
    apply (le_div_iff₀ (sq_pos_of_pos hL)).2
    rw [show A * (P - Bx ^ 2) * L ^ 2 = η * (P - Bx ^ 2) by rw [hηeq]; ring]
    exact htRad
  have hNbal : N ≤ M * (S_w+R) := by
    have hbal : W * A * (P+Q) ≤ 3 * R + (2 / min 1 cI) * S_w := by
      have hh := mul_le_mul_of_nonneg_left hBalance (div_nonneg hW (sq_nonneg L))
      have he : (W / L ^ 2) * η = W * A := by rw [hηeq]; field_simp
      have hleft : W / L^2 * (η * (P + Q)) = W * A * (P + Q) := by rw [← mul_assoc, he]
      have hright : W / L^2 * (3 * η * P + 2 * (S / min 1 cI)) =
          3 * R + (2 / min 1 cI) * S_w := by
        rw [mul_add, show W/L^2 * (3 * η * P) = 3 * (W/L^2 * η) * P by ring, he]
        dsimp [R, S_w]
        ring
      rwa [hleft, hright] at hh
    have h₁ : 3 ≤ M := le_max_left _ _
    have h₂ : 1 + 2 / min 1 cI ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hS_w : 0 ≤ S_w := mul_nonneg (div_nonneg hW (sq_nonneg L)) hS
    have hR0 : 0 ≤ R := by dsimp [R]; positivity
    have h₁' := mul_le_mul_of_nonneg_right h₁ hR0
    have h₂' := mul_le_mul_of_nonneg_right h₂ hS_w
    dsimp [N]
    nlinarith only [hbal, h₁', h₂']
  obtain ⟨heik, hHardy, hRad⟩ := hR m (by omega) s hs C hC p hNear hLle
  have hBx : Bx ^ 2 ≤ P := by
    have he : gIn h p.1 (WithLp.toLp 2 (dxGrad h l p)) (WithLp.toLp 2 (dxGrad h l p)) = 1 := heik
    have hperp := perp_norm_eq (a := U) hxP.isHermitian.isSymm.eq he
    let v := perp h p.1 (WithLp.toLp 2 (dxGrad h l p)) U
    have hp0 : 0 ≤ gIn h p.1 v v := by
      unfold gIn
      rw [PG.gInner_eq]
      simpa using hxP.posSemidef.dotProduct_mulVec_nonneg (fun i => v i)
    dsimp only [v] at hp0
    rw [hperp, ← hB₀] at hp0
    linarith only [hp0]
  let z := PU.pe n p
  let At := tangentialA h g l
  let fl := l ∘ (PU.pe n).symm
  let fu := u ∘ (PU.pe n).symm
  let v := coordDot (energyFlux At fl z) (fun i => d1 fu i z)
  let Pu := covDiv (blockMetric h g) (energyFlux At fu) z
  let Bt := tangentialBulk k h g l u p
  let Br := radialBulk k W P (Bx ^ 2)
    (covHess h (fun x => l (x,p.2) ^ 2 / 2) p.1 (dxGrad h u p) (dxGrad h u p))
    (lap h (fun x => l (x,p.2) ^ 2 / 2) p.1)
  let Eh := (k - 1) * (W / L ^ 2) + W / L * lap h (fun x => l (x,p.2)) p.1
  let T := W / L ^ 2 * (2 * L * v * Pu + Bt)
  let Dr := A * (2 * (W - 1) * L * Bx * F_x + Br)
  let J := A * (u p ^ 2 * Eh + 2 * u p * (W / L) * Bx)
  obtain ⟨hBt, hv, hPu⟩ := hT m (by omega) s hs C hC hMB p hNear hLle.le u hu
  change cT * S ≤ Bt + δ * (S + η * (P + Q)) at hBt
  change v ^ 2 ≤ B * (S + η * (P+Q)) at hv
  change Pu ^ 2 ≤ B * F + δ * r ^ 2 * β * P at hPu
  have hPu' : (L * Pu) ^ 2 ≤ B * (L ^ 2 * F) + δ * η * P := by
    have hh := mul_le_mul_of_nonneg_left hPu (sq_nonneg L)
    dsimp only [η]
    nlinarith only [hh]
  have hTraw := tangent_scalar_lower hB hθ hδ hL hS hη hP hQ hθs hδs hBt hv hPu'
  have hNid : W / L ^ 2 * (S + η * (P+Q)) = N := by
    dsimp [N, S_w]
    rw [mul_add, ← mul_assoc, hηeq]
    field_simp
  have hTbound : cT * S_w - ε * N - C_F * (W * F) ≤ T := by
    have hh := mul_le_mul_of_nonneg_left hTraw (div_nonneg hW (sq_nonneg L))
    have he : W / L ^ 2 * (cT * S - ε * (S + η * (P + Q)) - θ⁻¹ * B * (L ^ 2 * F)) =
        cT * S_w - ε * N - θ⁻¹ * B * (W * F) := by
      rw [mul_sub, mul_sub, show W / L^2 * (ε * (S + η * (P + Q))) =
        ε * (W / L^2 * (S + η * (P + Q))) by ring, hNid]
      dsimp [S_w]
      field_simp
    rw [he] at hh
    have hF' := mul_le_mul_of_nonneg_right
      ((le_max_left (θ⁻¹ * B) ε⁻¹) : θ⁻¹ * B ≤ C_F) (mul_nonneg hW hF)
    exact (by linarith only [hF'] : cT * S_w - ε * N - C_F * (W * F) ≤
      cT * S_w - ε * N - θ⁻¹ * B * (W * F)).trans hh
  have hRbound : R - M * S_w - ε * N - C_F * (W * F) ≤ Dr := by
    have hk0 : 0 ≤ k := zero_le_one.trans hk.le
    have hWBr : W * P - 2*k*W*(P-Bx^2) ≤ Br := hRad (dxGrad h u p)
    have hh := radial_scalar_lower (lapx := F_x) (F := F) hε hL hA hW1 hk0 hQ
      (div_nonneg hS (sq_nonneg L)) hcI
      (show A * L^2 ≤ 1 by rw [mul_comm, ← hηeq]; exact hη1) hBx
      (le_add_of_nonneg_right (sq_nonneg F_y)) htrans
      (show N = W * (S / L ^ 2) + W * A * (P + Q) by dsimp [N, S_w]; ring) hWBr
    rw [show W * (S / L ^ 2) = S_w by dsimp [S_w]; ring] at hh
    have hcoef : 2*k/cI ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hcoef' := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (div_nonneg hW (sq_nonneg L)) hS)
    have hF' := mul_le_mul_of_nonneg_right ((le_max_right (θ⁻¹ * B) ε⁻¹) : ε⁻¹ ≤ C_F)
      (mul_nonneg hW hF)
    exact (by linarith only [hcoef', hF'] : R - M * S_w - ε * N - C_F * (W * F) ≤
      R - (2*k/cI) * S_w - ε * N - ε⁻¹ * W * F).trans hh
  have hHbound : H / 2 - 2 * R ≤ J := by
    apply hardy_scalar_lower hA hW hL hBx
    change W / L^2 ≤ Eh
    convert hHardy using 1 <;> simp only [Eh, k] <;> ring
  have hTdiv : tangentDivergence C m s u p = ρ * T := by
    rw [tangentDivergence, tangentCurrent_divergence C m hs.1 hx hy hL hl2 hu heik k]
    change ρ * (L ^ (k-2) * _) = ρ * (W / L ^ 2 * _)
    have he : L ^ (k-2) = W / L ^ 2 := Real.rpow_sub_natCast hL.ne' k 2
    rw [he]
  have hRdiv : radialDivergence C m s u p = ρ * Dr := by
    rw [radialDivergence, radialProduct_divergence C m hs.1 hx hy hL hl2 hu heik]
    change ρ * A * _ = ρ * (A * _)
    rw [mul_assoc]
    rfl
  have hHdiv : hardyDivergence C m s u p = ρ * J := by
    rw [hardyDivergence, hardyProduct_divergence C m hs.1 hx hy hL hl2 hu heik]
    have he : L ^ (k - 1) = W / L := by
      change L ^ (k - 1) = L ^ k / L
      exact Real.rpow_sub_one hL.ne' _
    change (Jg h p.1 * Jg g p.2) * A *
      (u p ^ 2 * Eh + 2 * u p * L ^ (k-1) *
        coordDot (fun i => d1 (fun x => u (x,p.2)) i p.1) (dxGrad h l p)) = ρ * J
    rw [he]
    have hcJ : coordDot (fun i => d1 (fun x => u (x,p.2)) i p.1) (dxGrad h l p) =
        gInner h p.1 (dxGrad h l p) (dxGrad h u p) := by
      change coordDot (fun i => d1 (fun x => u (x,p.2)) i p.1)
        (gradVec h (fun x => l (x,p.2)) p.1) = _
      exact cotangent_grad_eq_inner hxP _ _
    rw [hcJ]
    have hb' : gInner h p.1 (dxGrad h l p) (dxGrad h u p) = Bx := by
      unfold Bx
      change _ = coordDot (fun i => d1 (fun x => l (x,p.2)) i p.1)
        (gradVec h (fun x => u (x,p.2)) p.1)
      rw [cotangent_grad_eq_inner hxP]
      exact D1.gInner_symm h p.1 hxP.isHermitian.isSymm.eq _ _
    rw [hb']
    dsimp only [J, ρ]
    ring
  have hS_w : 0 ≤ S_w := mul_nonneg (div_nonneg hW (sq_nonneg L)) hS
  have hComb := hcombine hS_w (show 0 ≤ R by dsimp [R]; positivity)
    (show 0 ≤ N by dsimp [N]; positivity) (show 0 ≤ H by dsimp [H]; positivity)
    (mul_nonneg hW hF) hCF hNbal hTbound hRbound hHbound
  have hComb' := mul_le_mul_of_nonneg_left hComb hρ
  have hGrad : realPrincipalGradientDensity C m s u p = ρ * (W * A * (P+Q)) := rfl
  have hMass : realPrincipalMassDensity C m s u p = ρ * H := rfl
  have hLap : realPrincipalLaplaceDensity C m s u p = ρ * (W * F) := rfl
  rw [hGrad, hMass, hLap, hTdiv, hRdiv, hHdiv]
  dsimp only [N] at hComb'
  nlinarith only [hComb', mul_nonneg (mul_nonneg hρ hq.le) hS_w]

end LocalCalderon.Thm21.Geom.Energy
