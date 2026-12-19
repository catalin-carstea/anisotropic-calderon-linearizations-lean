module

public import Proof.LocalCalderon.CollarF1RadialIdentity
import Proof.LocalCalderon.CollarF1Scale
import Proof.LocalCalderon.CollarD4Expansions
import Proof.LocalCalderon.CollarD5IndexGap
import Mathlib

public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set
open scoped ContDiff
variable {n : ℕ}

/-- The radial and Hardy bulk terms with the actual collar distance. -/
theorem radial_hardy_collar_bounds (K : ℕ → ℝ) (hn : 2 ≤ n) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ p ∈ C.Near m s, 1 < C.ell m s p →
      let h := C.h m s 0
      let l := fun x => C.ell m s (x, p.2)
      let L := l p.1
      let W := C.W₀ m s p
      let E := gradVec h l p.1
      gInner h p.1 E E = 1 ∧
      W / L ^ 2 ≤ W / L * lap h l p.1 + ((n : ℝ) - 3 / 2) * (W / L ^ 2) ∧
      ∀ v : Fin n → ℝ,
        let P := gInner h p.1 v v
        let radial := (coordDot (fun i => d1 l i p.1) v) ^ 2
        W * P - 2 * ((n : ℝ) - 1 / 2) * W * (P - radial) ≤
          radialBulk ((n : ℝ) - 1 / 2) W P radial
            (covHess h (fun x => l x ^ 2 / 2) p.1 v v) (lap h (fun x => l x ^ 2 / 2) p.1) := by
  obtain ⟨C₁, me, hexp⟩ := ell_expansions (n := n) K
  obtain ⟨_, mEnd, hEnd⟩ := D4X.ends (n := n) K
  obtain ⟨md, hdiff⟩ := ell_contDiffAt_near (n := n) K
  obtain ⟨mp, hmin⟩ := exists_minimizing_adm_near (n := n) K
  let ε := 1 / (2 * ((n : ℝ) + 2))
  let τ := min 1 (ε / (1 + |C₁|))
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hτ : 0 < τ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hεn : ((n : ℝ) + 2) * ε ≤ 1 / 2 := by dsimp [ε]; field_simp; norm_num
  have hεh : ε ≤ 1 / 2 := (div_le_div₀ zero_le_one le_rfl (by norm_num) (by linarith :
    (2 : ℝ) ≤ 2 * ((n : ℝ) + 2)))
  obtain ⟨ms, hscale⟩ := D4Local.energy_scales_small (n := n) K τ hτ
  refine ⟨me + mEnd + md + mp + ms, fun m hm s hs C hC p hp hL => ?_⟩
  dsimp only
  let h := C.h m s 0
  let l := fun x => C.ell m s (x, p.2)
  let L := l p.1
  let W := C.W₀ m s p
  have hL' : 0 < L := zero_lt_one.trans hL
  have hk : 0 ≤ (n : ℝ) - 1 / 2 := by linarith
  have hW : 1 ≤ W := Real.one_le_rpow hL.le hk
  have hr := BG.Collar_r_pos (m := m) C hs.1 p.2
  obtain ⟨hβ, _, hlate⟩ := hscale m (by omega) s hs C hC p hp
  have hδ : 0 ≤ L * C.δ m s p.2 := by
    change 0 ≤ L * (C.r m s p.2 * C.β m s p.2)
    exact mul_nonneg hL'.le (mul_nonneg hr.le (zero_le_one.trans hβ))
  have hδτ : L * C.δ m s p.2 ≤ τ := by
    have hβsq : C.β m s p.2 ≤ C.β m s p.2 ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hβ (zero_le_one.trans hβ)
      simpa only [mul_one, pow_two] using hh
    have hh := mul_le_mul_of_nonneg_left hβsq (mul_nonneg hL'.le hr.le)
    unfold Collar.δ
    linarith only [hh, hlate]
  have hδsq : (L * C.δ m s p.2) ^ 2 ≤ τ := by
    have hh : L * C.δ m s p.2 ≤ 1 := hδτ.trans (min_le_left _ _)
    calc
      _ ≤ L * C.δ m s p.2 := by simpa [pow_two] using mul_le_mul_of_nonneg_left hh hδ
      _ ≤ _ := hδτ
  have herr : C₁ * (L * C.δ m s p.2) ^ 2 ≤ ε := by
    calc
      _ ≤ |C₁| * (L * C.δ m s p.2) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |C₁| * τ := mul_le_mul_of_nonneg_left hδsq (abs_nonneg _)
      _ ≤ (1 + |C₁|) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
      _ ≤ _ := by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity : 0 < 1 + |C₁|)).mp (min_le_right _ _)
  obtain ⟨hpositive, ⟨heik, _, _⟩, _⟩ := hEnd m (by omega) s hs C hC p hp
  obtain ⟨⟨hlap, hhess⟩, _, _⟩ := hexp m (by omega) s hs C hC p hp (by linarith)
  have hlap' : |L * lap h l p.1 - ((n : ℝ) - 1)| ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left hlap hL'.le
    have h2 : L * (lap h l p.1 - ((n : ℝ) - 1) / L) = L * lap h l p.1 - (n - 1 : ℝ) := by
      field_simp
    have h3 : L * (C₁ * L * C.δ m s p.2 ^ 2) = C₁ * (L * C.δ m s p.2) ^ 2 := by ring
    change L * |lap h l p.1 - ((n : ℝ) - 1) / L| ≤ L * (C₁ * L * C.δ m s p.2 ^ 2) at h1
    have h4 : |L * lap h l p.1 - ((n : ℝ) - 1)| =
        L * |lap h l p.1 - ((n : ℝ) - 1) / L| := by
      rw [← h2, abs_mul, abs_of_nonneg hL'.le]
    rw [h4]
    rw [h3] at h1
    exact h1.trans herr
  refine ⟨heik, hardy_div_lower hn hL' (zero_le_one.trans hW) (hlap'.trans hεh), fun v => ?_⟩
  let P := gInner h p.1 v v
  let R := (coordDot (fun i => d1 l i p.1) v) ^ 2
  let e := covHess h (fun x => l x ^ 2 / 2) p.1 v v - P
  let t := lap h (fun x => l x ^ 2 / 2) p.1 - (n : ℝ)
  obtain ⟨c, hc, _, _, _, _⟩ := hmin m (by omega) s hs C hC p hp
  have hx : p.1 ∈ C.Ωc := hc.2.2.1 ▸ hc.2.2.2 1 ⟨by norm_num, le_rfl⟩
  have hPos : (h p.1).PosDef := by
    change (((C.r m s p.1 ^ 2)⁻¹) • C.gam 0 p.1).PosDef
    exact (D1.cc_gam_posDef C 0 (C.Ωc_sub hx)).smul
      (inv_pos.mpr (pow_pos (BG.Collar_r_pos (m := m) C hs.1 p.1) 2))
  have hEll : ContDiffAt ℝ 2 (C.ell m s) p := (hdiff m (by omega) s hs C hC p hp).of_le (by simp)
  have hsl : ContDiffAt ℝ 2 (fun x : E n => (x, p.2)) p.1 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hhsl := hEll.comp p.1 hsl
  have hC2 : ContDiffAt ℝ 2 l p.1 := hhsl
  have hT : |t| ≤ (n : ℝ) * ε := by
    dsimp [t]
    rw [lap_sq_of_eikonal (g := h) (f := l) (x := p.1) hPos hC2 heik]
    have hh : L * lap h l p.1 + 1 - (n : ℝ) = L * lap h l p.1 - ((n : ℝ) - 1) := by ring
    rw [hh]
    exact hlap'.trans (by nlinarith only [hε, hnR, mul_nonneg hε.le (sub_nonneg.mpr hnR)])
  have hE : |e| ≤ ε * P := (hhess v).trans
    (mul_le_mul_of_nonneg_right herr (hpositive v).1)
  have hPP : 0 ≤ P := (hpositive v).1
  have hh := radialBulk_lower hn hW hPP hε.le hεn (B := P - R) hE hT
  have hre : P - (P - R) = R := by ring
  have hse : P + e = covHess h (fun x => l x ^ 2 / 2) p.1 v v := by dsimp [e]; ring
  have hst : (n : ℝ) + t = lap h (fun x => l x ^ 2 / 2) p.1 := by dsimp [t]; ring
  rw [hre, hse, hst] at hh
  exact hh

end LocalCalderon.Thm21.Geom.Energy
