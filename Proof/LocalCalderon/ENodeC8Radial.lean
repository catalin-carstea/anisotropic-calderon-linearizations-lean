module

public import Proof.LocalCalderon.ENodeC8Level
import Proof.LocalCalderon.PropGermStrict
import Proof.LocalCalderon.ENodeC8OpScale
import Proof.LocalCalderon.InteriorH2Coords
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Filter Topology Matrix
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 MT
variable {n : ℕ}

def radiusSq (G : Matrix (Fin n) (Fin n) ℝ) (z : E n) : ℝ :=
  qd G (fun i => z i)

theorem radiusSq_smooth (G : Matrix (Fin n) (Fin n) ℝ) : ContDiff ℝ ∞ (radiusSq G) := by
  have h := (contDiff_qd G).comp
    (show ContDiff ℝ ∞ (fun z : E n => ((z,0) : P n)) from contDiff_id.prodMk contDiff_const)
  change ContDiff ℝ ∞ (fun z : E n => qd G (fun i => z i))
  simpa [Function.comp_def] using h

theorem bf_row (G : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ContDiff ℝ ∞ (fun z : E n => (G *ᵥ (fun j => z j)) i) := by
  unfold Matrix.mulVec dotProduct
  fun_prop

theorem d1_radiusSq {G : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) (z : E n) (i : Fin n) :
    d1 (radiusSq G) i z = 2 * (G *ᵥ (fun j => z j)) i := by
  let v : E n := axis i
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hd : HasDerivAt (fun t : ℝ => radiusSq G (z + t • v)) (d1 (radiusSq G) i z) 0 :=
    ((radiusSq_smooth G).differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hvals (t : ℝ) : radiusSq G (z + t • v) =
      radiusSq G z + 2 * t * (G *ᵥ (fun j => z j)) i + t ^ 2 * radiusSq G v := by
    simp only [radiusSq]
    rw [show (fun j => (z + t • v) j) = (fun j => z j) + t • (fun j => v j) from
      funext fun _ => rfl, qd_add_smul G hG, bf_single G hG]
  have hd' : HasDerivAt (fun t : ℝ => radiusSq G (z + t • v)) (2 * (G *ᵥ (fun j => z j)) i) 0 := by
    simp_rw [hvals]
    convert (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ((G *ᵥ (fun j => z j)) i)
      |>.const_add (radiusSq G z)).add ((hasDerivAt_id (0 : ℝ)).pow 2 |>.mul_const (radiusSq G v)) using 1
    · rfl
    · simp
  exact hd.deriv.symm.trans hd'.deriv

theorem d1_bf_row (G : Matrix (Fin n) (Fin n) ℝ) (z : E n) (i j : Fin n) :
    d1 (fun x => (G *ᵥ (fun k => x k)) j) i z = G j i := by
  let v : E n := axis i
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hd := ((bf_row G j).differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  change HasDerivAt (fun t : ℝ => (G *ᵥ (fun k => (z + t • v) k)) j)
    (d1 (fun x => (G *ᵥ (fun k => x k)) j) i z) 0 at hd
  have hvals (t : ℝ) : (G *ᵥ (fun k => (z + t • v) k)) j =
      (G *ᵥ (fun k => z k)) j + t * G j i := by
    have he : (fun k => (z + t • v) k) = (fun k => z k) + t • (fun k => v k) := funext fun _ => rfl
    rw [he, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp [v, axis, Matrix.mulVec, dotProduct]
  have hd' : HasDerivAt (fun t : ℝ => (G *ᵥ (fun k => (z + t • v) k)) j) (G j i) 0 := by
    simp_rw [hvals]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (G j i)).const_add ((G *ᵥ (fun k => z k)) j)
  exact hd.deriv.symm.trans hd'.deriv

theorem d1_radialInv {G : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) {z : E n}
    (hz : 0 < radiusSq G z) (i : Fin n) :
    d1 (fun x => (radiusSq G x)⁻¹) i z = -2 * (G *ᵥ (fun j => z j)) i / radiusSq G z ^ 2 := by
  unfold d1
  have hD := (hasDerivAt_inv hz.ne').comp_hasFDerivAt z
      ((radiusSq_smooth G).differentiable (by simp) z).hasFDerivAt
  change HasFDerivAt (fun x => (radiusSq G x)⁻¹)
    ((-(radiusSq G z ^ 2)⁻¹) • fderiv ℝ (radiusSq G) z) z at hD
  rw [hD.fderiv]
  change (-(radiusSq G z ^ 2)⁻¹) * d1 (radiusSq G) i z = _
  rw [d1_radiusSq hG]
  ring

theorem d2_radialInv {G : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) {z : E n}
    (hz : 0 < radiusSq G z) (i j : Fin n) :
    d2 (fun x => (radiusSq G x)⁻¹) i j z =
      8 * (G *ᵥ (fun k => z k)) i * (G *ᵥ (fun k => z k)) j / radiusSq G z ^ 3 -
        2 * G j i / radiusSq G z ^ 2 := by
  have ho : ∀ᶠ x in 𝓝 z, 0 < radiusSq G x :=
    (radiusSq_smooth G).continuous.continuousAt.eventually (lt_mem_nhds hz)
  have he : d1 (fun x => (radiusSq G x)⁻¹) j =ᶠ[𝓝 z]
       fun x => (-2 * (G *ᵥ (fun k => x k)) j) / radiusSq G x ^ 2 :=
    ho.mono fun _ hx => d1_radialInv hG hx j
  let v : E n := axis i
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hA : HasDerivAt (fun t : ℝ => (G *ᵥ (fun k => (z + t • v) k)) j) (G j i) 0 := by
    have h := ((bf_row G j).differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    change HasDerivAt _ (d1 (fun x => (G *ᵥ (fun k => x k)) j) i z) 0 at h
    simpa only [Function.comp_def, d1_bf_row] using h
  have hB : HasDerivAt (fun t : ℝ => radiusSq G (z + t • v)) (2 * (G *ᵥ (fun k => z k)) i) 0 := by
    have h := ((radiusSq_smooth G).differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    change HasDerivAt _ (d1 (radiusSq G) i z) 0 at h
    simpa only [Function.comp_def, d1_radiusSq hG] using h
  have hD := (hA.const_mul (-2)).div (hB.pow 2) (by simpa using pow_ne_zero 2 hz.ne')
  have hd : DifferentiableAt ℝ (fun x => -2 * (G *ᵥ (fun k => x k)) j / radiusSq G x ^ 2) z := by
    have hA₁ : ContDiffAt ℝ 1 (fun x => -2 * (G *ᵥ (fun k => x k)) j) z :=
      contDiffAt_const.mul ((bf_row G j).contDiffAt.of_le (by simp))
    have hB₁ : ContDiffAt ℝ 1 (fun x => radiusSq G x ^ 2) z :=
      ((radiusSq_smooth G).contDiffAt.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).pow 2
    exact (hA₁.div hB₁ (pow_ne_zero 2 hz.ne')).differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  change fderiv ℝ (d1 (fun x => (radiusSq G x)⁻¹) j) z (axis i) = _
  rw [he.fderiv_eq, ← h.deriv]
  change deriv (fun t : ℝ => -2 * (G *ᵥ (fun k => (z + t • v) k)) j /
    radiusSq G (z + t • v) ^ 2) 0 = _
  have hd₀ := hD.deriv
  simp only [Pi.pow_apply, zero_smul, add_zero] at hd₀
  change deriv (fun t : ℝ => -2 * (G *ᵥ (fun k => (z + t • v) k)) j /
    radiusSq G (z + t • v) ^ 2) 0 = _ at hd₀
  rw [hd₀]
  field_simp
  ring


private theorem hess_radialInv {G : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G) {z : E n}
    (hz : 0 < radiusSq G z) (v : Fin n → ℝ) :
    covHess (fun _ => G) (fun x => (radiusSq G x)⁻¹) z v v =
      8 * (bf G v (fun k => z k)) ^ 2 / radiusSq G z ^ 3 -
        2 * qd G v / radiusSq G z ^ 2 := by
  let q := radiusSq G z
  let r := G *ᵥ (fun k => z k)
  have hs (i j : Fin n) : G j i = G i j := congrFun (congrFun hG i) j
  have hΓ (k i j : Fin n) : christoffel (fun _ => G) z k i j = 0 := by simp [christoffel, d1]
  have hsum (i j : Fin n) :
      (8 * r i * r j / q ^ 3 - 2 * G j i / q ^ 2) * v i * v j =
      (8 / q ^ 3) * (v i * r i) * (v j * r j) - (2 / q ^ 2) * (G i j * v i * v j) := by
    rw [hs i j]
    ring
  have hbf : (∑ i, v i * r i) = bf G v (fun k => z k) := rfl
  have hqd : (∑ i, ∑ j, G i j * v i * v j) = qd G v := by
    rw [qd, bf, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum₁ : (∑ i, ∑ j, (8 / q ^ 3) * (v i * r i) * (v j * r j)) =
      (8 / q ^ 3) * (∑ i, v i * r i) ^ 2 := by
    rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum₂ : (∑ i, ∑ j, (2 / q ^ 2) * (G i j * v i * v j)) =
      (2 / q ^ 2) * qd G v := by rw [← hqd]; simp only [Finset.mul_sum]
  simp only [covHess, hΓ, zero_mul, Finset.sum_const_zero, sub_zero, d2_radialInv hG hz]
  change (∑ i, ∑ j, (8 * r i * r j / q ^ 3 - 2 * G j i / q ^ 2) * v i * v j) = _
  simp_rw [hsum, Finset.sum_sub_distrib]
  rw [hsum₁, hsum₂, hbf]
  ring

/-- The inverse squared radius is strict for a constant metric away from its centre.
A smooth germ representative may be used to cut off the singularity. -/
theorem strictAt_radialInv {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {z : E n}
    (hz : 0 < radiusSq G z) {ψ : E n → ℝ}
    (he : ψ =ᶠ[𝓝 z] (fun x => (radiusSq G x)⁻¹)) :
    StrictAt (fun _ => G) ψ z := by
  let w : Fin n → ℝ := fun i => z i
  let q := radiusSq G z
  let s := -2 / q ^ 2
  have hS := transpose_eq_of_posDef hG
  have hq : 0 < q := hz
  have hs : s ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hz.ne')
  have hrvec : (fun i => d1 ψ i z) = G *ᵥ (s • w) := by
    funext i
    simp only [d1, he.fderiv_eq]
    change d1 (fun x => (radiusSq G x)⁻¹) i z = _
    rw [d1_radialInv hS hz, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    dsimp [s, q, w]
    ring
  have hw : w ≠ 0 := by
    intro he
    change 0 < qd G w at hz
    simp [he, qd, bf] at hz
  have hgrad : gradVec (fun _ => G) ψ z = s • w := by
    rw [PG.gradVec_eq, PG.grF_eq, hrvec]
    exact inv_mulVec_mulVec hG _
  have hr : ∃ i, d1 ψ i z ≠ 0 := by
    by_contra! hh
    have hv : (fun i => d1 ψ i z) = 0 := funext hh
    rw [hv] at hrvec
    have h := congrArg (fun v => G⁻¹ *ᵥ v) hrvec
    rw [inv_mulVec_mulVec hG] at h
    simp only [mulVec_zero] at h
    exact hw ((smul_eq_zero.mp h.symm).resolve_left hs)
  let g : E n → Matrix (Fin n) (Fin n) ℝ := fun _ => G
  let e := PG.eV g ψ z
  have hee : bf G e e = 1 := by
    have h := PG.eV_norm (g := g) hG hr
    rw [PG.gInner_eq] at h
    exact h
  have hes : e = ((PG.Nn g ψ z)⁻¹ * s) • w := by
    unfold e PG.eV
    rw [show gradVec g ψ z = s • w from hgrad, smul_smul]
  let k := (PG.Nn g ψ z)⁻¹ * s
  have hke : e = k • w := hes
  have hkq : k ^ 2 * q = 1 := by
    rw [hke, bf_smul_left, bf_smul_right] at hee
    change k * (k * q) = 1 at hee
    nlinarith
  have hk : k ≠ 0 := by
    intro h
    simp [h] at hkq
  have hbf_e : bf G e w ^ 2 = q := by
    rw [hke, bf_smul_left]
    change (k * q) ^ 2 = q
    calc
      _ = (k ^ 2 * q) * q := by ring
      _ = q := by rw [hkq, one_mul]
  have hess_local (v : Fin n → ℝ) :
      covHess g ψ z v v = 8 * bf G v w ^ 2 / q ^ 3 - 2 * qd G v / q ^ 2 := by
    have hdd (i j : Fin n) : d2 ψ i j z = d2 (fun x => (radiusSq G x)⁻¹) i j z := by
      unfold d2
      have hev : (fun x => fderiv ℝ ψ x (axis j)) =ᶠ[𝓝 z]
          (fun x => fderiv ℝ (fun y => (radiusSq G y)⁻¹) x (axis j)) := by
        filter_upwards [he.fderiv (𝕜 := ℝ)] with x hx
        rw [hx]
      rw [hev.fderiv_eq]
    have hd₁ (i : Fin n) : d1 ψ i z = d1 (fun x => (radiusSq G x)⁻¹) i z := by
      unfold d1
      rw [he.fderiv_eq]
    simpa only [covHess, hdd, hd₁, g] using hess_radialInv hS hz v
  refine (PG.strictAt_iff g ψ z).2 ⟨PG.exists_ne_of_fderiv hr, ?_⟩
  intro v hv heV
  have hv0 : bf G v w = 0 := by
    rw [PG.gInner_eq] at hv
    change bf G v e = 0 at hv
    rw [hke, bf_smul_right] at hv
    exact (mul_eq_zero.mp hv).resolve_left hk
  have hv1 : qd G v = 1 := by
    rw [PG.gInner_eq] at heV
    exact heV
  rw [hess_local, hess_local, hbf_e, hv0, hv1, show qd G e = 1 from hee]
  have heq : 8 * q / q ^ 3 - 2 * 1 / q ^ 2 + (8 * 0 ^ 2 / q ^ 3 - 2 * 1 / q ^ 2) =
      4 / q ^ 2 := by field_simp; ring
  rw [heq]
  positivity


theorem strictAt_radialInv_translate {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {a z : E n} (hz : 0 < radiusSq G (z - a)) {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (he : ψ =ᶠ[𝓝 z] (fun x => (radiusSq G (x - a))⁻¹)) :
    StrictAt (fun _ => G) ψ z := by
  let A := GB.affine a 1
  have hAz : A (z - a) = z := by simp [A, GB.affine]
  have ht : Tendsto A (𝓝 (z - a)) (𝓝 z) := by
    have h := (GB.affine_contDiff a 1).continuous.tendsto (z - a)
    rw [show GB.affine a 1 (z - a) = z from hAz] at h
    exact h
  have he' : ψ ∘ A =ᶠ[𝓝 (z - a)] (fun x => (radiusSq G x)⁻¹) := by
    filter_upwards [he.comp_tendsto ht] with x hx
    simpa [A, GB.affine, Function.comp_def] using hx
  have hst := strictAt_radialInv hG hz he'
  have hd₁ (i : Fin n) : d1 (ψ ∘ A) i (z - a) = d1 ψ i z := by
    have hd : DifferentiableAt ℝ ψ (GB.affine a 1 (z - a)) := (hψ.differentiable (by simp)) _
    simpa [A, hAz, GB.affine] using d1_affine hd i
  have hd₂ (i j : Fin n) : d2 (ψ ∘ A) i j (z - a) = d2 ψ i j z := by
    have hd : ContDiffAt ℝ 2 ψ (GB.affine a 1 (z - a)) := hψ.contDiffAt.of_le (by simp)
    simpa [A, hAz, GB.affine] using d2_affine hd i j
  let g : E n → Matrix (Fin n) (Fin n) ℝ := fun _ => G
  have hgrad : gradVec g (ψ ∘ A) (z - a) = gradVec g ψ z := by
    rw [PG.gradVec_eq, PG.gradVec_eq]
    unfold PG.grF
    simp [g, hd₁]
  have hN : PG.Nn g (ψ ∘ A) (z - a) = PG.Nn g ψ z := by simp [PG.Nn, gInner, g, hgrad]
  have hE : PG.eV g (ψ ∘ A) (z - a) = PG.eV g ψ z := by rw [PG.eV, PG.eV, hN, hgrad]
  have hH (v w : Fin n → ℝ) : covHess g (ψ ∘ A) (z - a) v w = covHess g ψ z v w := by
    simp [covHess, g, christoffel, hd₂, d1]
  obtain ⟨hn, hs⟩ := (PG.strictAt_iff g (ψ ∘ A) (z - a)).mp hst
  refine (PG.strictAt_iff g ψ z).mpr ⟨?_, ?_⟩
  · intro h0
    apply hn
    have hd (i : Fin n) : fderiv ℝ (ψ ∘ A) (z - a) (axis i) = 0 := by
      change d1 (ψ ∘ A) i (z - a) = 0
      rw [hd₁]
      simp [d1, h0]
    rw [← IH.ofCoords_fderiv (fderiv ℝ (ψ ∘ A) (z - a))]
    ext y
    simp [IH.ofCoords_apply, hd]
  · intro v hv hv'
    have hv0 : gInner g (z - a) v (PG.eV g (ψ ∘ A) (z - a)) = 0 := by
      rw [hE]
      simpa [gInner, g] using hv
    have hv1 : gInner g (z - a) v v = 1 := by simpa [gInner, g] using hv'
    simpa only [hH, hE] using hs v hv0 hv1

end LocalCalderon.Thm21.Geom.C8
