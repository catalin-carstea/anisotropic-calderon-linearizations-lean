module

public import Proof.LocalCalderon.InhomWeakForm
import Proof.LocalCalderon.DirichletAbstract
import Proof.LocalCalderon.InteriorH2Calc
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open MeasureTheory Set Filter LocalCalderon.Thm21.Cross
open scoped ContDiff ENNReal InnerProductSpace ComplexConjugate

variable {n : ℕ} {B : Set (E n)}

theorem right_inverse_of_coercive_form (hBf : volume B ≠ ⊤) (L : Op n)
    (A : euclidH10 B hBf →L[ℂ] euclidH10 B hBf) {c : ℝ} (hc : 0 < c)
    (hA : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re ⟪A u, u⟫_ℂ)
    (hpair : ∀ χ, TestFn B χ → ∃ v : euclidH10 B hBf,
      (∀ u, ⟪v, A u⟫_ℂ = ∫ x in B, euclidCoord hBf none u x * L.app χ x) ∧
        (∀ f : Lp ℂ 2 (volume.restrict B),
          ⟪euclidCoord hBf none v, f⟫_ℂ = ∫ x in B, f x * χ x)) :
    ∃ R : Lp ℂ 2 (volume.restrict B) →L[ℂ] Lp ℂ 2 (volume.restrict B),
      ∀ f χ, TestFn B χ →
        (∫ x in B, R f x * L.app χ x) = ∫ x in B, f x * χ x := by
  obtain ⟨e, he⟩ := ContinuousLinearMap.isInvertible_of_coercive A hc hA
  let V := euclidCoord hBf none
  refine ⟨V ∘L e.symm.toContinuousLinearMap ∘L V.adjoint, ?_⟩
  intro f χ hχ
  obtain ⟨v, hv, hv'⟩ := hpair χ hχ
  let u := e.symm (V.adjoint f)
  have heu : A u = V.adjoint f := by
    rw [← he]
    exact e.apply_symm_apply (V.adjoint f)
  change (∫ x in B, V u x * L.app χ x) = _
  rw [← hv u, heu, ContinuousLinearMap.adjoint_inner_right, hv']

theorem formOperator_pairing (hB : IsOpen B) (hBf : volume B ≠ ⊤)
    (a : E n → Matrix (Fin n) (Fin n) ℝ) (b : E n → Fin n → ℂ) (c : E n → ℂ)
    (ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => (a x i k : ℂ)) B)
    (hAm : ∀ i k, MemLp (fun x => (a x i k : ℂ)) ⊤ (volume.restrict B))
    (hAdm : ∀ i k, MemLp (d1 (fun x => (a x i k : ℂ)) k) ⊤ (volume.restrict B))
    (hbm : ∀ i, MemLp (fun x => b x i) ⊤ (volume.restrict B))
    (hcm : MemLp c ⊤ (volume.restrict B))
    (hDm : ∀ i, MemLp (fun x => divergenceLower a b x i) ⊤ (volume.restrict B))
    (hgood : GoodOp (Op.app ⟨fun x => cplx (a x), b, c⟩) B)
    (χ : E n → ℂ) (hχ : TestFn B χ) :
    ∃ v : euclidH10 B hBf,
      (∀ u, ⟪v, formOperator hBf a (divergenceLower a b) c hAm hDm hcm u⟫_ℂ =
        ∫ x in B, euclidCoord hBf none u x * Op.app ⟨fun x => cplx (a x), b, c⟩ χ x) ∧
      (∀ f : Lp ℂ 2 (volume.restrict B),
        ⟪euclidCoord hBf none v, f⟫_ℂ = ∫ x in B, f x * χ x) := by
  let χc : E n → ℂ := fun x => conj (χ x)
  have htc : TestFn B χc :=
    ⟨Complex.conjCLE.contDiff.comp hχ.1, hχ.2.1.comp_left (map_zero _),
      (tsupport_comp_subset (map_zero (starRingEnd ℂ)) χ).trans hχ.2.2⟩
  let v0 : smoothTests B := ⟨χc, htc⟩
  let v := toEuclidH10 hBf v0
  let V := euclidCoord hBf none
  let A := formOperator hBf a (divergenceLower a b) c hAm hDm hcm
  let L : Op n := ⟨fun x => cplx (a x), b, c⟩
  let q := (memLp_conj (hgood.memLp hχ hBf)).toLp _
  have hv : v.val =ᵐ[volume.restrict B] euclidJet χc := (euclidJet_memLp hBf v0).coeFn_toLp
  refine ⟨v, ?_, ?_⟩
  · intro u
    change ⟪v, A u⟫_ℂ = ∫ x in B, V u x * L.app χ x
    rw [← inner_conj_toLp (hgood.memLp hχ hBf)]
    have hclosed : IsClosed {u : euclidH10 B hBf | ⟪v, A u⟫_ℂ = ⟪q, V u⟫_ℂ} :=
      isClosed_eq ((innerSL ℂ v).continuous.comp A.continuous) ((innerSL ℂ q).continuous.comp V.continuous)
    refine closure_minimal ?_ hclosed (dense_euclidJet hBf u)
    rintro _ ⟨w, rfl⟩
    change ⟪v, A (toEuclidH10 hBf w)⟫_ℂ = ⟪q, V (toEuclidH10 hBf w)⟫_ℂ
    rw [inner_conj_toLp (hgood.memLp hχ hBf)]
    unfold A
    rw [inner_formOperator]
    have hw : (toEuclidH10 hBf w).val =ᵐ[volume.restrict B] euclidJet w.val :=
      (euclidJet_memLp hBf w).coeFn_toLp
    have hV : ⇑(V (toEuclidH10 hBf w)) =ᵐ[volume.restrict B] w.val :=
      ae_coord_toEuclidH10 hBf none w
    calc
      _ = ∫ x in B, (∑ i, ∑ k, d1 χ i x * ((a x i k : ℂ) * d1 w.val k x)) +
          (∑ i, d1 χ i x * (divergenceLower a b x i * w.val x)) + χ x * (c x * w.val x) := by
        refine integral_congr_ae ?_
        filter_upwards [hv, hw] with x hx hx'
        rw [hx, hx']
        have hχd : ∀ i, d1 χc i x = conj (d1 χ i x) :=
          IH.d1_conj (hχ.1.differentiable (by simp) x)
        change (∑ i, ∑ k, conj (d1 χc i x) * ((a x i k : ℂ) * d1 w.val k x)) +
            (∑ i, conj (d1 χc i x) * (divergenceLower a b x i * w.val x)) +
            conj (χc x) * (c x * w.val x) = _
        simp [hχd, χc]
      _ = ∫ x in B, w.val x * L.app χ x :=
        smooth_form_eq_app hB hBf a b c ha hAm hAdm hbm hcm w.2 hχ
      _ = _ := integral_congr_ae (hV.symm.mono fun x hx => congrArg (fun z => z * L.app χ x) hx)
  · intro f
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_coord_toEuclidH10 hBf none v0] with x hx
    change V v x = χc x at hx
    rw [RCLike.inner_apply, hx]
    simp [χc]

end LocalCalderon.Thm21.Inhom
