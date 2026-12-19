module

public import Proof.LocalCalderon.GlobalG11G8ChartPack
public import Proof.LocalCalderon.GlobalG11G8Matrix

@[expose] public section
noncomputable section
namespace LocalCalderon.G8
open Set MeasureTheory Filter TopologicalSpace TauCeti LocalCalderon.G6
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

private def component : Bool → ℂ →L[ℝ] ℝ
  | false => Complex.reCLM
  | true => Complex.imCLM

private theorem abs_component (l : Bool) (z : ℂ) : |component l z| ≤ ‖z‖ := by
  cases l
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

private theorem norm_le_components (z : ℂ) : ‖z‖ ≤ ∑ l : Bool, |component l z| := by
  simpa [Fintype.sum_bool, component, add_comm] using Complex.norm_le_abs_re_add_abs_im z

/-- The real and imaginary parts satisfy the coupled estimate when the lower-order coefficients
are essentially bounded on a chart half-ball. -/
theorem bdry_complex {O : Set (E n)} (hO : IsOpen O)
    {B : Opens (E n)} (hBO : closure (B : Set (E n)) ⊆ O)
    (hBc : IsCompact (closure (B : Set (E n))))
    {U : E n → ℂ} {D : Fin n → E n → ℂ} {w : Fin n → Fin n → E n → ℂ}
    (hU : LocalL2 (O ∩ range (𝓡∂ n)) U)
    (hD : ∀ i, WeakPartial (O ∩ range (𝓡∂ n)) i U (D i))
    (hw : ∀ i j, WeakPartial (O ∩ range (𝓡∂ n)) j (D i) (w i j))
    (hb : ByParts (O ∩ range (𝓡∂ n)) 0 U (D 0))
    {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : ContinuousOn a (O ∩ range (𝓡∂ n)))
    (hap : ∀ x ∈ O ∩ range (𝓡∂ n), (a x).PosDef)
    {b : Fin n → E n → ℂ} {c : E n → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ᵐ x ∂volume.restrict ((B ⊓ Hn n : Opens (E n)) : Set (E n)),
      (∀ j, ‖b j x‖ ≤ C) ∧ ‖c x‖ ≤ C)
    (heq : ∀ᵐ x ∂volume.restrict ((B ⊓ Hn n : Opens (E n)) : Set (E n)),
      (∑ i, ∑ j, (a x i j : ℂ) * w j i x) = c x * U x + ∑ j, b j x * D j x)
    {x₀ : E n} (hx₀ : x₀ ∈ B) :
    ∃ r > 0, _root_.Metric.ball x₀ r ⊆ B ∧ ∃ C',
      ∀ᵐ x ∂volume.restrict ((Hn n : Set (E n)) ∩ _root_.Metric.ball x₀ r), ‖U x‖ ≤ C' := by
  classical
  let Ω := B ⊓ Hn n
  have hΩ : closure (Ω : Set (E n)) ⊆ O ∩ range (𝓡∂ n) := by
    refine closure_minimal ?_ ((isClosed_closure (s := (B : Set (E n)))).inter
      (𝓡∂ n).isClosed_range) |>.trans ?_
    · intro y hy
      exact ⟨subset_closure hy.1, mem_range_iff.2 (le_of_lt hy.2)⟩
    · exact inter_subset_inter hBO Subset.rfl
  choose v hv0 hv hvg hvh using
    fun l => package_halfBall hO hBO hBc hU hD hw hb (component l)
  let f : Bool → E n → ℝ := fun l x =>
    traceCLM ℝ (E n) (matrixCLM (a x) ∘L Wkp.iteratedGradient 1 (v l) x)
  have ha' : ContinuousOn (fun x => matrixCLM (a x)) (O ∩ range (𝓡∂ n)) :=
    matrixCLM.continuous.comp_continuousOn ha
  have hm : AEStronglyMeasurable (fun x => matrixCLM (a x)) (volume.restrict (Ω : Set (E n))) :=
    (ha'.mono (subset_closure.trans hΩ)).aestronglyMeasurable Ω.isOpen.measurableSet
  have hfm (l) : AEStronglyMeasurable (f l) (volume.restrict (Ω : Set (E n))) := by
    apply (traceCLM ℝ (E n)).continuous.comp_aestronglyMeasurable
    have hcomp : Continuous (fun p : (E n →L[ℝ] E n) × (E n →L[ℝ] E n) => p.1 ∘L p.2) := by
      fun_prop
    exact hcomp.comp_aestronglyMeasurable (hm.prodMk (Lp.aestronglyMeasurable _))
  have hcf (l) : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      f l x = component l (c x * U x + ∑ j, b j x * D j x) := by
    filter_upwards [heq, hvh l] with x hx hh
    change traceCLM ℝ (E n) (matrixCLM (a x) ∘L Wkp.iteratedGradient 1 (v l) x) = _
    rw [hh, matrixCLM_trace, ← hx, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul (component l) (a x i j) (w j i x)).symm
  have hdom' : Dom ((n + 1 : ℕ) * C) (Ω : Set (E n))
      (fun l => Wkp.value 2 (v l)) (fun l => grad (v l)) f := by
    intro l
    filter_upwards [hdom, hcf l, ae_all_iff.2 hv, ae_all_iff.2 hvg] with x hx hf hxv hxg
    let S := ∑ k : Bool, (|Wkp.value 2 (v k) x| + ‖grad (v k) x‖)
    change |f l x| ≤ (n + 1 : ℕ) * C * (1 + S)
    have hSn : 0 ≤ S := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (norm_nonneg _)
    have huS : ‖U x‖ ≤ S := calc
      ‖U x‖ ≤ ∑ k : Bool, |component k (U x)| := norm_le_components _
      _ ≤ S := Finset.sum_le_sum fun k _ => by rw [hxv k]; exact le_add_of_nonneg_right (norm_nonneg _)
    have hdS (j) : ‖D j x‖ ≤ S := calc
      ‖D j x‖ ≤ ∑ k : Bool, |component k (D j x)| := norm_le_components _
      _ ≤ S := Finset.sum_le_sum fun k _ => by
        have he : grad (v k) x j = component k (D j x) := by rw [hxg k, vecOf_apply]; rfl
        have hn : |component k (D j x)| ≤ ‖grad (v k) x‖ := by
          rw [← he, ← Real.norm_eq_abs]
          exact PiLp.norm_apply_le (grad (v k) x) j
        exact hn.trans (le_add_of_nonneg_left (abs_nonneg _))
    rw [hf]
    calc
      _ ≤ ‖c x * U x + ∑ j, b j x * D j x‖ := abs_component _ _
      _ ≤ ‖c x * U x‖ + ∑ j, ‖b j x * D j x‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ C * S + ∑ _j : Fin n, C * S := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul hx.2 huS (norm_nonneg _) hC)
          (Finset.sum_le_sum fun j _ => mul_le_mul (hx.1 j) (hdS j) (norm_nonneg _) hC)
      _ ≤ _ := by simp; nlinarith
  obtain ⟨r, hr, hrB, K, hK⟩ := bdry_bdd_E (Ω := Ω) (U := B)
    (by change ((B : Set (E n)) ∩ (Hn n : Set (E n))) ∩ B = _
        rw [inter_right_comm, inter_self, inter_comm])
    hm (fun x _ => by
      by_cases hx : x ∈ closure (Ω : Set (E n))
      · exact (ha' x (hΩ hx)).mono (subset_closure.trans hΩ)
      · exact continuousWithinAt_of_notMem_closure hx)
    (fun x _ hx => matrixCLM_elliptic (hap x (hΩ hx)))
    v hv0 f hfm (fun _ => Eventually.of_forall fun _ => rfl) (by positivity) hdom' hx₀
  let T := (Hn n : Set (E n)) ∩ _root_.Metric.ball x₀ r
  have heT : (((Ω ⊓ ⟨_root_.Metric.ball x₀ r, _root_.Metric.isOpen_ball⟩) : Opens (E n)) :
      Set (E n)) = T := by
    change ((B : Set (E n)) ∩ (Hn n : Set (E n))) ∩ _root_.Metric.ball x₀ r = T
    rw [inter_assoc, inter_eq_right.2 (inter_subset_right.trans hrB)]
  refine ⟨r, hr, hrB, 2 * K, ?_⟩
  have hKT (l) : ∀ᵐ x ∂volume.restrict T, |Wkp.value 2 (v l) x| ≤ K := heT ▸ hK l
  have hVT (l) := ae_restrict_of_ae_restrict_of_subset
    (show T ⊆ (Ω : Set (E n)) from fun y hy => ⟨hrB hy.2, hy.1⟩) (hv l)
  filter_upwards [ae_all_iff.2 hKT, ae_all_iff.2 hVT] with x hx hxv
  calc
    ‖U x‖ ≤ ∑ k : Bool, |component k (U x)| := norm_le_components _
    _ ≤ ∑ _k : Bool, K := Finset.sum_le_sum fun k _ => by
      simpa only [hxv k, Function.comp_apply] using hx k
    _ = 2 * K := by simp

end LocalCalderon.G8
