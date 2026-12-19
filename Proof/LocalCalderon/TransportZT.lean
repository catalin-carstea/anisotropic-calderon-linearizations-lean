module

public import Proof.LocalCalderon.TransportGhost
import Mathlib

/-! Chart-level vocabulary for the transport of `H2Trace` data: the zero-trace datum `ZT`,
congruence on a relatively open set, and the weak partial derivatives of smooth functions up to
the face. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

theorem interior_inter_range {O : Set (E n)} (hO : IsOpen O) :
    interior (O ∩ range (𝓡∂ n)) = O ∩ {y | 0 < y 0} := by
  rw [interior_inter, hO.interior_eq, interior_range_modelWithCornersEuclideanHalfSpace]

theorem RelOpen.uniqueDiffOn {D : Set (E n)} (hD : RelOpen D) : UniqueDiffOn ℝ D := by
  obtain ⟨O, hO, rfl⟩ := hD
  rw [inter_comm]
  exact (𝓡∂ n).uniqueDiffOn.inter hO

theorem RelOpen.subset_range {D : Set (E n)} (hD : RelOpen D) : D ⊆ range (𝓡∂ n) := by
  obtain ⟨O, hO, rfl⟩ := hD
  exact inter_subset_right

theorem RelOpen.interior_subset {D : Set (E n)} (hD : RelOpen D) : interior D ⊆ D :=
  _root_.interior_subset

/-- Derivative along the `j`-th axis within the half space. -/
def dpart (j : Fin n) (f : E n → ℂ) (z : E n) : ℂ :=
  fderivWithin ℝ f (range (𝓡∂ n)) z (axis j)

section Basic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem byParts_congr {D : Set (E n)} (hD : RelOpen D) {i : Fin n} {f f' v v' : E n → F}
    (hf : EqOn f f' D) (hv : EqOn v v' D) (h : ByParts D i f v) : ByParts D i f' v' := by
  intro φ hφ hc hs
  have e1 : ∫ y in D, partialD i φ y • f' y = ∫ y in D, partialD i φ y • f y :=
    setIntegral_congr_fun hD.measurableSet (fun y hy => by simp only [hf hy])
  have e2 : ∫ y in D, φ y • v' y = ∫ y in D, φ y • v y :=
    setIntegral_congr_fun hD.measurableSet (fun y hy => by simp only [hv hy])
  rw [e1, e2]
  exact h φ hφ hc hs

theorem localL2_congr {D : Set (E n)} {f g : E n → F} (hf : LocalL2 D f)
    (h : ∀ y ∈ D, f y = g y) : LocalL2 D g := by
  intro K hK hKc
  refine (hf K hK hKc).ae_eq ?_
  exact ae_restrict_of_forall_mem hKc.measurableSet fun y hy => h y (hK hy)

theorem weakPartial_congr {D : Set (E n)} (hD : RelOpen D) {i : Fin n} {f f' v v' : E n → F}
    (hf : EqOn f f' D) (hv : EqOn v v' D) (h : WeakPartial D i f v) : WeakPartial D i f' v' := by
  refine ⟨localL2_congr h.1 (fun y hy => hv hy), ?_⟩
  have hI : MeasurableSet (interior D) := isOpen_interior.measurableSet
  refine (h.2.congr_ae ?_).congr_ae_deriv ?_
  · exact (ae_restrict_iff' hI).2 (Eventually.of_forall fun y hy => hf (interior_subset hy))
  · exact (ae_restrict_iff' hI).2 (Eventually.of_forall fun y hy => hv (interior_subset hy))

theorem weakPartial_add {D : Set (E n)} {i : Fin n} {f g v w : E n → F}
    (hf : WeakPartial D i f v) (hg : WeakPartial D i g w) :
    WeakPartial D i (fun y => f y + g y) (fun y => v y + w y) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem weakPartial_sub {D : Set (E n)} {i : Fin n} {f g v w : E n → F}
    (hf : WeakPartial D i f v) (hg : WeakPartial D i g w) :
    WeakPartial D i (fun y => f y - g y) (fun y => v y - w y) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem weakPartial_of_byParts {D : Set (E n)} (hD : RelOpen D) {i : Fin n} {f v : E n → F}
    (hf : LocalL2 D f) (hv : LocalL2 D v) (hb : ByParts D i f v) : WeakPartial D i f v := by
  obtain ⟨O, hO, rfl⟩ := hD
  refine ⟨hv, ?_⟩
  have g := hasWeakLineDerivOn_ghost hO hf hv hb
  have hle : (⟨interior (O ∩ range (𝓡∂ n)), isOpen_interior⟩ : Opens (E n)) ≤ ghostOpen hO := by
    intro y hy
    exact Or.inl (interior_subset hy).1
  have g2 := g.mono hle
  have hI : MeasurableSet (interior (O ∩ range (𝓡∂ n))) := isOpen_interior.measurableSet
  refine (g2.congr_ae ?_).congr_ae_deriv ?_
  · exact (ae_restrict_iff' hI).2 (Eventually.of_forall fun y hy => by
      show _ = _
      simp [Set.indicator_of_mem (interior_subset hy : y ∈ O ∩ range (𝓡∂ n))])
  · exact (ae_restrict_iff' hI).2 (Eventually.of_forall fun y hy => by
      show _ = _
      simp [Set.indicator_of_mem (interior_subset hy : y ∈ O ∩ range (𝓡∂ n))])

end Basic

/-- A function smooth on a relatively open subset of the half space has its derivatives within the
half space as weak partial derivatives, `L²` up to the face. -/
theorem weakPartial_of_contDiffOn {D : Set (E n)} (hD : RelOpen D) {f : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f D) (j : Fin n) : WeakPartial D j f (dpart j f) := by
  obtain ⟨O, hO, hDO⟩ := hD
  have hD' : RelOpen D := ⟨O, hO, hDO⟩
  have hfd : ∀ z ∈ D, dpart j f z = fderivWithin ℝ f D z (axis j) := by
    intro z hz
    unfold dpart
    rw [hDO] at hz ⊢
    rw [inter_comm, fderivWithin_inter (hO.mem_nhds hz.1)]
  have hc : ContinuousOn (fun z => fderivWithin ℝ f D z (axis j)) D :=
    ((hf.continuousOn_fderivWithin hD'.uniqueDiffOn (by simp)).clm_apply continuousOn_const)
  have hc' : ContinuousOn (dpart j f) D := hc.congr hfd
  refine ⟨localL2_of_continuousOn hc', ?_⟩
  have hC : ContDiffOn ℝ 1 f (interior D) := (hf.of_le (by simp)).mono interior_subset
  have hw := (hC.hasWeakFDerivOn_fderiv (μ := volume)
    (Ω := ⟨interior D, isOpen_interior⟩)).hasWeakLineDerivOn (axis j)
  refine hw.congr_ae_deriv ?_
  refine (ae_restrict_iff' isOpen_interior.measurableSet).mpr (Eventually.of_forall fun z hz => ?_)
  have hzD : z ∈ D := interior_subset hz
  change fderiv ℝ f z (axis j) = dpart j f z
  unfold dpart
  rw [fderivWithin_of_mem_nhds (s := range (𝓡∂ n)) (by
    rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
    have := mem_interior_iff_mem_nhds.mp hz
    rw [hDO, interior_inter_range hO] at hz
    exact hz.2)]

/-- The zero-trace datum: `w` has `ByParts` derivatives `v i` in every direction, all `L²` up to
the face, and each `v i` is weakly differentiable with `L²` derivatives. -/
def ZT (T : Set (E n)) (w : E n → ℂ) (v : Fin n → E n → ℂ) : Prop :=
  LocalL2 T w ∧ (∀ i, LocalL2 T (v i) ∧ ByParts T i w (v i)) ∧
    ∀ i j, ∃ z, WeakPartial T j (v i) z

theorem ZT.localL2 {T : Set (E n)} {w : E n → ℂ} {v : Fin n → E n → ℂ} (h : ZT T w v) :
    LocalL2 T w := h.1

theorem ZT.localL2_deriv {T : Set (E n)} {w : E n → ℂ} {v : Fin n → E n → ℂ} (h : ZT T w v)
    (i : Fin n) : LocalL2 T (v i) := (h.2.1 i).1

theorem ZT.byParts {T : Set (E n)} {w : E n → ℂ} {v : Fin n → E n → ℂ} (h : ZT T w v)
    (i : Fin n) : ByParts T i w (v i) := (h.2.1 i).2

theorem ZT.weakPartial {T : Set (E n)} (hT : RelOpen T) {w : E n → ℂ} {v : Fin n → E n → ℂ}
    (h : ZT T w v) (i : Fin n) : WeakPartial T i w (v i) :=
  weakPartial_of_byParts hT h.localL2 (h.localL2_deriv i) (h.byParts i)

theorem ZT.congr {T : Set (E n)} (hT : RelOpen T) {w w' : E n → ℂ} {v v' : Fin n → E n → ℂ}
    (hw : EqOn w w' T) (hv : ∀ i, EqOn (v i) (v' i) T) (h : ZT T w v) : ZT T w' v' := by
  refine ⟨localL2_congr h.1 (fun y hy => hw hy), fun i => ⟨localL2_congr (h.2.1 i).1 (fun y hy => hv i hy),
    byParts_congr hT hw (hv i) (h.2.1 i).2⟩, fun i j => ?_⟩
  obtain ⟨z, hz⟩ := h.2.2 i j
  exact ⟨z, weakPartial_congr hT (hv i) (fun _ _ => rfl) hz⟩

end LocalCalderon
