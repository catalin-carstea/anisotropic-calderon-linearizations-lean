module

public import Proof.LocalCalderon.GlobalN4Glue

@[expose] public section
noncomputable section

namespace LocalCalderon.Global

open Set Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace M] [MeasurableSpace N]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Cc" => 𝓘(ℝ, ℂ)

omit [MeasurableSpace M] in
theorem n4_pullMetric_congr {φ ψ : E n → M} {y : E n} (h : φ =ᶠ[𝓝 y] ψ)
    (g : Metric n M) : pullMetric g φ =ᶠ[𝓝 y] pullMetric g ψ := by
  filter_upwards [h.eventuallyEq_nhds] with z hz
  unfold pullMetric
  rw [hz.mfderiv_eq (I := Ie) (I' := J), hz.eq_of_nhds]
  rfl

omit [IsManifold (𝓡∂ n) ∞ M] [MeasurableSpace M] in
theorem n4_pullForm_congr {φ ψ : E n → M} {y : E n} (h : φ =ᶠ[𝓝 y] ψ)
    (A : Form n M) : pullForm A φ =ᶠ[𝓝 y] pullForm A ψ := by
  filter_upwards [h.eventuallyEq_nhds] with z hz
  unfold pullForm
  rw [hz.mfderiv_eq (I := Ie) (I' := J), hz.eq_of_nhds]
  rfl

omit [NeZero n] in
theorem n4_magOp_app_congr {g g' : E n → Matrix (Fin n) (Fin n) ℝ}
    {A A' : E n → Fin n → ℂ} {q q' u u' : E n → ℂ} {y : E n}
    (hg : g =ᶠ[𝓝 y] g') (hA : A =ᶠ[𝓝 y] A') (hq : q =ᶠ[𝓝 y] q') (hu : u =ᶠ[𝓝 y] u') :
    (Thm21.magOp g A q).app u y = (Thm21.magOp g' A' q').app u' y := by
  have hJ : Thm21.Jg g =ᶠ[𝓝 y] Thm21.Jg g' := hg.fun_comp (fun m => Real.sqrt m.det)
  have hD : Thm21.Dg g =ᶠ[𝓝 y] Thm21.Dg g' :=
    hg.fun_comp (fun m => Real.sqrt m.det • m⁻¹)
  have hd (i k : Fin n) :
      (fun z => (Thm21.Dg g z i k : ℂ)) =ᶠ[𝓝 y] (fun z => (Thm21.Dg g' z i k : ℂ)) :=
    hD.fun_comp (fun m => (m i k : ℂ))
  have hda (i k : Fin n) :
      (fun z => (Thm21.Dg g z i k : ℂ) * A z k) =ᶠ[𝓝 y]
        (fun z => (Thm21.Dg g' z i k : ℂ) * A' z k) :=
    (hd i k).mul (hA.fun_comp (fun a => a k))
  simp only [Thm21.Op.app, Thm21.Op.jet, Thm21.magOp, Thm21.d1,
    hu.eq_of_nhds, hu.fderiv_eq, (hu.fderiv (𝕜 := ℝ)).fderiv_eq,
    hJ.eq_of_nhds, hD.eq_of_nhds, hA.eq_of_nhds, hq.eq_of_nhds,
    (hd _ _).fderiv_eq, (hda _ _).fderiv_eq]

variable {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
  {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}

/-- The common cap itself is an initial match with both factors equal to one. -/
def n4_cap_candidate (S : PreEnlarged n g g' Γ Δ ι A A' q q') : N4Candidate S := ⟨S.c₁.E, S.θ, 1, 1, by
  obtain ⟨Ω, hΩ, hE, hθ, hi, _, hψ, hInv, _, hCap⟩ := S.θ_nbhd
  have hEO : S.c₁.E ⊆ Ω := subset_closure.trans hE
  refine
    ⟨S.c₁.isOpen_E, S.c₁.isConnected_E, S.c₁.E_interior, Subset.rfl,
      ⟨hθ.mono hEO, contMDiffOn_const, contMDiffOn_const⟩, hi.mono hEO, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCap]
    exact S.c₂.E_interior
  · rw [hCap]
    exact S.c₂.isOpen_E
  · exact ⟨S.θinv, hψ.mono (image_mono hEO), fun x hx => hInv (hEO hx)⟩
  · intro x hx
    norm_num
  · simp
  · intro c hc u hu y hy
    have hchain (z : E n) (hz : z ∈ c.U) (v : E n) :
        mfderiv Ie J (S.θ ∘ c.φ) z v =
          mfderiv J J S.θ (c.φ z) (mfderiv Ie J c.φ z v) := by
      have hzΩ := hEO (hc (mem_image_of_mem _ hz))
      have hθz := (hθ.contMDiffAt (hΩ.mem_nhds hzΩ)).mdifferentiableAt (by simp)
      have hcz := (c.smooth.contMDiffAt (c.U.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
      rw [mfderiv_comp z hθz hcz]
      rfl
    have hmet : pullMetric S.g₂ (S.θ ∘ c.φ) =ᶠ[𝓝 y] pullMetric S.g₁ c.φ := by
      filter_upwards [c.U.isOpen.mem_nhds hy] with z hz
      funext i j
      unfold pullMetric
      rw [hchain z hz, hchain z hz]
      exact S.cap_metric (c.φ z) (hc (mem_image_of_mem _ hz)) _ _
    have hform : pullForm S.A₂ (S.θ ∘ c.φ) =ᶠ[𝓝 y] pullForm S.A₁ c.φ := by
      filter_upwards [c.U.isOpen.mem_nhds hy] with z hz
      funext i
      unfold pullForm
      rw [hchain z hz]
      exact S.cap_form (c.φ z) (hc (mem_image_of_mem _ hz)) _
    have hpot : S.q₂ ∘ S.θ ∘ c.φ =ᶠ[𝓝 y] S.q₁ ∘ c.φ := by
      filter_upwards [c.U.isOpen.mem_nhds hy] with z hz
      exact S.cap_pot (c.φ z) (hc (mem_image_of_mem _ hz))
    change _ = (1 : ℂ) * (patchOp c S.g₁ S.A₁ S.q₁).app (fun z => (1 : ℂ) * u z) y
    simp only [one_mul, patchOp]
    exact n4_magOp_app_congr hmet hform hpot EventuallyEq.rfl⟩


omit [NeZero n] in
theorem n4_magOp_app_translate (g : E n → Matrix (Fin n) (Fin n) ℝ) (A : E n → Fin n → ℂ)
    (q u : E n → ℂ) (a z : E n) :
    (Thm21.magOp (fun x => g (x + a)) (fun x => A (x + a)) (fun x => q (x + a))).app
      (fun x => u (x + a)) z = (Thm21.magOp g A q).app u (z + a) := by
  have hD (x : E n) : Thm21.Dg (fun t => g (t + a)) x = Thm21.Dg g (x + a) := rfl
  have hJ (x : E n) : Thm21.Jg (fun t => g (t + a)) x = Thm21.Jg g (x + a) := rfl
  have h1 : fderiv ℝ (fun x => u (x + a)) = fun x => fderiv ℝ u (x + a) :=
    funext (fun _ => fderiv_comp_add_right a)
  have hd (i k : Fin n) :
      fderiv ℝ (fun x => (Thm21.Dg g (x + a) i k : ℂ)) z =
        fderiv ℝ (fun x => (Thm21.Dg g x i k : ℂ)) (z + a) :=
    fderiv_comp_add_right (f := fun x => (Thm21.Dg g x i k : ℂ)) a
  have hda (i k : Fin n) :
      fderiv ℝ (fun x => (Thm21.Dg g (x + a) i k : ℂ) * A (x + a) k) z =
        fderiv ℝ (fun x => (Thm21.Dg g x i k : ℂ) * A x k) (z + a) :=
    fderiv_comp_add_right (f := fun x => (Thm21.Dg g x i k : ℂ) * A x k) a
  simp only [Thm21.Op.app, Thm21.Op.jet, Thm21.magOp, Thm21.d1, hD, hJ,
    h1, hd, hda, fderiv_comp_add_right]

omit [IsManifold (𝓡∂ n) ∞ M] [MeasurableSpace M] in
theorem n4_mfderiv_translate {φ : E n → M} {a z : E n}
    (h : MDifferentiableAt Ie J φ (z + a)) :
    mfderiv Ie J (fun x => φ (x + a)) z = mfderiv Ie J φ (z + a) := by
  have d : HasFDerivAt (fun x : E n => x + a) (ContinuousLinearMap.id ℝ (E n)) z :=
    (hasFDerivAt_id z).add_const a
  rw [show (fun x => φ (x + a)) = φ ∘ (fun x => x + a) from rfl,
    mfderiv_comp z h d.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, d.fderiv]
  rfl


/-- Restrict an arbitrary coordinate patch to an open target, recentering
at the point of the restriction at which the operator is to be read. -/
def n4_restrictPatch (c : CoordPatch n M) {V : Set M} (hV : IsOpen V)
    {y : E n} (hy : y ∈ c.U) (hyV : c.φ y ∈ V) : CoordPatch n M := by
  let U' := (fun z => z + y) ⁻¹' ((c.U : Set (E n)) ∩ c.φ ⁻¹' V)
  have hU : IsOpen ((c.U : Set (E n)) ∩ c.φ ⁻¹' V) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz, hzV⟩
    exact inter_mem (c.U.isOpen.mem_nhds hz)
      ((c.smooth.continuousOn.continuousAt (c.U.isOpen.mem_nhds hz)).eventually_mem
        (hV.mem_nhds hzV))
  have hi : (fun z => c.φ (z + y)) '' U' = (c.φ '' c.U) ∩ V := by
    ext p
    constructor
    · rintro ⟨z, ⟨hz, hzV⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hz, hzV⟩
    · rintro ⟨⟨z, hz, rfl⟩, hzV⟩
      refine ⟨z - y, ?_, by simp⟩
      change z - y + y ∈ ((c.U : Set (E n)) ∩ c.φ ⁻¹' V)
      rw [sub_add_cancel]
      exact ⟨hz, hzV⟩
  have hs : ContMDiff Ie Ie ∞ (fun z : E n => z + y) :=
    (contDiff_id.add contDiff_const).contMDiff
  have ht : ContMDiff Ie Ie ∞ (fun z : E n => z - y) :=
    (contDiff_id.sub contDiff_const).contMDiff
  refine ⟨⟨U', hU.preimage (continuous_id.add continuous_const)⟩, ?_,
    fun z => c.φ (z + y), fun p => c.ψ p - y, ?_, ?_, ?_, ?_, ?_⟩
  · change (0 : E n) + y ∈ ((c.U : Set (E n)) ∩ c.φ ⁻¹' V)
    rw [zero_add]
    exact ⟨hy, hyV⟩
  · exact c.smooth.comp hs.contMDiffOn (fun _ hz => hz.1)
  · change ContMDiffOn J Ie ∞ (fun p => c.ψ p - y) ((fun z => c.φ (z + y)) '' U')
    rw [hi]
    exact ht.comp_contMDiffOn (c.inv_smooth.mono inter_subset_left)
  · intro z hz
    rw [c.left_inv (z + y) hz.1, add_sub_cancel_right]
  · change IsOpen ((fun z => c.φ (z + y)) '' U')
    rw [hi]
    exact c.isOpen_image.inter hV
  · change (fun z => c.φ (z + y)) '' U' ⊆ (J).interior M
    rw [hi]
    exact inter_subset_left.trans c.image_interior

omit [IsManifold (𝓡∂ n) ∞ M] [MeasurableSpace M] in
theorem n4_restrictPatch_image (c : CoordPatch n M) {V : Set M} (hV : IsOpen V)
    {y : E n} (hy : y ∈ c.U) (hyV : c.φ y ∈ V) :
    let d := n4_restrictPatch c hV hy hyV
    d.φ '' d.U ⊆ V := by
  rintro d p ⟨z, hz, rfl⟩
  exact hz.2

/-- A patch density identity at the center of a restricted translated patch
reads as the corresponding density identity at the original point. -/
theorem n4_density_of_local {S : PreEnlarged n g g' Γ Δ ι A A' q q'}
    (Φ : M → N) (a b : M → ℂ)
    (heq : ∀ C : N4Candidate S, ∀ x ∈ C.W, Φ x = C.map x ∧ a x = C.a x ∧ b x = C.b x) :
    DensityGaugeOn S.g₁ S.A₁ S.q₁ S.g₂ S.A₂ S.q₂ (⋃ C : N4Candidate S, C.W) Φ a b := by
  intro c hc u hu y hy
  obtain ⟨C, hyC⟩ := mem_iUnion.mp (hc (mem_image_of_mem c.φ hy))
  let d := n4_restrictPatch c C.matchOn.isOpen hy hyC
  let U' := (c.U : Set (E n)) ∩ c.φ ⁻¹' C.W
  have hU : U' ∈ 𝓝 y := inter_mem (c.U.isOpen.mem_nhds hy)
    ((c.smooth.continuousOn.continuousAt (c.U.isOpen.mem_nhds hy)).eventually_mem
      (C.matchOn.isOpen.mem_nhds hyC))
  have hm : Φ ∘ c.φ =ᶠ[𝓝 y] C.map ∘ c.φ := by
    filter_upwards [hU] with z hz
    exact (heq C (c.φ z) hz.2).1
  have ha : (fun z => a (c.φ z) * u z) =ᶠ[𝓝 y] (fun z => C.a (c.φ z) * u z) := by
    filter_upwards [hU] with z hz
    rw [(heq C (c.φ z) hz.2).2.1]
  rw [n4_magOp_app_congr (n4_pullMetric_congr hm S.g₂) (n4_pullForm_congr hm S.A₂)
    (hm.fun_comp S.q₂) EventuallyEq.rfl, (heq C (c.φ y) hyC).2.2]
  unfold patchOp
  rw [n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl ha]
  have hUd : d.φ '' d.U ⊆ C.W := n4_restrictPatch_image c C.matchOn.isOpen hy hyC
  have hu' : ContDiff ℝ ∞ (fun z => u (z + y)) := hu.comp (contDiff_id.add contDiff_const)
  have hd := C.matchOn.density d hUd (fun z => u (z + y)) hu' 0 d.zero_mem
  have hshift : ∀ᶠ z : E n in 𝓝 (0 : E n), z + y ∈ U' := by
    exact (continuous_id.add continuous_const).continuousAt.eventually_mem (by simpa using hU)
  have hcder : ∀ᶠ z : E n in 𝓝 (0 : E n),
      mfderiv Ie J d.φ z = mfderiv Ie J c.φ (z + y) := by
    filter_upwards [hshift] with z hz
    exact n4_mfderiv_translate
      ((c.smooth.contMDiffAt (c.U.isOpen.mem_nhds hz.1)).mdifferentiableAt (by simp))
  have dd : ContMDiffOn Ie J ∞ (C.map ∘ c.φ) U' :=
    C.matchOn.smooth.1.comp (c.smooth.mono inter_subset_left) (fun _ hz => hz.2)
  have hUo : IsOpen U' := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz, hzV⟩
    exact inter_mem (c.U.isOpen.mem_nhds hz)
      ((c.smooth.continuousOn.continuousAt (c.U.isOpen.mem_nhds hz)).eventually_mem
        (C.matchOn.isOpen.mem_nhds hzV))
  have hCder : ∀ᶠ z : E n in 𝓝 (0 : E n),
      mfderiv Ie J (C.map ∘ d.φ) z = mfderiv Ie J (C.map ∘ c.φ) (z + y) := by
    filter_upwards [hshift] with z hz
    exact n4_mfderiv_translate ((dd.contMDiffAt (hUo.mem_nhds hz)).mdifferentiableAt (by simp))
  have hCM : pullMetric S.g₂ (C.map ∘ d.φ) =ᶠ[𝓝 (0 : E n)]
      (fun z => pullMetric S.g₂ (C.map ∘ c.φ) (z + y)) := by
    filter_upwards [hCder] with z hz
    unfold pullMetric
    rw [hz]
    rfl
  have hCA : pullForm S.A₂ (C.map ∘ d.φ) =ᶠ[𝓝 (0 : E n)]
      (fun z => pullForm S.A₂ (C.map ∘ c.φ) (z + y)) := by
    filter_upwards [hCder] with z hz
    unfold pullForm
    rw [hz]
    rfl
  have hcM : pullMetric S.g₁ d.φ =ᶠ[𝓝 (0 : E n)]
      (fun z => pullMetric S.g₁ c.φ (z + y)) := by
    filter_upwards [hcder] with z hz
    unfold pullMetric
    rw [hz]
    rfl
  have hcA : pullForm S.A₁ d.φ =ᶠ[𝓝 (0 : E n)]
      (fun z => pullForm S.A₁ c.φ (z + y)) := by
    filter_upwards [hcder] with z hz
    unfold pullForm
    rw [hz]
    rfl
  change (Thm21.magOp _ _ (fun z => (S.q₂ ∘ C.map ∘ c.φ) (z + y))).app _ _ =
    C.b (c.φ (0 + y)) * (Thm21.magOp _ _ (fun z => (S.q₁ ∘ c.φ) (z + y))).app
      (fun z => (fun t => C.a (c.φ t) * u t) (z + y)) _ at hd
  rw [n4_magOp_app_congr hCM hCA EventuallyEq.rfl EventuallyEq.rfl,
    n4_magOp_app_congr hcM hcA EventuallyEq.rfl EventuallyEq.rfl] at hd
  rw [n4_magOp_app_translate,
    n4_magOp_app_translate _ _ _ (fun z => C.a (c.φ z) * u z), zero_add] at hd
  exact hd

end LocalCalderon.Global
