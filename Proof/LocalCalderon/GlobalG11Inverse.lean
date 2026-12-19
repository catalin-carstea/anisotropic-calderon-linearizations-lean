module

public import Proof.LocalCalderon.GlobalG11Sol
import Proof.LocalCalderon.H10Inject
import Proof.LocalCalderon.H10Compact
import Proof.LocalCalderon.DirichletFredholm
import Proof.LocalCalderon.GlobalG10

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter LocalCalderon.FinAtlas
open scoped ContDiff Manifold Topology ENNReal
set_option linter.unusedSectionVars false

section Succ

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem h1Zero_memLp_succ {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M} (h : H1Zero u Du) : MemLp u 2 μ := by
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := M)
  have hq : MemLp (0 : M → ℂ) ⊤ μ := MemLp.zero
  have ha₀ : SmoothForm (0 : Form (m + 1) M) := fun _ _ => contDiffOn_const
  obtain ⟨Λ, hc⟩ := 𝒜.exists_coeffs g ha₀ hq
  obtain ⟨z, hzH, hz⟩ := 𝒜.exists_mem_H_of_density hμ (fun x i j => (hc.hΛ x i j).1)
    (SmoothDens.smoothDensity g hμ) h
  let a : 𝒜.H μ := ⟨z, hzH⟩
  refine (Lp.memLp (KH 𝒜 μ a)).ae_eq ?_
  filter_upwards [hz, coeFn_KH (𝒜 := 𝒜) (μ := μ) a] with x hx he
  rw [he]
  change z x none = u x
  rw [hx]
  rfl

theorem dirichlet_pair_succ {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    {u v F H : M → ℂ} {Du Dv : Form (m + 1) M} (hF : MemLp F 2 μ) (hH : MemLp H 2 μ)
    (hu : WeakDirichlet g μ A q u Du F) (hv : WeakDirichlet g μ (-A) q v Dv H) :
    ∫ x, F x * v x ∂μ = ∫ x, H x * u x ∂μ := by
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := M)
  obtain ⟨Λ, hc⟩ := 𝒜.exists_coeffs g hA hq
  obtain ⟨a₀, ha₀, ha⟩ := 𝒜.exists_mem_H_of_density hμ (fun x i j => (hc.hΛ x i j).1)
    (SmoothDens.smoothDensity g hμ) hu.1
  obtain ⟨b₀, hb₀, hb⟩ := 𝒜.exists_mem_H_of_density hμ (fun x i j => (hc.hΛ x i j).1)
    (SmoothDens.smoothDensity g hμ) hv.1
  let a : 𝒜.H μ := ⟨a₀, ha₀⟩
  let b : 𝒜.H μ := ⟨b₀, hb₀⟩
  have est₁ := H_ext 𝒜 μ (hc.BH a).continuous (ellF 𝒜 μ hF).continuous
    (fun w => by
      rw [hc.BH_apply, ← greenPair_of_ae a ha w, hu.2 w w.2.1 w.2.2, ellF_ι])
  have est₂ := H_ext 𝒜 μ (hc.neg.BH b).continuous (ellF 𝒜 μ hH).continuous
    (fun w => by
      rw [hc.neg.BH_apply, ← greenPair_of_ae b hb w, hv.2 w w.2.1 w.2.2, ellF_ι])
  have hswap : hc.BH a b = hc.neg.BH b a := by
    rw [hc.BH_apply, hc.neg.BH_apply]
    exact integral_congr_ae (Eventually.of_forall fun x => (Epw_neg_swap 𝒜 g A q x _ _).symm)
  calc ∫ x, F x * v x ∂μ = ellF 𝒜 μ hF b := by
        rw [ellF_apply]
        exact integral_congr_ae (hb.mono fun x hx => by
          change F x * v x = F x * b₀ x none
          rw [hx]
          rfl)
    _ = hc.BH a b := (congrFun est₁ b).symm
    _ = hc.neg.BH b a := hswap
    _ = ellF 𝒜 μ hH a := congrFun est₂ a
    _ = ∫ x, H x * u x ∂μ := by
      rw [ellF_apply]
      exact integral_congr_ae (ha.mono fun x hx => by
        change H x * a₀ x none = H x * u x
        rw [hx]
        rfl)

end Succ

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem h1Zero_memLp {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form n M} (h : H1Zero u Du) : MemLp u 2 μ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  exact h1Zero_memLp_succ hμ h

theorem dirichlet_pair {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    {u v F H : M → ℂ} {Du Dv : Form n M} (hF : MemLp F 2 μ) (hH : MemLp H 2 μ)
    (hu : WeakDirichlet g μ A q u Du F) (hv : WeakDirichlet g μ (-A) q v Dv H) :
    ∫ x, F x * v x ∂μ = ∫ x, H x * u x ∂μ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  exact dirichlet_pair_succ hμ hA hq hF hH hu hv

theorem exists_dirichletInverse {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q) :
    ∃ R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      ∀ (F : M → ℂ) (hF : MemLp F 2 μ) u Du, WeakDirichlet g μ A q u Du F →
        (R (hF.toLp F) : M → ℂ) =ᵐ[μ] u := by
  classical
  obtain ⟨_, hsolv, _⟩ := dirichlet_solvable (n := n) (M := M) hμ hA hq hinj
  obtain ⟨⟨C, hC⟩, hLin⟩ := sol_main hμ hA hq hinj hsolv
  choose u Du hu using fun F : Lp ℂ 2 μ => hsolv F (Lp.memLp F)
  let hU := fun F => h1Zero_memLp hμ (hu F).1
  let R₀ : Lp ℂ 2 μ → Lp ℂ 2 μ := fun F => (hU F).toLp (u F)
  have hR₀ : ∀ F, (R₀ F : M → ℂ) =ᵐ[μ] u F := fun F => MemLp.coeFn_toLp (hU F)
  let R : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := R₀
      map_add' := fun F H => Lp.ext (by
        have he := hLin F H ((F + H : Lp ℂ 2 μ) : M → ℂ) (Lp.memLp F) (Lp.memLp H) (Lp.memLp _) 1 1
          (by filter_upwards [Lp.coeFn_add F H] with x hx; simpa using hx)
          _ _ _ _ _ _ (hu F) (hu H) (hu (F + H))
        filter_upwards [hR₀ (F + H), hR₀ F, hR₀ H, Lp.coeFn_add (R₀ F) (R₀ H), he] with x e eF eH ea eh
        rw [e, ea]
        change u (F + H) x = R₀ F x + R₀ H x
        rw [eF, eH]
        simpa using eh)
      map_smul' := fun c F => Lp.ext (by
        have he := hLin F F ((c • F : Lp ℂ 2 μ) : M → ℂ) (Lp.memLp F) (Lp.memLp F) (Lp.memLp _) c 0
          (by filter_upwards [Lp.coeFn_smul c F] with x hx; simpa using hx)
          _ _ _ _ _ _ (hu F) (hu F) (hu (c • F))
        filter_upwards [hR₀ (c • F), hR₀ F, Lp.coeFn_smul c (R₀ F), he] with x e eF ea eh
        simpa [e, ea, eF] using eh) }
  have hbound (F : Lp ℂ 2 μ) : ‖R F‖ ≤ |C| * ‖F‖ := by
    have hh : ENNReal.ofReal C * eLpNorm (F : M → ℂ) 2 μ ≤
        ENNReal.ofReal |C| * eLpNorm (F : M → ℂ) 2 μ := by
      gcongr
      exact le_abs_self C
    have h := (hC F (Lp.memLp F) _ _ (hu F)).trans hh
    change ‖R₀ F‖ ≤ _
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hR₀ F)]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top F)) h).trans_eq
      (by simp [ENNReal.toReal_mul, abs_nonneg])
  refine ⟨R.mkContinuous |C| hbound, fun F hF v Dv hv => ?_⟩
  let f := hF.toLp F
  have he := hLin F F f hF hF (Lp.memLp f) 1 0
    (by filter_upwards [hF.coeFn_toLp] with x hx; simp [f, hx])
    _ _ _ _ _ _ hv hv (hu f)
  exact (hR₀ f).trans (by simpa using he)

end LocalCalderon.Global.G11
