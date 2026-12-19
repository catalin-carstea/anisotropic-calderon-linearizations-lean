module

public import Proof.LocalCalderon.GlobalN4Separation

@[expose] public section
noncomputable section

namespace LocalCalderon.Global

open Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace M] [MeasurableSpace N]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

variable {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
  {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}

/-- A candidate domain together with its identification and both scalar gauges. -/
structure N4Candidate (S : PreEnlarged n g g' Γ Δ ι A A' q q') where
  W : Set M
  map : M → N
  a : M → ℂ
  b : M → ℂ
  matchOn : MatchOn S W map a b

variable {S : PreEnlarged n g g' Γ Δ ι A A' q q'}

/-- The two response identities identify the gauge on overlaps, and identify
the source point whenever images in two candidate domains coincide. -/
theorem n4_candidates_compatible {T H : Type*} {u₁ : T → M → ℂ} {u₂ : T → N → ℂ}
    {v₁ : H → M → ℂ} {v₂ : H → N → ℂ}
    (hu₁ : N4Separates ((J).interior M) u₁) (hu₂ : N4Separates ((J).interior N) u₂)
    (hv₂ : N4Separates ((J).interior N) v₂)
    (hU : ∀ C : N4Candidate S, ∀ x ∈ C.W, ∀ f,
      u₁ f x = C.a x * u₂ f (C.map x))
    (hV : ∀ C : N4Candidate S, ∀ x ∈ C.W, ∀ f,
      v₁ f x = C.b x * v₂ f (C.map x)) :
    (∀ C D : N4Candidate S, ∀ x ∈ C.W ∩ D.W,
      C.map x = D.map x ∧ C.a x = D.a x ∧ C.b x = D.b x) ∧
    (∀ C D : N4Candidate S, ∀ x ∈ C.W, ∀ y ∈ D.W, C.map x = D.map y → x = y) := by
  constructor
  · intro C D x ⟨hx, hy⟩
    have hCi := C.matchOn.image (mem_image_of_mem C.map hx)
    have hDi := D.matchOn.image (mem_image_of_mem D.map hy)
    obtain ⟨hm, ha⟩ := hu₂.eq_of_scaled hCi hDi (C.matchOn.pos x hx).1
      (fun f => (hU C x hx f).symm.trans (hU D x hy f))
    exact ⟨hm, ha, (hv₂.eq_of_scaled hCi hDi (C.matchOn.pos x hx).2.1
      (fun f => (hV C x hx f).symm.trans (hV D x hy f))).2⟩
  · intro C D x hx y hy hm
    have hb := (D.matchOn.pos y hy).1
    refine (hu₁.eq_of_scaled (C.matchOn.sub hx) (D.matchOn.sub hy) (b := C.a x) hb ?_).1
    intro f
    rw [hU C x hx f, hU D y hy f, hm]
    ring

/-- Compatible candidate maps and scalar gauges glue to a largest match, provided
the coordinate density equality is local under open covers. -/
theorem n4_maximal_of_compatible
    (base : N4Candidate S)
    (hoverlap : ∀ C D : N4Candidate S, ∀ x ∈ C.W ∩ D.W,
      C.map x = D.map x ∧ C.a x = D.a x ∧ C.b x = D.b x)
    (hmaps : ∀ C D : N4Candidate S, ∀ x ∈ C.W, ∀ y ∈ D.W, C.map x = D.map y → x = y)
    (hlocal : ∀ (Φ : M → N) (a b : M → ℂ),
      (∀ C : N4Candidate S, ∀ x ∈ C.W, Φ x = C.map x ∧ a x = C.a x ∧ b x = C.b x) →
      DensityGaugeOn S.g₁ S.A₁ S.q₁ S.g₂ S.A₂ S.q₂ (⋃ C : N4Candidate S, C.W) Φ a b) :
    ∃ (W : Set M) (Φ : M → N) (a b : M → ℂ), MatchOn S W Φ a b ∧
      ∀ (W' : Set M) (Φ' : M → N) (a' b' : M → ℂ), MatchOn S W' Φ' a' b' → W' ⊆ W := by
  classical
  let W := ⋃ C : N4Candidate S, C.W
  have hsub (C : N4Candidate S) : C.W ⊆ W := subset_iUnion (fun C => C.W) C
  let get (x : M) : N4Candidate S :=
    if hx : x ∈ W then (mem_iUnion.mp hx).choose else base
  have hget {x : M} (hx : x ∈ W) : x ∈ (get x).W := by
    simp only [get, dite_eq_left hx]
    exact (mem_iUnion.mp hx).choose_spec
  let Φ (x : M) := (get x).map x
  let a (x : M) := (get x).a x
  let b (x : M) := (get x).b x
  have heq (C : N4Candidate S) (x : M) (hx : x ∈ C.W) :
      Φ x = C.map x ∧ a x = C.a x ∧ b x = C.b x :=
    hoverlap (get x) C x ⟨hget (hsub C hx), hx⟩
  have hinj : InjOn Φ W := fun x hx y hy h =>
    hmaps (get x) (get y) x (hget hx) y (hget hy) h
  have himage (C : N4Candidate S) : Φ '' C.W = C.map '' C.W :=
    image_congr (fun x hx => (heq C x hx).1)
  have himage_union : Φ '' W = ⋃ C : N4Candidate S, C.map '' C.W := by
    change Φ '' (⋃ C : N4Candidate S, C.W) = _
    rw [image_iUnion]
    exact congrArg iUnion (funext himage)
  let Ψ : N → M := fun y => if hy : y ∈ Φ '' W then hy.choose else base.matchOn.inv.choose y
  have hleft : LeftInvOn Ψ Φ W := by
    intro x hx
    have hy : Φ x ∈ Φ '' W := mem_image_of_mem Φ hx
    simp only [Ψ, dite_eq_left hy]
    exact hinj hy.choose_spec.1 hx hy.choose_spec.2
  refine ⟨W, Φ, a, b, ?_, ?_⟩
  · refine ⟨isOpen_iUnion (fun C => C.matchOn.isOpen), ?_, ?_, ?_, ?_, hinj, ?_, ?_,
      ⟨Ψ, ?_, hleft⟩, ?_, ?_, hlocal Φ a b heq⟩
    · let : Nonempty (N4Candidate S) := ⟨base⟩
      apply IsConnected.iUnion_of_reflTransGen (fun C => C.matchOn.isConnected)
      intro C D
      exact Relation.ReflTransGen.single
        (S.c₁.isConnected_E.nonempty.mono (subset_inter C.matchOn.cap_sub D.matchOn.cap_sub))
    · exact fun x hx => (get x).matchOn.sub (hget hx)
    · exact base.matchOn.cap_sub.trans (hsub base)
    · refine ⟨?_, ?_, ?_⟩
      · apply contMDiffOn_of_locally_contMDiffOn
        intro x hx
        let C := get x
        exact ⟨C.W, C.matchOn.isOpen, hget hx,
          (C.matchOn.smooth.1.congr (fun y hy => (heq C y hy).1)).mono inter_subset_right⟩
      · apply contMDiffOn_of_locally_contMDiffOn
        intro x hx
        let C := get x
        exact ⟨C.W, C.matchOn.isOpen, hget hx,
          (C.matchOn.smooth.2.1.congr (fun y hy => (heq C y hy).2.1)).mono inter_subset_right⟩
      · apply contMDiffOn_of_locally_contMDiffOn
        intro x hx
        let C := get x
        exact ⟨C.W, C.matchOn.isOpen, hget hx,
          (C.matchOn.smooth.2.2.congr (fun y hy => (heq C y hy).2.2)).mono inter_subset_right⟩
    · rw [himage_union]
      exact iUnion_subset (fun C => C.matchOn.image)
    · rw [himage_union]
      exact isOpen_iUnion (fun C => C.matchOn.isOpen_image)
    · apply contMDiffOn_of_locally_contMDiffOn
      rintro y ⟨x, hx, rfl⟩
      let C := get x
      obtain ⟨ΨC, hs, hleftC⟩ := C.matchOn.inv
      have hcongr : EqOn Ψ ΨC (C.map '' C.W) := by
        rintro y ⟨z, hz, rfl⟩
        rw [← (heq C z hz).1, hleft (hsub C hz), (heq C z hz).1, hleftC hz]
      refine ⟨C.map '' C.W, C.matchOn.isOpen_image, ?_, (hs.congr hcongr).mono inter_subset_right⟩
      exact ⟨x, hget hx, (heq C x (hget hx)).1.symm⟩
    · exact fun x hx => (get x).matchOn.pos x (hget hx)
    · exact fun x hx => (get x).matchOn.on_cap x hx
  · intro W' Φ' a' b' hm
    exact hsub ⟨W', Φ', a', b', hm⟩

end LocalCalderon.Global
