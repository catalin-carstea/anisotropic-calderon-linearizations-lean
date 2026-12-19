module

public import Proof.LocalCalderon.GlobalL1InteriorDual
import Proof.LocalCalderon.GlobalL1PointOrder

public section

namespace LocalCalderon.Global

/-- Interior part of Lemma L1. The finite jet annihilator of the smooth Dirichlet
responses vanishes by local transposition, unique continuation, and the point-order argument. -/
theorem interior_jet_evaluation {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] : InteriorJetEvaluation n M :=
  interior_jet_evaluation_of_annihilator interiorJetAnnihilatorTrivial_main

end LocalCalderon.Global
