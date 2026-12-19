module

public import Proof.LocalCalderon.CollarF2FromOuter
public import Proof.LocalCalderon.ENodeGlueAssembly

public section

namespace LocalCalderon.Thm21.Geom.Trace

open LocalCalderon.Thm21

variable {n : ℕ}

/-- The existing case (iii) caller with the trace node reduced to the outer estimate. -/
theorem thm21III_of_outer (hSetup : SetupIIIStmt n) (hD5 : PropSpheresStmt n)
    (hUT : UnionTubeStmt n) (hE1 : ErrorsStmt n) (hE2 : InnerStmt n) (hOV : OneValueRepStmt n)
    (hF2b : IntermediateBoundStmt n) (hMa : MassStmt n) (hM : MomentsIIIStmt n)
    (hOuter : FixedOuterStmt n) (hE5 : TestsStmt n) (hE6 : LinIIIStmt n) : Thm21III n :=
  thm21III_of_nodes hSetup hD5 hUT hE1 hE2 hOV hF2b hMa hM
    (prop_trace_fixed_of_outer hOuter) hE5 hE6

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.thm21III_of_outer
