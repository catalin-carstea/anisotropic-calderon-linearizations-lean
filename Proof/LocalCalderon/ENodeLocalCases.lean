module

public import Proof.LocalCalderon.ENodeGlueAssembly
import Proof.LocalCalderon.CollarD5Spheres
import Proof.LocalCalderon.CollarF2b
import Proof.LocalCalderon.ENodeE1Final
import Proof.LocalCalderon.ENodeE2CodexFinal
import Proof.LocalCalderon.ENodeE3Moments
import Proof.LocalCalderon.ENodeE3MomentsI
import Proof.LocalCalderon.ENodeE5
import Proof.LocalCalderon.ENodeE6II
import Proof.LocalCalderon.ENodeE6III
import Proof.LocalCalderon.ENodeE7Final
import Proof.LocalCalderon.ENodeGlueUnionTube
import Proof.LocalCalderon.ENodeGlueOneValue

/-! The three local cases with the integrated analytic nodes supplied.
Only the setup and annulus estimates remain. -/

public section
namespace LocalCalderon.Thm21.Geom
open LocalCalderon.Thm21
variable {n : ℕ}

theorem local_caseI_of_continuation (hSetup : SetupIStmt n)
    (hF2 : PropTraceUniformStmt n) : Thm21I n :=
  thm21I_of_nodes hSetup prop_spheres e12_errors E2Codex.lemma_inner one_value_rep
    intermediate_bound moments_i hF2 (E5.lemma_tests n) E7.contact

theorem local_caseII_of_continuation (hSetup : SetupIIStmt n)
    (hF2 : PropTraceFixedStmt n) : Thm21II n :=
  thm21II_of_nodes hSetup prop_spheres union_tube e12_errors E2Codex.lemma_inner one_value_rep
    intermediate_bound moments_ii hF2 (E5.lemma_tests n) linearized_ii

theorem local_caseIII_of_continuation (hSetup : SetupIIIStmt n)
    (hF2 : PropTraceFixedStmt n) : Thm21III n :=
  thm21III_of_nodes hSetup prop_spheres union_tube e12_errors E2Codex.lemma_inner one_value_rep
    intermediate_bound mass moments_iii hF2 (E5.lemma_tests n) linearized_iii

end LocalCalderon.Thm21.Geom
