module

public import Proof.LocalCalderon.ENodeSetupI

public section

namespace LocalCalderon.Thm21.Geom

variable {n : ℕ}

/-- Case I from the physical C8 cone rate and the ordered weak product
energy estimate. -/
theorem local_caseI_of_cone_rate_and_weak_product_energy
    (hCone : CaseIPhysicalConeRate n) (hEnergy : Trace.WeakProductEnergy n) : Thm21I n :=
  local_caseI_of_weak_preparation (setupI_weak_of_cone_rate hCone) hEnergy

/-- The exact Case I caller with only the ordered weak product energy input. -/
theorem local_caseI_of_weak_product_energy (hEnergy : Trace.WeakProductEnergy n) : Thm21I n :=
  local_caseI_of_weak_preparation setupI_weak hEnergy

#print axioms local_caseI_of_weak_product_energy

#print axioms local_caseI_of_cone_rate_and_weak_product_energy

end LocalCalderon.Thm21.Geom
