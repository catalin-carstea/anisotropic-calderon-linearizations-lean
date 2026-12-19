module

public import Proof.LocalCalderon.ENodeSetupII

public section

namespace LocalCalderon.Thm21.Geom

/-- Case II on the original chart, conditional on the weak product energy estimate. -/
theorem local_caseII_of_weak_product_energy {n : ℕ} (hEnergy : Trace.WeakProductEnergy n) :
    Thm21II n :=
  local_caseII_of_weak_preparation setupII_root hEnergy

end LocalCalderon.Thm21.Geom
