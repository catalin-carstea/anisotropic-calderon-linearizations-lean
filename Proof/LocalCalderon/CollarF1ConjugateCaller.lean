module

public import Proof.LocalCalderon.CollarF1ConjugateClosure

public section
namespace LocalCalderon.Thm21.Geom.Energy

theorem weak_product_energy_of_principal {n : ℕ} (h : PrincipalProductEnergy n) :
    Trace.WeakProductEnergy n :=
  weak_product_energy_of_smooth (smooth_product_energy_of_principal h)

end LocalCalderon.Thm21.Geom.Energy
