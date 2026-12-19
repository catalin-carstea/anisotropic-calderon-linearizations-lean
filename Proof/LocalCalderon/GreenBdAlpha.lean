module
public import Proof.LocalCalderon.Thm21Defs
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21

/-- `α = 1` for `n ≥ 3`, `α = 1/2` for `n = 2` (TeX 664). -/
def alpha (n : ℕ) : ℝ := if 3 ≤ n then 1 else 1 / 2

namespace GB

theorem alpha_of_three_le {n : ℕ} (hn : 3 ≤ n) : alpha n = 1 := by
  simp [alpha, hn]

theorem alpha_two : alpha 2 = 1 / 2 := by
  norm_num [alpha]

theorem alpha_exponent_two : 2 * alpha 2 - (2 : ℝ) = -1 := by
  norm_num [alpha]

theorem alpha_exponent_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    2 * alpha n - (n : ℝ) = 2 - n := by
  simp [alpha, hn]

end GB
end LocalCalderon.Thm21
