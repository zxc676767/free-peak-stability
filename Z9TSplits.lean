import Z9TFour
import Z9GResult
import Z9UResult
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9T
open ND Dimension JA
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t a b p q w : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1

variable {X W : ℝ → ℝ}


/-- The six ordinary quantile estimates are consequences of the law.
Only the mass and mixed-moment identities involving Z remain as inputs. -/
theorem splits {m : ℝ} {Z : ℝ → ℝ} (hn : 2 ≤ n) (hf : Law 0 f)
    (hv : 0 < BL.variance f) (hb : b = BL.variance f/n) (hw : w = 1/Real.sqrt n)
    (hmass : m = ⨆ p : I, Z p)
    (hsecond : ∀ p ∈ I, (Z p-C f w p)*C f w p ≤ p*(1-p)*(1-b)) :
    Z8E.Splits n (1-b) m (C f w) (G n) Z := by
  have hn' : 0 < n := by omega
  have h := four hn' hf hv hb hw (Z9U.contraction hn' hf)
  refine ⟨hmass,fun p _ => Z9G.upper hn' p,?_,h.upper,h.positive,h.concave,h.first,hsecond⟩
  by_cases he : n = 2
  · rw [if_pos he,he]
    exact Z9G.low2
  rw [if_neg he]
  exact Z9G.low3 (by omega)

end Planar.Z9T