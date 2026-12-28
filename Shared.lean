import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

noncomputable section
open MeasureTheory
namespace Planar

def rho (q : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioo (0:ℝ) 1, (q * t ^ (q-1)) * f t

def piM (q : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioo (0:ℝ) 1, ((q+1)*t^q) * f t

def hinge (x t : ℝ) : ℝ := max (1-x/t) 0

def xi (q : ℝ) : ℝ := if q = 1 then Real.exp (-1) else q ^ (1/(1-q))

def sharpC (q : ℝ) : ℝ := (q / xi q) ^ 2

end Planar
