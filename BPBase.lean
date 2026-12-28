import CXArc

/-! The unnormalized boundary profiles and the moments of the unlifted law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

def moment (n : ℕ) (F : ℝ → ℝ) (k : ℕ) :=
  ∫ y in Ioi (0:ℝ), Real.exp (-y) * (F y)^n * y^k

def avg (n : ℕ) (F : ℝ → ℝ) := moment n F 1 / moment n F 0 - 1

def var (n : ℕ) (F : ℝ → ℝ) := moment n F 2 / moment n F 0 - (avg n F + 1)^2 - 1

def low (s a y : ℝ) := min (T s y) a

def high (s c y : ℝ) := T s y + c

end Planar.BP

