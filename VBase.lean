import TSMode
import BPReference

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε : ℝ} {f : Space n → ℝ}

def flat (n : ℕ) (s c y : ℝ) :=
  Real.exp (-y) * (high s c y)^n / moment n (high s c) 0
def ref (n : ℕ) (s y : ℝ) := flat n s 0 y
def lift (f : Space n → ℝ) := CX.p (sampling f) (information f)
def tv (p q : ℝ → ℝ) := (∫ y in Ioi (0:ℝ), |p y - q y|)/2
def loss (n : ℕ) (s c : ℝ) := Center.mu n s - avg n (high s c)
def gap (n : ℕ) (s c : ℝ) := sigma2 n s - BP.var n (high s c)
def dist (n : ℕ) (s c : ℝ) := tv (flat n s c) (ref n s)
def peak (n : ℕ) (s : ℝ) := ref n s (TS.center n s)
def coeff (n : ℕ) (s : ℝ) :=
  ((Center.mu n s + 1)^2 - (sigma2 n s + 1)) / (((n:ℝ)+1)*moment n (T s) 0)
def errorV (s : ℝ) (f : Space n → ℝ) := sigma2 n s - BL.variance f

end Planar.V
