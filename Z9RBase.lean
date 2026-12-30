import Z8FTails
import Mathlib.Analysis.Convex.Deriv

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.Z9R
open ND Dimension
set_option maxHeartbeats 1100000
variable {n : ℕ} {f : Space n → ℝ} {x y a b c t : ℝ} {R : ℝ → ℝ}


/-- A single reference measure accounts for the possible atom at the peak. -/
def base : Measure ℝ := volume + Measure.dirac 0

instance : SigmaFinite base := by unfold base; infer_instance

def original (f : Space n → ℝ) := (sampling f).map (information f)

def D (R : ℝ → ℝ) (x : ℝ) := -derivWithin (-R) (Ioi x) x

def shape (R : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  Real.exp (-x) * ((n:ℝ)*R x^(n-1)) * D R x

def weight (f : Space n → ℝ) (R : ℝ → ℝ) (x : ℝ) :=
  if 0 < x then shape R n x else if x = 0 then (original f).real {0} else 0

structure Profile (f : Space n → ℝ) (R : ℝ → ℝ) : Prop where
  concave : ConcaveOn ℝ (Ioi (0:ℝ)) R
  positive : ∀ x : ℝ, 0 < x → 0 < R x
  identity : ∀ x : ℝ, 0 < x → Z8F.rho f x = Real.exp (-x)*(R x)^n

theorem profile (hn : 0 < n) (hf : Law 0 f) : ∃ R, Profile f R := by
  obtain ⟨R,h₁,h₂,h₃⟩ := Z8F.rho_arc hn hf
  exact ⟨R,h₁,h₂,h₃⟩

end Planar.Z9R
