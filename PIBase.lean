import PEBest
import PGMean
import LDProb
import OPBlend
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PI
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}

abbrev Z := Dir 2 × ℝ
def μ (s : ℝ) := (σ 2).prod (LB.ν s)

/-- The area factor is included in the fields to allow duality on the
unweighted sphere times the reference height law. -/
def slope (K : Profile₂) (b : Dual 2 → Space 2 → ℝ) (ω : Dir 2) :=
  (K.r ω)^2 * PE.traceAt K b ω

def height (K : Profile₂) (x : Space 2) := supVal (center K.body x)

def signal (s u v : ℝ) (K : Profile₂) (U : Dual 2 → ℝ) (t : Z) :=
  shiftAt s u v 0 * PG.density K U t.1

def fit (s : ℝ) (K : Profile₂) (x : Space 2) (b : Dual 2 → Space 2 → ℝ)
    (r : ℝ) (ξ : Space 2) (t : Z) :=
  r * PG.density K (height K x) t.1 + PG.density K (fun p => p ξ) t.1 +
    T s t.2 * slope K b t.1

def Admissible (s : ℝ) (K : Profile₂) (x : Space 2) (b : Dual 2 → Space 2 → ℝ) (r : ℝ) : Prop :=
  PE.Sweep (fun _ => b) b ∧
  (∀ p : Dual 2, p x=supVal K.body p → 0≤b p x) ∧
  (∫ ω, slope K b ω ∂σ 2)= -(1+2*s)*r

theorem height_eq (K : Profile₂) (x : Space 2) (p : Dual 2) :
    height K x p = supVal K.body p - p x := OP.center_sup (OD.solid K) x p

theorem height_center (hk : PR.Solid X) (hz : z∈interior X) (x : Space 2) :
    height (prof hk hz) x = supVal (center X (z+x)) := by
  have hh : center (prof hk hz).body x = center X (z+x) := by
    change center (center X z) x = _
    ext y
    change z+(x+y)∈X ↔ z+x+y∈X
    rw [add_assoc]
  rw [height,hh]

theorem finite (hs : 0<1+((2:ℕ):ℝ)*s) : IsFiniteMeasure (μ s) := by
  letI := LB.ν_prob (s:=s) (by push_cast at hs;exact hs)
  unfold μ
  infer_instance

end Planar.PI
