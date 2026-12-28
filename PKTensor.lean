import PKCone
import PIBase
import JDTensor
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PK
open JD Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD PI
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}

variable {f g : Dir 2 → ℝ} {l₀ : JD.Test Z}

def α (s : ℝ) (l₀ : JD.Test Z) := JD.Product.alpha l₀ (LB.ν s)
def moment (s : ℝ) (l₀ : JD.Test Z) := JD.Product.G l₀ (LB.ν s) (T s)
def pivot (s : ℝ) (K : Profile₂) (x : Space 2) (l₀ : JD.Test Z) :=
  (∫ ω, α s l₀ ω * PG.density K (height K x) ω ∂σ 2)/2

theorem product_pair (hs : 0<1+((2:ℕ):ℝ)*s) (l₀ : JD.Test Z)
    (hf : Integrable f (σ 2)) {q : ℝ → ℝ} (hq : Integrable q (LB.ν s)) :
    pair (PI.μ s) l₀ (fun t => q t.2*f t.1) =
      ∫ ω, JD.Product.G l₀ (LB.ν s) q ω*f ω ∂σ 2 := by
  letI := LB.ν_prob (s:=s) (by push_cast at hs;exact hs)
  have hi : Integrable (fun t : Z => q t.2*f t.1) (PI.μ s) :=
    (hf.mul_prod hq).congr (Eventually.of_forall fun _ => mul_comm _ _)
  rw [pair,PI.μ,integral_prod _ (test_int l₀ hi)]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [JD.Product.G,←mul_assoc,integral_mul_const]

theorem base_pair (hs : 0<1+((2:ℕ):ℝ)*s) (l₀ : JD.Test Z) (hf : Integrable f (σ 2)) :
    pair (PI.μ s) l₀ (fun t => f t.1) = ∫ ω, α s l₀ ω*f ω ∂σ 2 := by
  letI := LB.ν_prob (s:=s) (by push_cast at hs;exact hs)
  simpa only [one_mul,JD.Product.G,mul_one,α,JD.Product.alpha] using
    product_pair hs l₀ hf (integrable_const (1:ℝ))
end Planar.PK
