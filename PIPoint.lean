import PIIntegrable
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PI
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}

def adjust (s u v : ℝ) (K : Profile₂) (U : Dual 2 → ℝ) (x : Space 2)
    (V : Dual 2 → Space 2 → ℝ) (l : ℝ) (p : Dual 2) (q : Space 2) :=
  (V p q + (-leanAt s u v 0)*U p) + l*height K x p

def candidate (s u v : ℝ) (U : Dual 2 → ℝ) (b : Dual 2 → Space 2 → ℝ)
    (p : Dual 2) (q : Space 2) := leanAt s u v 0*U p + b p q

def bias (s : ℝ) (K : Profile₂) (V : Dual 2 → Space 2 → ℝ) (r : ℝ) :=
  -((1+2*s)*r+PE.variation K V)/2

theorem adjust_candidate (s u v : ℝ) (K : Profile₂) (U : Dual 2 → ℝ) (x : Space 2)
    (b : Dual 2 → Space 2 → ℝ) :
    adjust s u v K U x (candidate s u v U b) 0=b := by
  funext p q
  unfold adjust candidate
  ring

theorem pointwise (h : Roots 2 s u v) (hk : PR.Solid X) (hz : z∈interior X)
    (hy : 0<y) (U : Dual 2 → ℝ) (V : Dual 2 → Space 2 → ℝ)
    (l r : ℝ) (x ξ : Space 2) (ω : Dir 2) :
    let K := prof hk hz
    |signal s u v K U (ω,y) - fit s K x (adjust s u v K U x V l) r ξ (ω,y)| =
      T s y * PE.integrand hk hz s u v y U V l r x ξ ω := by
  intro K
  let p := normal K ω
  have hw := split_weight h hy (le_refl (0:ℝ))
  rw [add_zero] at hw
  have he : signal s u v K U (ω,y) - fit s K x (adjust s u v K U x V l) r ξ (ω,y) =
      T s y*((K.r ω)^2*((2*OD.weight s u v 0 y-1)*U p-
        ((l+r/T s y)*supVal K.body p+V p (K.r ω • ω.1)+
          p ((T s y)⁻¹ • ξ-(l+r/T s y) • x)))) := by
    simp only [signal,fit,slope,PE.traceAt,PG.density,adjust,height_eq,hw,p,map_sub,
      map_smul,smul_eq_mul]
    field_simp [(T_pos s hy).ne']
    ring
  rw [he,abs_mul,abs_of_pos (T_pos s hy),abs_mul,abs_of_nonneg (sq_nonneg _)]
  simp only [PE.integrand,nu,dif_pos (show PR.Solid X ∧ z∈interior X from ⟨hk,hz⟩)]
  rfl

end Planar.PI
