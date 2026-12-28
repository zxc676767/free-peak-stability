import PIPoint
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PI
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}

def score (s u v : ℝ) (K : Profile₂) (U : Dual 2 → ℝ) (x : Space 2)
    (b : Dual 2 → Space 2 → ℝ) (r : ℝ) (ξ : Space 2) :=
  (1+2*s)/4 * ∫ t, |signal s u v K U t-fit s K x b r ξ t| ∂μ s

theorem l1_formula (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hk : PR.Solid X) (hz : z∈interior X) (hu : Continuous U) (V : Dual 2 → Space 2 → ℝ)
    (l r : ℝ) (x ξ : Space 2)
    (hb : Continuous (Function.uncurry (adjust s u v (prof hk hz) U x V l))) :
    let K := prof hk hz
    let b := adjust s u v K U x V l
    let L := fun y => ∫ ω, PE.integrand hk hz s u v y U V l r x ξ ω ∂σ 2
    PD.objective s L = score s u v K U x b r ξ := by
  intro K b L
  have hs' : 0<1+2*s := by push_cast at hs;exact hs
  letI := LB.ν_prob hs'
  have hi : Integrable (fun t => |signal s u v K U t-fit s K x b r ξ t|) ((σ 2).prod (LB.ν s)) :=
    ((signal_int hs K hu u v).sub (fit_int hs K x hb r ξ)).abs
  have he : (∫ t, |signal s u v K U t-fit s K x b r ξ t| ∂μ s) =
      (∫ y in Ioi (0:ℝ), PD.weighted s L y)/FG.J 1 s 0 := by
    rw [μ,integral_prod_symm _ hi,LB.ν_integral,← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
    have h₁ : (∫ ω, |signal s u v K U (ω,y)-fit s K x b r ξ (ω,y)| ∂σ 2) =
        T s y*L y := by
      unfold L
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall
        (pointwise h hk hz (show 0<y from hy) U V l r x ξ))
    rw [h₁]
    unfold LB.pdf PD.weighted
    ring
  have hj := FG.J_next (n:=1) (s:=s) (by norm_num; exact hs')
  norm_num at hj
  rw [score,he,PD.objective,hj]
  have hp := LB.J1_pos hs'
  field_simp
  ring

end Planar.PI
