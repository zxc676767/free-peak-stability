import ONPath

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

open Polynomial
variable [Fintype ι] {m : ℕ} {D : ι → Space (m+2) →L[ℝ] ℝ}
  {U V : Set (Space (m+2))} {P : Polynomial ℝ}
def radius (m : ℕ) (P : Polynomial ℝ) (t : ℝ) := (P.eval t)^(1/((m+2:ℕ):ℝ))

def logSlope (m : ℕ) (P : Polynomial ℝ) (t : ℝ) := P.derivative.eval t/(((m+2:ℕ):ℝ)*P.eval t)

def curvature (m : ℕ) (P : Polynomial ℝ) (t : ℝ) :=
  (logSlope m P t)^2-P.derivative.derivative.eval t/(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*P.eval t)

theorem radius_diff (m : ℕ) (ht : 0<P.eval t) :
    HasDerivAt (radius m P) (radius m P t*logSlope m P t) t := by
  have hh := (P.hasDerivAt t).rpow_const (p:=1/((m+2:ℕ):ℝ)) (Or.inl ht.ne')
  rw [Real.rpow_sub_one ht.ne'] at hh
  convert hh using 1
  unfold radius logSlope
  field_simp
  ring

theorem slope_diff (m : ℕ) (ht : 0<P.eval t) :
    HasDerivAt (logSlope m P) (-((m+1:ℕ):ℝ)*curvature m P t-(logSlope m P t)^2) t := by
  have hh := P.derivative.hasDerivAt t |>.div
    ((P.hasDerivAt t).const_mul ((m+2:ℕ):ℝ)) (by dsimp;positivity)
  convert hh using 1
  unfold curvature logSlope
  push_cast
  field_simp
  ring

theorem radius_second (m : ℕ) (ht : 0<P.eval t) :
    HasDerivAt (deriv (radius m P)) (-((m+1:ℕ):ℝ)*radius m P t*curvature m P t) t := by
  have hu := (radius_diff m ht).mul (slope_diff m ht)
  have he : deriv (radius m P) =ᶠ[𝓝 t] (radius m P*logSlope m P) := by
    filter_upwards [(P.continuous.continuousAt (x:=t)).tendsto.eventually_const_lt ht] with u hu
    exact (radius_diff m hu).deriv
  convert hu.congr_of_eventuallyEq he using 1
  ring

end Planar.ON
