import PRatePoint
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PRate
open Dimension NP NJ Ref
variable {s c t : ℝ} {B L : ℝ → ℝ} {l : JD.Test PI.Z}

attribute [local instance] LB.unit_prob

theorem cost_int (hs : 0<1+2*s) (t x : ℝ) :
    Integrable (fun y => |1-t*2*x*LB.Z s y|) (LB.ν s) := by
  letI := LB.ν_prob hs
  exact ((integrable_const (μ:=LB.ν s) (1:ℝ)).sub
    ((LB.Z_int hs).const_mul (t*2*x))).abs

theorem cost_continuous (hs : 0<1+2*s) (t : ℝ) : Continuous (cost s t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh : Tendsto (fun y : ℝ => |t*2*(y-x)|) (𝓝 x) (𝓝 0) := by
    have h : Continuous (fun y : ℝ => |t*2*(y-x)|) := by fun_prop
    simpa only [sub_self,mul_zero,abs_zero] using h.tendsto x
  apply squeeze_zero (fun _ => dist_nonneg) _ hh
  intro y
  unfold cost
  rw [dist_eq_norm,←integral_sub (cost_int hs t y) (cost_int hs t x)]
  have he : (∫ z, |t*2*(y-x)| * LB.Z s z ∂LB.ν s)=|t*2*(y-x)| := by
    rw [integral_const_mul,LB.Z_mass hs,mul_one]
  refine le_trans (norm_integral_le_of_norm_le ((LB.Z_int hs).const_mul |t*2*(y-x)|) ?_) he.le
  filter_upwards [LB.Z_pos hs] with z hz
  rw [Real.norm_eq_abs]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show 1-t*2*y*LB.Z s z-(1-t*2*x*LB.Z s z)= -(t*2*(y-x))*LB.Z s z by ring,
    abs_mul,abs_neg,abs_of_pos hz]

theorem tilted (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L)
    (hc : c∈Ioo (-1:ℝ) 1) :
    ∃ t>0, (∀ (l : JD.Test PI.Z) (ω : Dir 2) (x : ℝ),
      -PK.α s l ω+c ≤ cost s t x -t*2*x*((1+2*s)/2*PK.moment s l ω)+c) ∧
      (∫ x, cost s t x ∂LB.unit) = L (-c)-c+t*c := by
  have hs' : 0<1+2*s := by simpa using hs
  letI := LB.ν_prob hs'
  obtain ⟨D,hD⟩ := hq.2
  have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.2,by linarith only [hc.1]⟩
  obtain ⟨t,ht,he⟩ := quantile hD hc'
  refine ⟨t,ht,?_,?_⟩
  · intro l ω x
    have h := (abs_le.mp (bound hs l ω (t*2*x))).1
    unfold cost
    linarith only [h]
  have hi : Integrable (fun z => |1-t*LB.W s z|) (LB.unit.prod (LB.ν s)) :=
    ((integrable_const (1:ℝ)).sub ((LB.W_int hs').const_mul t)).abs
  rw [integral_prod _ hi] at he
  have he' : (fun x => ∫ y, |1-t*LB.W s (x,y)| ∂LB.ν s)=cost s t := by
    funext x
    unfold cost
    apply integral_congr_ae
    filter_upwards with y
    rw [LB.W]
    congr 2
    ring
  rw [he'] at he
  linarith only [he]

end Planar.PRate