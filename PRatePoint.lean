import PRateQuantile
import LDQuantile
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PRate
open Dimension NP NJ Ref
variable {s c t : ℝ} {B L : ℝ → ℝ} {l : JD.Test PI.Z}


def cost (s t x : ℝ) := ∫ y, |1-t*2*x*LB.Z s y| ∂LB.ν s

theorem bound (hs : 0<1+((2:ℕ):ℝ)*s) (l : JD.Test PI.Z) (ω : Dir 2) (t : ℝ) :
    |PK.α s l ω-t*((1+2*s)/2*PK.moment s l ω)|≤
      ∫ y, |1-t*LB.Z s y| ∂LB.ν s := by
  norm_num at hs
  letI := LB.ν_prob hs
  have hm : Measurable (fun y : ℝ => l.f (ω,y)) :=
    l.meas.comp (measurable_const.prodMk measurable_id)
  have hb (y : ℝ) : ‖l.f (ω,y)‖≤1 := by simpa only [Real.norm_eq_abs] using l.bd _
  have hi : Integrable (fun y => l.f (ω,y)) (LB.ν s) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  have hj : Integrable (fun y => l.f (ω,y)*T s y) (LB.ν s) :=
    (LB.T_int hs).bdd_mul hm.aestronglyMeasurable ⟨1,hb⟩
  let a := t*((1+2*s)/2)
  have he : PK.α s l ω-t*((1+2*s)/2*PK.moment s l ω)=
      ∫ y, l.f (ω,y)*(1-t*LB.Z s y) ∂LB.ν s := by
    rw [PK.α,JD.Product.alpha,PK.moment,JD.Product.G,←mul_assoc t,←integral_const_mul,
      ←integral_sub hi (hj.const_mul a)]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [a,LB.Z]
    ring
  rw [he,←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le
    ((integrable_const (μ:=LB.ν s) (1:ℝ)).sub ((LB.Z_int hs).const_mul t)).abs
  filter_upwards with y
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb y)).trans_eq (Real.norm_eq_abs _)

theorem two_signs (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L)
    (hc : c∈Ioo (-1:ℝ) 1) :
    ∃ t>0, ∀ (l : JD.Test PI.Z) (ω : Dir 2),
      (PK.α s l ω-c ≤ B c+t*((1+2*s)/2*PK.moment s l ω-c)) ∧
      (-PK.α s l ω-c ≤ B c+t*(-((1+2*s)/2*PK.moment s l ω)-c)) := by
  have hs' : 0<1+2*s := by simpa using hs
  letI := LB.ν_prob hs'
  obtain ⟨D,hD⟩ := hq.1
  obtain ⟨t,ht,he⟩ := quantile hD hc
  refine ⟨t,ht,fun l ω => ?_⟩
  have hh := bound hs l ω t
  rw [he] at hh
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  constructor <;> linarith only [h₁,h₂]

end Planar.PRate