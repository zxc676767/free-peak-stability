import OKMaximum

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {e : ℝ}

def affine {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (a b : ℝ) :=
  ∫ t, |a+b*X t| ∂μ

theorem affine_cont {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hi : Integrable X μ) :
    Continuous (fun p : ℝ × ℝ => affine μ X p.1 p.2) := by
  have hint (a b : ℝ) : Integrable (fun t => |a+b*X t|) μ :=
    ((integrable_const _).add (hi.const_mul _)).abs
  have bound (a b c d : ℝ) :
      affine μ X a b - affine μ X c d ≤ |a-c| + |b-d| * ∫ t, |X t| ∂μ := by
    unfold affine
    rw [← integral_sub (hint a b) (hint c d)]
    have h : (∫ _ : Ω, |a-c| ∂μ) = |a-c| := by simp [Measure.real]
    rw [← h,← integral_const_mul,← integral_add (integrable_const _) (hi.abs.const_mul _)]
    apply integral_mono (show Integrable (fun t => |a+b*X t|-|c+d*X t|) μ from
      (hint a b).sub (hint c d)) ((integrable_const _).add (hi.abs.const_mul _))
    intro t
    refine (abs_sub_abs_le_abs_sub _ _).trans ?_
    simp only [Pi.add_apply]
    rw [show a+b*X t-(c+d*X t) = a-c+(b-d)*X t by ring,← abs_mul]
    exact abs_add_le _ _
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : ContinuousAt (fun q : ℝ×ℝ => |q.1-p.1| + |q.2-p.2| * ∫ t, |X t| ∂μ) p := by
    fun_prop
  have he := ht.tendsto
  simp only [sub_self,abs_zero,zero_mul,zero_add] at he
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) he
  rw [Real.dist_eq,abs_le]
  exact ⟨by simpa only [abs_sub_comm p.1,abs_sub_comm p.2,neg_sub] using
    neg_le_neg (bound p.1 p.2 q.1 q.2),bound ..⟩

theorem price_affine (hs : 0<1+2*s) (u a b d : ℝ) :
    price s u a b d = u*affine (ν s) (T s) a b + affine (ν s) (T s) (1-a) (-d) := by
  letI := ν_prob hs
  have hi : Integrable (fun y => |a+b*T s y|) (ν s) :=
    ((integrable_const _).add ((T_int hs).const_mul _)).abs
  have hj : Integrable (fun y => |1-a + -d*T s y|) (ν s) :=
    ((integrable_const _).add ((T_int hs).const_mul _)).abs
  rw [affine,affine,← integral_const_mul,← integral_add (hi.const_mul u) hj]
  unfold price cost
  congr 1
  ext t
  rw [show 1-(a+d*T s t) = 1-a + -d*T s t by ring]

def joint (s : ℝ) (z : ℝ × ℝ) := T s z.2*z.1

theorem joint_int (hs : 0<1+2*s) : Integrable (joint s) (LB.unit.prod (ν s)) := by
  have hr : Integrable (fun r : ℝ => r) LB.unit :=
    ((continuous_id' : Continuous fun r : ℝ => r).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  unfold joint
  simp_rw [mul_comm (T s _) _]
  exact hr.mul_prod (T_int hs)

theorem price₂_affine (hs : 0<1+2*s) (u b d e : ℝ) :
    price₂ s u b d e = affine (ν s) (T s) (1-u*b) (-d) +
      affine (LB.unit.prod (ν s)) (joint s) (-b) e := by
  letI := ν_prob hs
  have h₁ : Integrable (fun t => |1-u*b-d*T s t|) (ν s) :=
    ((integrable_const _).sub ((T_int hs).const_mul _)).abs
  have h₂ : Integrable (fun t => wall b e (T s t)) (ν s) :=
    (prod_int hs b e).integral_prod_right
  unfold price₂ cost₂
  rw [integral_add h₁ h₂]
  congr 1
  · unfold affine
    congr 1;ext t;rw [neg_mul,sub_eq_add_neg (1-u*b)]
  unfold wall
  rw [← integral_prod_symm _ (prod_int hs b e)]
  unfold affine joint
  congr 1;ext z;rw [sub_eq_neg_add]

end Planar.OK
