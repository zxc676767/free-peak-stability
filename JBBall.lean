import JDBase
import PRSolid

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JB
open QP
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ} {x y : Vec n} {t u : ℝ}
open JD Metric
variable {P : Measure SeqR} {T : SeqR →L[ℝ] Vec n} {a b r : ℝ}

def slice (ν : Measure (Vec n)) (x : Vec n) :=
  {t : ℝ | ∀ᶠ r in 𝓝[>] (0:ℝ), Real.exp t ≤ avg ν x r}

theorem ball [IsProbabilityMeasure P] (h : PL.LC P) (T : SeqR →L[ℝ] Vec n)
    (x y : Vec n) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (r : ℝ) :
    (P.map T).real (closedBall x r)^a * (P.map T).real (closedBall y r)^b ≤
      (P.map T).real (closedBall (a • x+b • y) r) := by
  simp only [map_measureReal_apply T.continuous.measurable measurableSet_closedBall]
  refine h.measurable (T.continuous.measurable measurableSet_closedBall)
    (T.continuous.measurable measurableSet_closedBall) ha hb hab ?_
  intro u hu v hv
  have hx : T u - x ∈ closedBall (0:Vec n) r := by
    simpa only [mem_closedBall,dist_zero_right,← dist_eq_norm] using
      (show T u ∈ closedBall x r from hu)
  have hy : T v - y ∈ closedBall (0:Vec n) r := by
    simpa only [mem_closedBall,dist_zero_right,← dist_eq_norm] using
      (show T v ∈ closedBall y r from hv)
  have he := convex_closedBall (0:Vec n) r hx hy ha.le hb.le hab
  rw [mem_closedBall,dist_zero_right,smul_sub,smul_sub,sub_add_sub_comm] at he
  change T (a • u+b • v) ∈ closedBall _ r
  rw [mem_closedBall,dist_eq_norm,map_add,map_smul,map_smul]
  exact he

theorem ball_vol (x : Vec n) (hr : 0 < r) : 0 < volume.real (closedBall x r) :=
  ENNReal.toReal_pos ((isOpen_ball.measure_pos volume
    ⟨x,mem_ball_self hr⟩).trans_le (measure_mono ball_subset_closedBall)).ne'
    measure_closedBall_lt_top.ne

theorem combine [IsProbabilityMeasure P] (h : PL.LC P)
    (hx : t ∈ slice (P.map T) x) (hy : u ∈ slice (P.map T) y)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    a*t+b*u ∈ slice (P.map T) (a • x+b • y) := by
  filter_upwards [hx,hy,self_mem_nhdsWithin] with r h₁ h₂ hr
  have hr' : 0 < r := hr
  have hc (z : Vec n) : volume.real (closedBall z r) = volume.real (closedBall x r) := by
    rw [Measure.real,Measure.real,Measure.addHaar_closedBall _ _ hr'.le,
      Measure.addHaar_closedBall _ _ hr'.le]
  have hv := ball_vol x hr'
  rw [avg,le_div_iff₀ hv] at h₁
  rw [avg,hc y,le_div_iff₀ hv] at h₂
  rw [avg,hc _,le_div_iff₀ hv]
  have ht := mul_le_mul (Real.rpow_le_rpow (by positivity) h₁ ha.le)
    (Real.rpow_le_rpow (by positivity) h₂ hb.le) (by positivity) (by positivity)
  rw [Real.mul_rpow (Real.exp_pos _).le hv.le, Real.mul_rpow (Real.exp_pos _).le hv.le,
    mul_mul_mul_comm,← Real.rpow_add hv,hab,Real.rpow_one,
    ← Real.exp_mul,← Real.exp_mul,← Real.exp_add,mul_comm t,mul_comm u] at ht
  exact ht.trans (ball h T x y ha hb hab r)

end Planar.JB
