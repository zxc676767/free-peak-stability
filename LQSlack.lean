import LQShrink

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise NNReal
namespace Planar.LQ
open Dimension

variable {n : ℕ} {r R t s u v a b c D ε ρ : ℝ}
  {A C : Set (Space n)} {x y z w : Space n} {X F : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0}

abbrev oneA (A : Set (Space n)) := A.indicator (fun _ => (1:ℝ))

def slack (A : Set (Space n)) (F : Space n → Space n) (w : Space n)
    (ρ t : ℝ) (x : Space n) := ‖F x-w‖ - infDist x A + t*ρ*oneA A x

theorem one_bounds (A : Set (Space n)) (x : Space n) :
    0 ≤ oneA A x ∧ oneA A x ≤ 1 := by simp only [oneA,indicator];split <;> norm_num

theorem slack_nn (ht : 0<t) (hr : 0<ρ) (hh : infDist x A ≤ ‖F x-w‖) :
    0 ≤ slack A F w ρ t x :=
  add_nonneg (sub_nonneg.mpr hh) (mul_nonneg (mul_pos ht hr).le (one_bounds _ _).1)

theorem slack_le (ht : 0<t) (hr : 0<ρ) :
    slack A F w ρ t x ≤ ‖F x-w‖+t*ρ :=
  add_le_add (sub_le_self _ infDist_nonneg)
    (mul_le_of_le_one_right (mul_pos ht hr).le (one_bounds _ _).2)

theorem cont_int (S : Base n) {G : Space n → ℝ} (h : Continuous G) :
    Integrable G (μ S) := uniform_int (h.continuousOn.integrableOn_compact S.cp)

theorem slack_int (S : Base n) (ha : IsCompact A) (hf : Continuous F)
    (w : Space n) (ρ t : ℝ) (g : Space n → Space n) (hg : Continuous g) :
    Integrable (fun x => slack A F w ρ t (g x)) (μ S) := by
  have hh : Integrable (fun x => oneA A (g x)) (μ S) :=
    (integrable_const (1:ℝ)).indicator (ha.measurableSet.preimage hg.measurable)
  exact ((cont_int S ((hf.comp hg).sub continuous_const).norm).sub
    (cont_int S ((continuous_infDist_pt A).comp hg))).add (hh.const_mul _)

theorem slope_shrink (ht : 0<t) (F : Space n → Space n) (x : Space n) :
    t*slopeN F shrink 0 t x = ‖F (shrink t x)-F x‖ := by
  have h : shrink 0 x=x := by simp [shrink]
  rw [slopeN,slope_def_module,h,sub_zero,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr ht.le),mul_inv_cancel_left₀ ht.ne']

theorem slack_step (ha : IsCompact A) (ca : Convex ℝ A)
    (hr : 0<ρ) (hB : closedBall (0:Space n) ρ ⊆ A)
    (ht : 0<t) (ht' : t≤1/2) (F : Space n → Space n) (w x : Space n) :
    t*ρ*(1-oneA A x) ≤ t*slopeN F shrink 0 t x +
      (slack A F w ρ t (shrink t x)-slack A F w ρ t x) := by
  have hh := norm_sub_norm_le (F x-w) (F (shrink t x)-w)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (F x) (F (shrink t x))] at hh
  rw [slope_shrink ht,slack,slack]
  by_cases hx : shrink t x ∈ A
  · have hx' : oneA A (shrink t x)=1 := indicator_of_mem hx _
    rw [hx',infDist_zero_of_mem hx]
    linarith only [hh,infDist_nonneg (x:=x) (s:=A)]
  have h := radial ha ca hr hB (show 0<1-t by linarith)
    (show 1-t<1 by linarith) (x:=x) hx
  rw [sub_sub_cancel] at h
  rw [show oneA A (shrink t x)=0 from indicator_of_not_mem hx _]
  change t*ρ ≤ infDist x A-infDist (shrink t x) A at h
  linarith only [h,hh]

end Planar.LQ
