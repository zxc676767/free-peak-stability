import FHBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FH
variable {a b t x y : ℝ}

open CX

theorem min_int (a : ℝ) : Integrable (fun x => min x a) noise :=
  noise_first.inf (integrable_const a)

theorem excess (ha : 0 ≤ a) : (∫ y, y - min y a ∂noise) = Real.exp (-a) := by
  rw [noise_int,integral_Ici_eq_integral_Ioi]
  have he : (fun y => Real.exp (-y)*(y-min y a)) =
      (Ioi a).indicator (fun y => Real.exp (-y)*(y-a)) := by
    funext y
    by_cases hy : y ∈ Ioi a
    · rw [indicator_of_mem hy,min_eq_right (mem_Ioi.mp hy).le]
    rw [indicator_of_not_mem hy,min_eq_left (not_lt.mp hy),sub_self,mul_zero]
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict_of_subset
    (Ioi_subset_Ioi ha)]
  obtain ⟨hi,hv⟩ := CX.tail_moment a
  rw [show (fun y : ℝ => Real.exp (-y)*(y-a)) = fun y => Real.exp (-y)*(y-a-1) +
        Real.exp (-y) by funext y;ring,integral_add hi (integrableOn_exp_neg_Ioi a),
    hv,zero_add,integral_exp_neg_Ioi]

theorem min_mean (ha : 0 ≤ a) : (∫ y, min y a ∂noise) = 1 - Real.exp (-a) := by
  have he := excess ha
  rw [integral_sub noise_first (min_int _),noise_mean] at he
  linarith only [he]

theorem const_diff (ha : 0 ≤ a) :
    (∫ y, |min y a - (1-Real.exp (-a))| ∂noise) =
      2*(Real.exp (-(1-Real.exp (-a))) - Real.exp (-a)) := by
  let b := 1-Real.exp (-a)
  have hba : b ≤ a := weight_le ha
  have hb : 0 ≤ b := weight_nn ha
  have hid : (fun y : ℝ => |min y a - b|) =
      fun y => min y a + b - 2*min y b := by
    funext y
    rcases le_total y b with hy|hy
    · rw [min_eq_left (hy.trans hba),min_eq_left hy,abs_of_nonpos (sub_nonpos.mpr hy)];ring
    rw [min_eq_right hy,abs_of_nonneg (sub_nonneg.mpr (le_min hy hba))]
    ring
  change (∫ y, |min y a - b| ∂noise) = _
  rw [hid]
  erw [integral_sub ((min_int a).add (integrable_const b)) ((min_int b).const_mul _),
    integral_add (min_int a) (integrable_const b),integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul,min_mean ha,min_mean hb]
  unfold b
  ring

theorem line_diff (ha : 0 ≤ a) :
    (∫ y, |min y a - (1-Real.exp (-a))*y| ∂noise) ≤ 2*Real.exp (-a) := by
  let b := Real.exp (-a)
  have hi := (min_int a).sub (noise_first.const_mul (1-b))
  calc
    _ ≤ (∫ y, b*y + (y-min y a) ∂noise) := by
      refine integral_mono_ae hi.abs ((noise_first.const_mul b).add (noise_first.sub
        (min_int a))) ?_
      filter_upwards [noise_nonneg] with y hy
      change |min y a-(1-b)*y| ≤ b*y+(y-min y a)
      have hp : 0 ≤ b*y := mul_nonneg (Real.exp_pos _).le hy
      rw [abs_le]
      constructor <;> linarith only [hp,min_le_left y a]
    _ = _ := by
      erw [integral_add (noise_first.const_mul b) (noise_first.sub (min_int a)),
        integral_const_mul,noise_mean,excess ha]
      unfold b
      ring

end Planar.FH

