import JSEnergy

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


def sumMom (n : ℕ) (F : ℝ → ℝ) := moment n F 0 + moment n F 2

theorem weight_nn (n : ℕ) (F G : ℝ → ℝ) : 0 ≤ weight n F G :=
  integral_nonneg fun x => mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (sq_nonneg x))

theorem weight_triangle (hs : 0<1+(n:ℝ)*s) {H : ℝ → ℝ}
    (hF : Arc s F) (hG : Arc s G) (hH : Arc s H) :
    weight n F H ≤ weight n F G + weight n G H := by
  unfold weight
  rw [← integral_add (weight_int hs hF hG) (weight_int hs hG hH)]
  refine integral_mono (weight_int hs hF hH)
    ((weight_int hs hF hG).add (weight_int hs hG hH)) ?_
  intro x
  dsimp only
  rw [← add_mul,show diff n F H x=diff n F G x+diff n G H x by unfold diff;ring]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)

theorem weight_order (hs : 0<1+(n:ℝ)*s) (hF : Arc s F) (hG : Arc s G)
    (ho : ∀ x>0, F x ≤ G x) : weight n F G = sumMom n G - sumMom n F := by
  have hm := diff_zero hs hF hG
  have hv := diff_mom hs hF hG le_rfl
  have he : sumMom n G-sumMom n F = moment n G 0-moment n F 0+(moment n G 2-moment n F 2) :=
    by unfold sumMom;ring
  rw [he,← hm.2,← hv.2,← integral_add hm.1 hv.1,weight]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hp : 0≤diff n F G x := mul_nonneg (Real.exp_pos _).le
    (sub_nonneg.mpr (pow_le_pow_left₀ (hF.pos x hx).le (ho x hx) n))
  dsimp only
  rw [abs_of_nonneg hp,mul_add,mul_one]

theorem weight_nested (hs : 0<1+(n:ℝ)*s) (hF : Arc s F) (hG : Arc s G)
    (ho : (∀ x>0, F x ≤ G x) ∨ (∀ x>0, G x ≤ F x)) :
    weight n F G = |sumMom n F - sumMom n G| := by
  have aux {F G : ℝ → ℝ} (hF : Arc s F) (hG : Arc s G) (ho : ∀ x>0, F x ≤ G x) :
      weight n F G = |sumMom n F-sumMom n G| := by
    rw [abs_sub_comm,← weight_order hs hF hG ho,abs_of_nonneg (weight_nn _ _ _)]
  rcases ho with h|h
  · exact aux hF hG h
  rw [abs_sub_comm,← aux hG hF h]
  unfold weight
  simp_rw [diff,abs_mul,abs_sub_comm (G _ ^ n)]

theorem sumMom_scale (n : ℕ) (k : ℝ) (F : ℝ → ℝ) :
    sumMom n (fun x => k*F x) = k^n*sumMom n F := by
  rw [sumMom,moment_scale,moment_scale,← mul_add]
  rfl

end Planar.JS
