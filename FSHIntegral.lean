import FSHBase
import FSMin

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FSH
open BP Ref ND Dimension
variable {s l a b t x y : ℝ}

open CX

def line (s l y : ℝ) := base s l + slope s l*T s y
def bent (s l y : ℝ) := min (T s y) (T s l)
def error (s l : ℝ) := (∫ y, |bent s l y - line s l y| ∂noise)/2

theorem line_int (hs : 0 < 1+s) (l : ℝ) : Integrable (line s l) noise :=
  (integrable_const _).add ((FS.lin_int hs).const_mul _)

theorem bent_int (hs : 0 < 1+s) (l : ℝ) : Integrable (bent s l) noise := FS.min_int hs l

theorem balance (hs : 0 < 1+s) (hl : 0 ≤ l) :
    (∫ y, line s l y ∂noise) = ∫ y, bent s l y ∂noise := by
  unfold line bent
  rw [integral_add (integrable_const _) ((FS.lin_int hs).const_mul _),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,FS.lin_mean hs,FS.min_mean hs hl,base]
  ring

theorem absolute {p q : ℝ → ℝ} (hp : Integrable p noise) (hq : Integrable q noise)
    (he : (∫ y, p y ∂noise) = ∫ y, q y ∂noise) :
    (∫ y, |p y - q y| ∂noise)/2 = ∫ y, max (p y-q y) 0 ∂noise := by
  have h₀ (x y : ℝ) : max (x-y) 0 = (|x-y|+(x-y))/2 := by
    rcases le_total x y with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr h)];ring
    rw [max_eq_left (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h)];ring
  have hi : Integrable (fun y => p y-q y) noise := hp.sub hq
  simp_rw [h₀]
  rw [integral_div,integral_add hi.abs hi,integral_sub hp hq,he,sub_self,add_zero]

theorem negative (hs : 0 < 1+s) (hl : 0 ≤ l) :
    error s l = ∫ y, max (line s l y - bent s l y) 0 ∂noise := by
  rw [← absolute (line_int hs l) (bent_int hs l) (balance hs hl)]
  unfold error
  simp_rw [abs_sub_comm (line s l _) (bent s l _)]

theorem far_lt (hs : 0 < 1+s) (hl : 0 ≤ l) (hc : ¬(1+s)*l^2 ≤ 2) :
    error s l < Real.exp (-((1+s)*l))*l^2/2 := by
  rw [error,absolute (bent_int hs l) (line_int hs l) (balance hs hl).symm]
  have he : slope s l = 1-Real.exp (-((1+s)*l)) := if_neg hc
  have hb : base s l = 0 := by rw [base,he,sub_self,zero_div]
  have hi : Integrable (fun y => max (bent s l y - line s l y) 0) noise :=
    ((bent_int hs l).sub (line_int hs l)).sup (integrable_const 0)
  refine lt_of_le_of_lt (integral_mono_ae hi ((FS.lin_int hs).const_mul (Real.exp (-((1+s)*l)))) ?_) ?_
  · filter_upwards [noise_nonneg] with y hy
    have hp := (T_strict s).monotone hy
    rw [T_zero] at hp
    rw [line,hb,he,zero_add]
    exact max_le (by unfold bent;linarith only [min_le_left (T s y) (T s l)])
      (mul_nonneg (Real.exp_pos _).le hp)
  rw [integral_const_mul,FS.lin_mean hs,mul_one_div]
  rw [div_lt_div_iff₀ hs (by norm_num),mul_assoc]
  exact mul_lt_mul_of_pos_left (by linarith only [not_le.mp hc]) (Real.exp_pos _)

theorem far (hs : 0 < 1+s) (hl : 0 ≤ l) (hc : ¬(1+s)*l^2 ≤ 2) :
    error s l ≤ Real.exp (-((1+s)*l))*l^2/2 := (far_lt hs hl hc).le

end Planar.FSH

