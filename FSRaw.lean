import FSMin
import MTInterchange

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

def raw (s : ℝ) (R : ℝ → ℝ) (n : ℕ) :=
  ∫ y, R (T s y)*y^n ∂noise

def lin (s : ℝ) := raw s id
def cap (s l : ℝ) := raw s (fun t => min t (T s l))

theorem ae_pos : ∀ᵐ y ∂noise, 0 < y := by
  rw [noise,← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ:=volume))]
  exact (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))

theorem raw_eq (s : ℝ) (R : ℝ → ℝ) (n : ℕ) :
    raw s R n = moment 1 (R ∘ T s) n := by
  simp only [raw,noise_int,integral_Ici_eq_integral_Ioi,moment,Function.comp_apply,pow_one,mul_assoc]

theorem lin_int_pow (hs : 0 < 1+s) (hn : n ≤ 2) :
    Integrable (fun y => T s y * y^n) noise := by
  rw [noise_iff,integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [pow_one,mul_assoc] using ref_int (one hs) hn

theorem cap_int (hs : 0 < 1+s) (hl : 0 ≤ l) (hn : n ≤ 2) :
    Integrable (fun y => min (T s y) (T s l) * y^n) noise := by
  refine (lin_int_pow hs hn).mono' (((T_continuous s).measurable.min measurable_const).mul
    (measurable_id.pow_const n)).aestronglyMeasurable ?_
  filter_upwards [ae_pos] with y hy
  have ht := (T_strict s).monotone hl
  rw [T_zero] at ht
  rw [Real.norm_of_nonneg (mul_nonneg (le_min (T_pos s hy).le ht) (pow_pos hy n).le)]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hy _).le

theorem lin_values (hs : 0 < 1+s) :
    lin s 0 = 1/(1+s) ∧
    lin s 1 = (1+1/(1+s))/(1+s) ∧
    lin s 2 = (2+2/(1+s)+2/(1+s)^2)/(1+s) := by
  have he := ref_avg (one hs)
  have hv := ref_var (one hs)
  simp [BP.var,ref_avg (one hs),ref0 hs,sigma2,Center.mu] at hv
  simp [avg,ref0 hs,Center.mu] at he
  simp only [lin,raw_eq,Function.id_comp,ref0 hs,true_and]
  constructor
  · field_simp at he ⊢
    linarith
  field_simp at hv ⊢
  linear_combination (1+s)*hv

theorem shifted (hs : 0 < 1+s) (hl : 0 ≤ l) (hn : n ≤ 2) :
    lin s n-cap s l n = Real.exp (-((1+s)*l)) * ∫ y, T s y*(l+y)^n ∂noise := by
  have he := tail s hl (fun t => t^n)
  simp only [sub_mul] at he
  rw [integral_sub (lin_int_pow hs hn) (cap_int hs hl hn)] at he
  exact he

end Planar.FS
