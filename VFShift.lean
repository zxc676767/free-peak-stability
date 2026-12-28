import VFSmall

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Flat
open BP Ref
variable {n k : ℕ} {s c m x y d ε a b : ℝ}

theorem split {G : ℝ → ℝ} (hi : IntegrableOn G (Ioi 0)) (hd : 0 ≤ d) :
    (∫ t in Ioc (0:ℝ) d, G t) + (∫ t in Ioi d, G t) = ∫ t in Ioi (0:ℝ), G t := by
  rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hd)),
    Ioc_union_Ioi_eq_Ioi hd]

theorem time_shift (s d y : ℝ) :
    T s (d+y) = Real.exp (-s*d) * high s (T (-s) d) y := by
  rw [T_add,high,mul_add,add_comm]
  congr 1
  by_cases h : s = 0
  · simp [T,h]
  rw [T,if_neg h,T,if_neg (neg_ne_zero.mpr h),neg_neg,div_neg,mul_neg,← mul_div_assoc,
    mul_sub,mul_one,← Real.exp_add]
  rw [show -s*d+s*d=0 by ring,Real.exp_zero]
  ring

def retain (n : ℕ) (s d : ℝ) := 1-small n s 0 d

theorem ratio_density (hs : 0 < 1+(n:ℝ)*s) (hd : 0 < d) :
    0 < retain n s d ∧ ∀ y, ref n s (d+y) = retain n s d * flat n s (T (-s) d) y := by
  have hc := T_pos (-s) hd
  have hp := mass_pos (high_arc s hc.le) hs
  let a := Real.exp (-d) * Real.exp (-s*d)^n * moment n (high s (T (-s) d)) 0 /
    moment n (T s) 0
  have hq := mass_pos (T_arc s) hs
  have e : ∀ y, ref n s (d+y) = a * flat n s (T (-s) d) y := by
    intro y
    rw [p_formula,time_shift,neg_add,Real.exp_add,mul_pow,flat]
    unfold a
    field_simp
    ring
  have he : retain n s d = a := by
    have hh := split (ref_stats hs).1 hd.le
    rw [(ref_stats hs).2.1] at hh
    rw [retain,small]
    simp only [pow_zero,mul_one]
    rw [← hh,add_sub_cancel_left]
    rw [← integral_indicator measurableSet_Ioi,← integral_add_left_eq_self _ d]
    have hm := (density_stats hs hc.le).2.2.2.1
    conv_rhs => rw [← mul_one a,← hm,← integral_indicator measurableSet_Ioi,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [indicator,mem_Ioi,lt_add_iff_pos_right,e]
    split <;> simp
  rw [he]
  exact ⟨by unfold a;positivity,e⟩

theorem shifted_raw (hs : 0 < 1+(n:ℝ)*s) (hd : 0 < d) (hk : k ≤ 2) :
    small n s k d + retain n s d * (∫ x in Ioi (0:ℝ), flat n s (T (-s) d) x * (d+x)^k) =
      ∫ t in Ioi (0:ℝ), ref n s t * t^k := by
  have h : IntegrableOn (fun x => ref n s x*x^k) (Ioi 0) := high_int hs (c:=0) le_rfl hk
  rw [← split h hd.le]
  congr 1
  conv_rhs => rw [← integral_indicator measurableSet_Ioi,← integral_add_left_eq_self _ d]
  rw [← integral_indicator measurableSet_Ioi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [indicator,mem_Ioi,lt_add_iff_pos_right]
  split
  · rw [← mul_assoc,← (ratio_density hs hd).2 y]
  simp

end Planar.V.Flat
