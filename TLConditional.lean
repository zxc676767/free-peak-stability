import TLFinite
import TLRestricted

/-! Exact identification of the cumulative function and conditional
first moment. The uniform endpoint is treated separately. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.TL
open Ref CX BP ND Dimension
variable {n : ℕ} {s a b t y m : ℝ} {f : Space n → ℝ}

def F (n : ℕ) (s a : ℝ) := (U_law n s).real (Iic a)

theorem cdf_moment (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ BP.interval s) :
    F n s a = normC n s * moment n (BP.low s a) 0 := by
  letI : IsFiniteMeasure (U_law n s) := by rw [← U_law_eq hn hs]; infer_instance
  have he := cut_moment hn hs ha 0
  simp only [pow_zero,mul_one,finite_mass (time_meas s),Measure.real,
    Measure.restrict_apply_univ] at he
  exact he

theorem cdf_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ BP.interval s) :
    0 < F n s a := by
  rw [cdf_moment hn hs ha]
  exact mul_pos (tilted_exact hs).1 (mass_pos (low_arc s ha.1) hs)

theorem cdf_eq (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ BP.interval s) :
    TF.mass (BP.interval s) (MT.weight s) (TF.clip n a) /
      TF.J (BP.interval s) n (MT.weight s) = F n s a := by
  rw [clip_mass (mem_insert_of_mem 0 ha),J_eq,cdf_moment hn hs ha,shape,if_neg ha.1.ne']
  apply (div_eq_iff (mass_pos (T_arc s) hs).ne').mpr
  rw [mul_right_comm,ref_mass hs,one_mul]

theorem conditional_mean (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ BP.interval s) :
    avg n (BP.low s a) = (∫ t in Iic a, BP.time s t ∂U_law n s) / F n s a := by
  letI : IsFiniteMeasure (U_law n s) := by rw [← U_law_eq hn hs]; infer_instance
  have he := cut_moment hn hs ha 1
  simp only [pow_one] at he
  rw [finite_mean (time_meas s) (time_int hn hs).integrableOn] at he
  have he' : (∫ t in Iic a, BP.time s t ∂U_law n s) + F n s a =
      normC n s * moment n (BP.low s a) 1 := by
    simpa only [F,Measure.real,Measure.restrict_apply_univ] using he
  apply (eq_div_iff (cdf_pos hn hs ha).ne').mpr
  rw [avg,cdf_moment hn hs ha]
  have hp := mass_pos (n:=n) (low_arc s ha.1) hs
  rw [sub_mul,one_mul,mul_left_comm,div_mul_cancel₀ _ hp.ne']
  rw [cdf_moment hn hs ha] at he'
  linarith only [he']

theorem d_model (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ insert 0 (BP.interval s)) :
    TF.d (BP.interval s) n (MT.weight s) (BP.time s)
      (TF.U (BP.interval s) n (MT.weight s) a) =
        Center.mu n s - avg n (shape s a) := by
  obtain ⟨f,hf,_,he⟩ := realize hn hs one_pos ha
  rw [← d_congr he,d_eq hf hn hs,(BL.moments hf hn hs ((shape_iff hf hn ha).mpr he)).1]

theorem d_cut (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ BP.interval s) :
    TF.d (BP.interval s) n (MT.weight s) (BP.time s)
      (TF.U (BP.interval s) n (MT.weight s) a) =
        Center.mu n s - (∫ t in Iic a, BP.time s t ∂U_law n s) / F n s a := by
  rw [d_model hn hs (mem_insert_of_mem 0 ha),shape,if_neg ha.1.ne',conditional_mean hn hs ha]

theorem d_zero (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    TF.d (BP.interval s) n (MT.weight s) (BP.time s)
      (TF.U (BP.interval s) n (MT.weight s) 0) = Center.mu n s := by
  rw [d_model hn hs (mem_insert _ _),shape,if_pos rfl,unit_avg,sub_zero]

end Planar.TL
