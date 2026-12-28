import XZBase

noncomputable section
open Set Filter Real
open scoped Topology
namespace Planar.XZ
variable {x y r a : ℝ}

theorem exp_two : exp 2 < 37/5 := by
  have hu := (abs_le.mp (Real.exp_bound (x:=1) (by norm_num) (by decide : 0<9))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at hu
  have he : exp 1 ≤ (2719:ℝ)/1000 := by linarith only [hu]
  rw [show (2:ℝ)=1+1 by norm_num,exp_add,←sq]
  exact (pow_le_pow_left₀ (exp_pos _).le he 2).trans_lt (by norm_num)

def barrier (x : ℝ) := log (P x/(5*x^4)) - 4/(x+1)

theorem barrier_le (hx : 1<x) : barrier x ≤ G x := by
  have ha : 0<x^2-1 := by nlinarith only [hx]
  have hb : 0<x+1 := by linarith only [hx]
  unfold barrier G
  apply sub_le_sub_left
  rw [div_le_div_iff₀ ha hb]
  linarith only [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (zero_lt_one.trans hx)) hb.le]

theorem first_bound (hx : 1<x) : ∃ t∈Ioc (1:ℝ) x, 0≤G t := by
  have h : 0<barrier 1 := by
    rw [barrier,sub_pos]
    norm_num [P]
    exact (lt_log_iff_exp_lt (by norm_num)).mpr exp_two
  have hc : ContinuousAt barrier 1 := by
    unfold barrier P
    fun_prop (disch:=norm_num)
  have ht := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))).eventually_const_lt h
  obtain ⟨t,ht',hp,hq⟩ := (ht.and ((show ∀ᶠ t in 𝓝[>] (1:ℝ), 1<t from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)))).exists
  exact ⟨t,⟨hp,le_of_lt hq⟩,ht'.le.trans (barrier_le hp)⟩

theorem last_bound (hx : 1<x) : -(4/(x+1)) ≤ G x := by
  have h := zero_lt_one.trans hx
  have hh : 1≤P x/(5*x^4) := by
    rw [one_le_div (by positivity),P]
    linarith only [h,pow_pos h 2,pow_pos h 3]
  exact (neg_le_sub_iff_le_add.mpr (by linarith only [log_nonneg hh]) :
    -(4/(x+1))≤barrier x).trans (barrier_le hx)

end Planar.XZ
