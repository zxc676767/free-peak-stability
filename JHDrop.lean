import JHFinite
import JHLimit

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem drop_scaled (hn : 0 < n) (ha : 0 < cut n t) :
    hnDrop n t = TS.height n 0 * TS.shape n 0 t / F n (cut n t) := by
  have hfac : n.factorial = n*(n-1).factorial := by
    cases n with
    | zero => omega
    | succ n => exact Nat.factorial_succ n
  have he := TS.scaled_P hn (s:=0) (by simp) t
  rw [QG.center_density hn,QG.center_eq,QG.tau_eq,← cut,
    indicator_of_mem (show cut n t ∈ Ioi 0 from ha),TS.P,TF.T,TL.J_eq,BL.linear_moment,
    Ref.T,if_pos rfl,hfac,Nat.cast_mul] at he
  have hf : 0 < HD.F n (cut n t) := div_pos (HD.G_pos _ ha) (by positivity)
  have hp : 0 < Real.sqrt (n:ℝ) := by positivity
  rw [hnDrop,QF.dropMean,(HD.low_formula hn ha).1,HD.deficit,F_eq hn ha,
    show TS.height n 0 * TS.shape n 0 t = Real.sqrt n *
      ((cut n t)^n / ((n:ℝ)*((n-1).factorial:ℝ)) * Real.exp (-(cut n t))) by
        rw [he];field_simp]
  field_simp
  linear_combination -((cut n t)^n * Real.exp (-(cut n t)) * ((n-1).factorial:ℝ) *
    HD.F n (cut n t)) * Real.sq_sqrt (Nat.cast_nonneg n)

theorem drop_limit (t : ℝ) : Tendsto (fun n => hnDrop n t) atTop (𝓝 (h t)) := by
  have hr : TS.Reg (fun _ => 0) := ⟨tendsto_const_nhds,by
    simpa using (tendsto_natCast_atTop_atTop (R:=ℝ))⟩
  have ht := (hr.height.mul (hr.local_limit.1 t)).div (F_limit t) (phi_pos t).ne'
  have he : TG.K⁻¹ * TG.G t / QC.Phi t = h t := by
    rw [QC.Phi,h]
    field_simp [TG.K_pos.ne',(H_pos t).ne']
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0,cut_pos t] with n hn ha
  exact (drop_scaled hn ha).symm

theorem wn_limit (t : ℝ) : Tendsto (fun n => wn n t) atTop (𝓝 (w t)) := by
  have ht := (((sqrt_inv.add_const t).add (drop_limit t)).mul (drop_limit t)).const_sub 1
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0,cut_pos t] with n hn ha
  exact (wn_eq hn ha).symm

end Planar.JH
