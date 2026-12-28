import LWBox

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LW
open Dimension ND BL HG

variable {n : ℕ} {r x y d a b t C D : ℝ}
  {A B : Set (Space n)} {w : Space n}

open HB

def low (n : ℕ) (x : ℝ) : Fin (n+2) → ℝ := Fin.cons x (fun _ => 0)

theorem cut_le (n : ℕ) (x : ℝ) (hb : 0<b) : low n x ≤ edges n (x+1) b := by
  intro i
  cases i using Fin.cases
  · simp [low,edges]
  next i =>
    cases i using Fin.cases
    · simpa [low,edges] using hb.le
    simp [low,edges]

theorem cut_vol (n : ℕ) (x : ℝ) (hb : 0<b) :
    volume.real (rect (low n x) (edges n (x+1) b)) = b := by
  rw [rect_vol (cut_le n x hb)]
  simp [low,edges,Fin.prod_univ_succ]

theorem inter_le (n : ℕ) (a : ℝ) (hb : 0<b) (w : Space (n+2)) :
    volume.real (shell (box2 n 1 1) w 1 ∩ box2 n a b) ≤ b := by
  refine le_trans ?_ (cut_vol n (w 0) hb).le
  apply measureReal_mono _ (rect_compact ..).measure_lt_top.ne
  rintro _ ⟨⟨x,hx,rfl⟩,hy⟩ i
  cases i using Fin.cases
  · have hh := hx 0
    simp only [edges,Fin.cons_zero,mem_Icc] at hh
    simp only [low,edges,Fin.cons_zero,mem_Icc,one_smul,PiLp.add_apply]
    exact ⟨le_add_of_nonneg_right hh.1,add_le_add le_rfl hh.2⟩
  next i => simpa only [low,edges,Fin.cons_succ] using hy i.succ

theorem delta_lb (n : ℕ) (hb : 0<b) (w : Space (n+2)) :
    2*(1-b) ≤ delta (shell (box2 n 1 1) w 1) (box2 n b⁻¹ b) := by
  have hu := shell_compact (box_solid n one_pos one_pos) w 1
  have hv := (box_solid n (inv_pos.mpr hb) hb).compact
  have h₁ := measureReal_inter_add_diff hv.measurableSet (μ:=volume) hu.measure_lt_top.ne
  have h₂ := measureReal_inter_add_diff hu.measurableSet (μ:=volume) hv.measure_lt_top.ne
  rw [shell_vol _ _ zero_le_one,box_vol n one_pos one_pos,one_pow,mul_one,mul_one] at h₁
  rw [inter_comm,box_vol n (inv_pos.mpr hb) hb,inv_mul_cancel₀ hb.ne'] at h₂
  rw [delta]
  linarith only [h₁,h₂,inter_le n b⁻¹ hb w]

end Planar.LW
