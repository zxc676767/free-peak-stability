import HGSlab
import HGBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

theorem slab_error {l r l' r' : Fin n → ℝ} (h : l ≤ r) (h' : l' ≤ r') (i : Fin n)
    (ha : r i - l i ≤ a) (ha' : r' i - l' i ≤ a) :
    let P := rect l r
    let Q := rect l' r'
    volume.real P * (r i-l i) ≤ volume.real P * (r' i-l' i) + delta P Q*a ∧
    volume.real P * (r' i-l' i) ≤ volume.real P * (r i-l i) + delta P Q*a := by
  intro P Q
  have hP := rect_compact l r
  have hQ := rect_compact l' r'
  have h₁ : volume.real (P ∩ Q) + volume.real (P \ Q) = volume.real P :=
    measureReal_inter_add_diff hQ.measurableSet hP.measure_lt_top.ne
  have h₂ : volume.real (P ∩ Q) + volume.real (Q \ P) = volume.real Q := by
    rw [inter_comm]
    exact measureReal_inter_add_diff hP.measurableSet hQ.measure_lt_top.ne
  have h₃ : volume.real (P ∩ Q) * (r i-l i) ≤ volume.real P * (r' i-l' i) := slab h h' i
  have h₄ : volume.real (P ∩ Q) * (r' i-l' i) ≤ volume.real Q * (r i-l i) := by
    rw [inter_comm]
    exact slab h' h i
  have h₅ : 0 ≤ volume.real (P \ Q) := measureReal_nonneg
  have h₆ : 0 ≤ volume.real (Q \ P) := measureReal_nonneg
  have h₇ := sub_nonneg.mpr (h i)
  rw [delta]
  constructor
  · linarith only [congrArg (fun x => x*(r i-l i)) h₁,h₃,
      mul_le_mul_of_nonneg_left ha h₅,mul_nonneg h₆ (h₇.trans ha)]
  linarith only [congrArg (fun x => x*(r' i-l' i)) h₁,
    congrArg (fun x => x*(r i-l i)) h₁,congrArg (fun x => x*(r i-l i)) h₂,h₄,
    mul_le_mul_of_nonneg_left ha' h₅,mul_le_mul_of_nonneg_left ha h₆,mul_nonneg h₅ h₇]

theorem box_slab (hc : 0 ≤ c) (ht : 0 ≤ t) (hu : 0 ≤ u) (hd : 0 < d) (hd' : d ≤ 1)
    (ha : t+c ≤ a) (ha' : u+c ≤ a) (i : Fin (m+1)) (z : Space (m+1)) :
    let P := box m c t
    let Q := shell (box m c u) z d
    volume.real P * side m c t i ≤ volume.real P * (d*side m c u i) + delta P Q*a ∧
    volume.real P * (d*side m c u i) ≤ volume.real P * side m c t i + delta P Q*a := by
  have h : (fun _ : Fin (m+1) => (0:ℝ)) ≤ side m c t := fun j => side_nn hc ht j
  have h' : (fun j => z j+d*0) ≤ (fun j => z j+d*side m c u j) := by
    intro j
    exact add_le_add_left (mul_le_mul_of_nonneg_left (side_nn hc hu j) hd.le) _
  have h₁ : side m c t i ≤ a := by unfold side;split <;> linarith only [ha,hc]
  have h₂ : d*side m c u i ≤ a :=
    (mul_le_of_le_one_left (side_nn hc hu i) hd').trans (by unfold side;split <;> linarith only [ha',hc])
  have he := slab_error h h' i (a:=a) (by simpa) (by simpa)
  have hs : shell (box m c u) z d =
      rect (fun j => z j + d*0) (fun j => z j + d*side m c u j) :=
    rect_shell z hd _ _
  rw [hs]
  simpa only [sub_zero,mul_zero,add_zero,add_sub_cancel_left] using he

end Planar.HG
