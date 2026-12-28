import BBIMargin
import BBICross
import BBJResult
import BBKResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBI
open BAV BBX YH ICZ
variable {ε η c d x y z : ℝ}

open Ref
theorem ranges (hc : c∈Ioo (-1:ℝ) 1)
    (hy : YH.b 3 0 (-c)∈Icc (29/10:ℝ) 3)
    (hz : z∈Icc (2:ℝ) (29/14)) :
    Range c ∧ Range (-c) ∧ BBK.q z∈Ioo (108/1000:ℝ) (181/1000) := by
  obtain ⟨_,_,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := BBK.bounds
  have hs : 0<1+((3:ℕ):ℝ)*0 := by norm_num
  have h₁ : BBK.A (b 3 0 c)=6*((1+c)/2) := (BBJ.ordinary hc).1
  have h₂ : BBK.A (b 3 0 (-c))=6*((1+-c)/2) := (BBJ.ordinary (YJ.flip hc)).1
  have hx := opp (b_pos hs hc) hy h₃ h₄ (by linarith only [h₁,h₂])
  have hu := BBL.prices _ _ hx hz h₅ h₆ h₇ h₈ h₉
  have hv := BBL.prices _ _ (show b 3 0 (-c)∈Icc (29/10:ℝ) (23/5)
    from ⟨hy.1,hy.2.trans (by norm_num)⟩) hz h₅ h₆ h₇ h₈ h₉
  unfold Range
  rw [(BBJ.ordinary hc).2,(BBJ.ordinary (YJ.flip hc)).2]
  exact ⟨hu.1,hv.1,hu.2⟩

theorem marked_range (hc : c∈Ioo (-1:ℝ) 1) (hb : IDE.Balance 3 0 c 0 1 1) :
    Range c ∧ Range (-c) ∧ priceStar 3 0 (-c)∈Ioo (108/1000:ℝ) (181/1000) := by
  have hs : 0<1+((3:ℕ):ℝ)*0 := by norm_num
  have hd := YJ.flip hc
  have h := BBK.bounds
  obtain ⟨hy,hz⟩ := cross (b_pos hs hd) (bStar_pos (by decide) hs hd)
    (BBJ.balance hc hb) h.1 h.2.1 ((BBJ.ordinary hd).1.trans (BBJ.star hd).1.symm)
  rw [(BBJ.star hd).2]
  exact ranges hc hy hz

theorem plain_range (hc : c∈Ioo (-1:ℝ) 1) (hb : IDE.Balance 3 0 c 0 2 0) :
    Range c ∧ Range (-c) := by
  have hs : 0<1+((3:ℕ):ℝ)*0 := by norm_num
  have hp := b_pos hs (YJ.flip hc)
  have he : YH.b 3 0 (-c)=3 := by
    norm_num [IDE.Balance,YH.a,invRad,YH.q,T] at hb
    field_simp at hb
    linarith only [hb]
  have h := ranges hc (by rw [he];norm_num) (show (2:ℝ)∈Icc 2 (29/14) by norm_num)
  exact ⟨h.1,h.2.1⟩

end Planar.BBI
