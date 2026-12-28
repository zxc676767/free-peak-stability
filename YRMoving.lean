import YRStep

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YR
open Dimension NP NJ OP OQ BL
open ND Ref OR OX
variable {m : ℕ} {s y t : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {d l k : ℕ → ℝ} {E β : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ} {Z : ℕ → Space (m+2)} {x : Space (m+2)}
open HG
variable {a : ℕ → ℝ} {u d₀ : ℝ} {f : Space (m+2) → ℝ}


theorem rate_left (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (β : ℝ) (x : Space (m+2)) (ha : ∀ j, 0<a j) (ht : ∀ j, a j<t) :
    Tendsto (fun j => rate s (l j) (d j) (G j) β x (a j) t)
      atTop (𝓝 (QC.cost Y F β x)) := by
  have ht' := (ha 0).trans (ht 0)
  have hm := ZU.moving hk hz hf hr hd hd' hl hG (b:=fun _ => t) ha ht
  refine (adjusted hm β x (ratio_limit s β ht' hl' hd')).congr' ?_
  filter_upwards [hG] with j hj
  rw [rate,abs_of_pos (ZU.step_pos s (hl j) (hd j) (ha j) (ht j)),
    PC.sections (R j) (hl j) hj.2 (ha j),PC.sections (R j) (hl j) hj.2 ht']
  rfl

theorem rate_right (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (β : ℝ) (x : Space (m+2)) (ht : 0<t) (ha : ∀ j, t<a j) :
    Tendsto (fun j => rate s (l j) (d j) (G j) β x (a j) t)
      atTop (𝓝 (QC.cost Y F β x)) := by
  have hm := ZU.moving hk hz hf hr hd hd' hl hG (a:=fun _ => t) (fun _ => ht) ha
  have he : QC.cost Y (-F) (-β) (-x)=QC.cost Y F β x := by
    unfold QC.cost
    apply integral_congr_ae
    filter_upwards with ω
    rw [Pi.neg_apply,map_neg,←neg_add,neg_sub_neg,abs_sub_comm]
  rw [←he]
  refine (adjusted (XU.reverse hm) (-β) (-x) (ratio_limit s β ht hl' hd')).congr' ?_
  filter_upwards [hG] with j hj
  rw [rate,jump,ZU.step_swap s (l j) (d j) t (a j),abs_neg,abs_of_pos (ZU.step_pos s (hl j) (hd j) ht (ha j)),
    PC.sections (R j) (hl j) hj.2 (ht.trans (ha j)),PC.sections (R j) (hl j) hj.2 ht,
    neg_mul,neg_smul,neg_mul,smul_neg,mul_neg]
  rfl

end Planar.YR
