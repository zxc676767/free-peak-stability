import YRVariable
import YRExact

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YD
open Dimension NP NJ OP OQ BL
open ND Ref OR OX
variable {m : ℕ} {s y t : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {d l k : ℕ → ℝ} {E β : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ} {Z : ℕ → Space (m+2)} {x : Space (m+2)}
open HG
variable {a : ℕ → ℝ} {u d₀ : ℝ} {f : Space (m+2) → ℝ}
open YR (rate jump ratio denom trial trial_exact variable_geometry variable_denom)
variable {b : ℕ → ℝ} {X : ℕ → Space (m+2)}

theorem ratio_limit (s : ℝ) (hb : Tendsto b atTop (𝓝 β)) (ht : 0<t) (hl' : Tendsto l atTop (𝓝 0))
    (hd' : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun j => ratio s (l j) (d j) (b j) t) atTop (𝓝 1) := by
  simpa only [div_self (T_pos s ht).ne'] using
    (ZU.rad_limit s t hl').div (variable_denom s t hb hl' hd') (T_pos s ht).ne'

theorem adjusted {n : ℕ} [Nontrivial (Space n)] {K : Set (Space n)}
    {S H : ℕ → Set (Space n)} {F : Dir n → ℝ}
    (h : QC.Motion K S H d F) {x : Space n} {X : ℕ → Space n}
    (hb' : Tendsto b atTop (𝓝 β)) (hx' : Tendsto X atTop (𝓝 x))
    (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun j => delta (S j) (shell (H j) ((d j*a j) • X j) (1+d j*a j*b j))/d j)
      atTop (𝓝 (QC.cost K F β x)) := by
  let r := fun j => 1+d j*a j*b j
  let c := fun j => max (1/2) (r j)
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa only [zero_mul,add_zero] using ((h.small.mul ha).mul hb').const_add 1
  have hc (j) : 0<c j := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have he : ∀ᶠ j in atTop, c j=r j :=
    (hr.eventually_const_lt (by norm_num : (1:ℝ)/2<1)).mono fun _ hj => max_eq_right hj.le
  have hb : Tendsto (fun j => (c j-1)/d j) atTop (𝓝 β) := by
    have ht := ha.mul hb'
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [he] with j hj
    rw [hj]
    dsimp only [r]
    rw [add_sub_cancel_left,mul_assoc,mul_div_cancel_left₀ _ (h.scale j).ne']
  have hx : Tendsto (fun j => (d j)⁻¹ • (d j*a j) • X j) atTop (𝓝 x) := by
    have ht := ha.smul hx'
    rw [one_smul] at ht
    exact ht.congr' (Eventually.of_forall fun j => by
      dsimp only
      rw [smul_smul,inv_mul_cancel_left₀ (h.scale j).ne'])
  refine (h.limit (Z:=fun j => (d j*a j) • X j) hc hb hx).congr' ?_
  filter_upwards [he] with j hj
  rw [hj]



theorem rate_left (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hb : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (ha : ∀ j, 0<a j) (ht : ∀ j, a j<t) :
    Tendsto (fun j => rate s (l j) (d j) (G j) (b j) (X j) (a j) t)
      atTop (𝓝 (QC.cost Y F β x)) := by
  have ht' := (ha 0).trans (ht 0)
  have hm := ZU.moving hk hz hf hr hd hd' hl hG (b:=fun _ => t) ha ht
  refine (adjusted hm hb hx (ratio_limit s hb ht' hl' hd')).congr' ?_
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
    (hb : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (ht : 0<t) (ha : ∀ j, t<a j) :
    Tendsto (fun j => rate s (l j) (d j) (G j) (b j) (X j) (a j) t)
      atTop (𝓝 (QC.cost Y F β x)) := by
  have hm := ZU.moving hk hz hf hr hd hd' hl hG (a:=fun _ => t) (fun _ => ht) ha
  have he : QC.cost Y (-F) (-β) (-x)=QC.cost Y F β x := by
    unfold QC.cost
    apply integral_congr_ae
    filter_upwards with ω
    rw [Pi.neg_apply,map_neg,←neg_add,neg_sub_neg,abs_sub_comm]
  rw [←he]
  refine (adjusted (XU.reverse hm) hb.neg hx.neg (ratio_limit s hb ht hl' hd')).congr' ?_
  filter_upwards [hG] with j hj
  rw [rate,jump,ZU.step_swap s (l j) (d j) t (a j),abs_neg,abs_of_pos (ZU.step_pos s (hl j) (hd j) ht (ha j)),
    PC.sections (R j) (hl j) hj.2 (ht.trans (ha j)),PC.sections (R j) (hl j) hj.2 ht,
    neg_mul,neg_smul,neg_mul,smul_neg,mul_neg]
  rfl

end Planar.YD
