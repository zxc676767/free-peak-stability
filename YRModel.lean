import YRUpper
import ZVFit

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


theorem body_mass (hk : PR.Solid Y) (hz : 0∈interior Y) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (β : ℝ) (x : Space (m+2)) (ht : 0<t)
    {W : ℕ → Set (Space (m+2))} {B : ℝ}
    (hW : ∀ᶠ j in atTop, PR.Solid (W j))
    (hB : ∀ᶠ j in atTop, delta (W j) (trial s (l j) (d j) (G j) β x t)/(l j*d j) ≤ B) :
    Tendsto (fun j => volume.real (W j)) atTop (𝓝 (volume.real Y)) := by
  obtain ⟨_,hv,he⟩ := trial_geometry hk hz hr hl hl' hd' hG β x ht
  have hu : Tendsto (fun j => B*(l j*d j)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using (hl'.mul hd').const_mul B
  have ht' : Tendsto (fun j => volume.real (W j)-
      volume.real (trial s (l j) (d j) (G j) β x t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hu
    filter_upwards [hW,hB,he] with j hw hb hj
    rw [Real.norm_eq_abs]
    exact (QD.volume_delta hw.compact hj.1.compact).trans
      ((div_le_iff₀ (mul_pos (hl j) (hd j))).mp hb)
  simpa only [sub_add_cancel,zero_add] using ht'.add hv

theorem real_models (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j)) (β : ℝ) (x : Space (m+2))
    {W : ℕ → Set (Space (m+2))} {B : ℝ} (hB : 0<B)
    (hW : ∀ᶠ j in atTop, PR.Solid (W j) ∧ 0∈W j ∧ volume.real (W j)≤B) :
    let H := fun j y => shell (W j) ((l j*d j) • x) (T s y+2*l j+l j*d j*β)
    ∀ᶠ j in atTop, (∀ y>0, IsCompact (H j y)) ∧
      IntegrableOn (ZV.loss (G j) (H j)) (Ioi 0) ∧ IntegrableOn (ZV.diff (G j) (H j)) (Ioi 0) ∧
      ∃ g, Law s g ∧ BL.mean g = Center.mu (m+2) s ∧
        2*BL.tv (G j) g ≤ M (G j)*((∫ y in Ioi 0, ZV.loss (G j) (H j) y) +
          |∫ y in Ioi 0, ZV.diff (G j) (H j) y| +
          2*(4*B*2^(m+3)*2^(m+3))*(l j)^(m+3)) := by
  intro H
  let c := fun j => 2*l j+l j*d j*β
  have h₁ : Tendsto c atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,add_zero] using
      (hl'.const_mul 2).add ((hl'.mul hd').mul_const β)
  have h₂ : Tendsto (fun j => -s*c j) atTop (𝓝 0) := by simpa using h₁.const_mul (-s)
  filter_upwards [hG,hW,offset_pos β hl hl' hd',
    h₁.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    h₂.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with j hg hw ho hu hv
  let w := c j/2
  have hw' : 0<w := half_pos ho.1
  have h₀ : 2*w=c j := mul_div_cancel₀ _ (by norm_num)
  have hc : w≤2*l j := by
    unfold w c
    linarith only [ho.2.1]
  have hH : ∀ y>0, H j y=shell (W j) ((l j*d j) • x) (T s y+2*w) := by
    intro y _
    dsimp only [H]
    rw [h₀,add_assoc]
  obtain ⟨hi,hl₀,hd₀,g,hg',hm,ht⟩ := ZV.trial hg (by omega) hs hw'
    (by rw [h₀]; exact hu.le) (by rw [h₀]; exact hv.le) hw.1 hw.2.1 _ hH hw.2.2
  refine ⟨hi,hl₀,hd₀,g,hg',hm,ht.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) hg.M_eq.1.le)⟩
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw'.le hc (m+3))
    (by positivity : 0≤2*(4*B*2^(m+3)))
  rw [mul_pow] at hp
  convert hp using 1
  ring

end Planar.YR
