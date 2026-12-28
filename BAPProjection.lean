import BAPFatou
import YLSelect
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension Ref XT ICZ YH
variable {n : ℕ} {s c b y : ℝ} {A K U V W : Set (Space n)}

variable {C d u k : ℝ}

theorem tested_bound (ha : IsCompact A) (hu : IsCompact U) (hw : IsCompact W)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : 0<d) (hu' : 0<u) (hk : 1/2≤k)
    (h : k*(u*tested A U W c/d)≤C) (K : Set (Space n)) :
    |probe A K W d 1| ≤ |probe A K U d 1|+C/(1/2*u*(1-|c|)) := by
  let x := volume.real (A∩U)-volume.real (A∩W)
  have h₁ := measureReal_inter_add_diff (μ:=volume) (ha.inter hu).measurableSet
    (ha.inter hw).measure_lt_top.ne
  have h₂ := measureReal_inter_add_diff (μ:=volume) (ha.inter hw).measurableSet
    (ha.inter hu).measure_lt_top.ne
  rw [inter_comm (A∩U) (A∩W)] at h₂
  have hx : |x| ≤ HG.delta (A∩U) (A∩W) := by
    have h₃ : 0≤volume.real ((A∩U) \ (A∩W)) := measureReal_nonneg
    have h₄ : 0≤volume.real ((A∩W) \ (A∩U)) := measureReal_nonneg
    unfold x HG.delta
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  have ht : (1-|c|)*|x| ≤ tested A U W c := by
    change _ ≤ HG.delta (A∩U) (A∩W)+c*x
    rw [sub_mul,one_mul,←abs_mul]
    linarith only [hx,neg_le_abs (c*x)]
  have hp := sub_pos.mpr (abs_lt.mpr hc)
  have hp' : 0<1/2*u*(1-|c|) := by positivity
  have hk' : 0<k := lt_of_lt_of_le (by norm_num) hk
  have hh : |x/d| ≤ C/(1/2*u*(1-|c|)) := by
    rw [le_div_iff₀ hp',abs_div,abs_of_pos hd]
    refine le_trans ?_ h
    calc
      _ = (1/2)*(u*((1-|c|)*|x|)/d) := by ring
      _ ≤ k*(u*((1-|c|)*|x|)/d) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht hu'.le) hd.le) hk'.le
  have he : probe A K W d 1=probe A K U d 1-x/d := by
    unfold probe x
    rw [one_smul]
    ring
  rw [he]
  exact (abs_sub ..).trans (add_le_add le_rfl hh)

variable {D : ℕ → ℝ} {L : ℕ → Set (Space n)}
  {X : ℕ → ℝ → Set (Space n)} {m B : ℕ → ℝ → ℝ} {H : ℝ → ℝ}

/-- One bounded height controls the window mass on a subsequence. -/
theorem projection (hc : c∈Ioo (-1:ℝ) 1) (ha : IsCompact A)
    (hd : ∀ j, 0<D j)
    (hw : ∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j)
    (hu : ∀ y>0, ∀ᶠ j in atTop, IsCompact (X j y))
    (hx : ∀ y>0, Tendsto (fun j => probe A K (X j y) (D j) 1) atTop (𝓝 (H y)))
    (ht : ∀ y>0, Tendsto (fun j => m j y) atTop (𝓝 1))
    (hi : ∀ᶠ j in atTop, IntegrableOn (B j) (Ioi 0))
    (hB : ∀ᶠ j in atTop, ∀ y>0, 0≤B j y)
    (hb : ∀ᶠ j in atTop, (∫ y in Ioi 0, B j y)≤C)
    (hdm : ∀ y>0, ∀ᶠ j in atTop, m j y*(w n s y*tested A (X j y) (L j) c/D j) ≤ B j y) :
    ∃ (p : ℕ → ℕ) (P : ℝ), StrictMono p ∧
      Tendsto (fun j => probe A K (L (p j)) (D (p j)) 1) atTop (𝓝 P) := by
  let g := fun j => (Ioi (0:ℝ)).indicator (B j)
  have hi' : ∀ᶠ j in atTop, Integrable (g j) :=
    hi.mono fun _ hj => hj.integrable_indicator measurableSet_Ioi
  have hpos : ∀ᶠ j in atTop, ∀ y, 0≤g j y := by
    filter_upwards [hB] with j hj
    intro y
    by_cases hy : y∈Ioi (0:ℝ)
    · simpa only [g,indicator_of_mem hy] using hj y hy
    simp only [g,indicator_of_not_mem hy,le_refl]
  have hm : ∀ᶠ j in atTop, (∫ y, g j y)≤C := by
    filter_upwards [hb] with j hj
    unfold g
    rwa [integral_indicator measurableSet_Ioi]
  obtain ⟨y,hy,p,hp,hp'⟩ := YL.height hi' hpos hm 0
  have hq := hp.tendsto_atTop
  let M := (|H y|+1)+(C+2)/(1/2*w n s y*(1-|c|))
  have hi'' : ∀ᶠ j in atTop, probe A K (L (p j)) (D (p j)) 1∈Icc (-M) M := by
    filter_upwards [hq.eventually hw,hq.eventually (hu y hy.1),hq.eventually (hdm y hy.1),
      hq.eventually ((ht y hy.1).eventually_const_lt (by norm_num : (1:ℝ)/2<1)),
      hq.eventually ((hx y hy.1).abs.eventually_lt_const (lt_add_one _))] with j hj hv hm hj' hb'
    have hy' : y∈Ioi (0:ℝ) := hy.1
    have hz : B (p j) y≤C+2 := by simpa only [g,indicator_of_mem hy'] using hp' j
    exact abs_le.mp ((tested_bound ha hv hj.1 hc (hd _) (w_pos _ _ hy.1) hj'.le
      (hm.trans hz) K).trans (add_le_add hb'.le le_rfl))
  obtain ⟨P,_,q,hq',hh⟩ := isCompact_Icc.tendsto_subseq' hi''.frequently
  exact ⟨p ∘ q,P,hp.comp hq',hh⟩

end Planar.BAP

