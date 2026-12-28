import IGMMax
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IGM
open Dimension ND NP NJ OP OQ BL HG QC YH IDE
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {s b c : ℝ} {x : Space n} {C D : Set (Dir n)}
variable {p u v : Space n}
open ICW

theorem cap (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (p : Space n)
    {M : ℝ} (hM : ∀ c∈Ioo (-1:ℝ) 1, ICZ.priceStar n s c ≤ M) (b : ℝ) (x : Space n) :
    peak s K F p ≤ QC.cost K F b x * M := by
  let C := supportMask K p
  let R := YJ.residual K F b x
  have hc := (mask_compact h.interior h.body p).measurableSet
  refine (joint_le h hn hs hc b x).trans ?_
  have hP := YJ.plus_nn (σ n) R
  have hQ := YJ.minus_nn ((σ n).restrict Cᶜ) R
  have hZ := YJ.minus_nn ((σ n).restrict C) R
  obtain ⟨c,hd,hb⟩ := balance_exists hn hs hP hQ hZ
  rw [fit,IDE.value,score_eq hn hs hP hQ hZ hd hb,←YJ.sum_mass h]
  have ht (c) (hh : c∈Ioo (-1:ℝ) 1) := (IDE.premium hn hs hh).le.trans (hM _ hh)
  have ha := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ht c hd) hP)
    (mul_le_mul_of_nonneg_left (ht _ (YJ.flip hd)) hQ))
    (mul_le_mul_of_nonneg_left (hM _ (YJ.flip hd)) hZ)
  erw [←add_mul,←add_mul,add_assoc (YJ.plus (σ n) R) (YJ.minus ((σ n).restrict Cᶜ) R) _,IDE.split (YJ.residual_int h b x) hc] at ha
  exact ha

variable [Nontrivial (Space n)]

theorem envelope (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (p : Space n)
    {M : ℝ} (hM : ∀ c∈Ioo (-1:ℝ) 1, ICZ.priceStar n s c ≤ M) :
    0≤YJ.joint s K F ∧ YJ.joint s K F ≤ peak s K F p ∧
      peak s K F p ≤ YJ.joint s K F * (M/price n s 0) := by
  obtain ⟨b,x,hx⟩ := YJ.attained h hs
  have hp := price_pos h.pos hs YJ.zero_mem
  have hM' := hp.trans_le ((IDE.premium hn hs YJ.zero_mem).le.trans (hM _ YJ.zero_mem))
  have hl := (YJ.fit_lower h hs b x).trans_eq hx
  refine ⟨?_,(premium h hn hs p).1,(cap h hn hs p hM b x).trans ?_⟩
  · rw [←YJ.sum_mass h] at hl
    exact (mul_nonneg (add_nonneg (YJ.plus_nn _ _) (YJ.minus_nn _ _)) hp.le).trans hl
  · rw [←mul_div_assoc,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hl hM'.le]
end Planar.IGM