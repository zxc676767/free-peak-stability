import BBLResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBI
open BBK
variable {ε η c d x y z : ℝ}

theorem cross (hy : 0<y) (hz : 0<z) (h : 1/y + 2/(3*z)=2/3)
    (h₁ : A (29/10) < B (29/14)) (h₂ : B 2 < A 3)
    (hc : A y=B z) : y∈Icc (29/10:ℝ) 3 ∧ z∈Icc (2:ℝ) (29/14) := by
  obtain ⟨ha,hb⟩ := BBL.mono
  have h₀ : 1/y + 2/3*(1/z) = 2/3 := by convert h using 1;ring
  have low : 29/10≤y := by
    by_contra! h'
    have h₃ := ha (show y∈Ioi (0:ℝ) from hy) (by norm_num) h'
    have h₄ : 29/14≤z := by
      by_contra! h''
      linarith only [h₀,one_div_lt_one_div_of_lt hy h',one_div_lt_one_div_of_lt hz h'']
    have h₅ := hb.monotoneOn (by norm_num) (show z∈Ioi (0:ℝ) from hz) h₄
    linarith
  have high : y≤3 := by
    by_contra! h'
    have h₃ := ha (by norm_num) (show y∈Ioi (0:ℝ) from hy) h'
    have h₄ : z≤2 := by
      by_contra! h''
      linarith only [h₀,one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<3) h',
        one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<2) h'']
    have h₅ := hb.monotoneOn (show z∈Ioi (0:ℝ) from hz) (by norm_num) h₄
    linarith
  refine ⟨⟨low,high⟩,?_,?_⟩
  · by_contra! h'
    linarith only [h₀,one_div_le_one_div_of_le hy high,one_div_lt_one_div_of_lt hz h']
  by_contra! h'
  linarith only [h₀,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<29/10) low,
    one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<29/14) h']

theorem opp (hx : 0<x) (hy : y∈Icc (29/10:ℝ) 3)
    (h₃ : 6-A (29/10)<A (23/5)) (h₄ : A 3<3) (he : A x+A y=6) :
    x∈Icc (29/10:ℝ) (23/5) := by
  have h := BBL.mono.1
  have h₁ : y ∈ Ioi (0:ℝ) := (by norm_num : (0:ℝ)<29/10).trans_le hy.1
  have h₂ : x ∈ Ioi (0:ℝ) := hx
  constructor
  · by_contra! h'
    linarith only [h₄,he,h h₂ (show (3:ℝ)∈Ioi 0 by norm_num) (h'.trans_le (by norm_num)),
      h.monotoneOn h₁ (by norm_num) hy.2]
  by_contra! h'
  linarith only [he,h₃,h (by norm_num) h₂ h',h.monotoneOn (by norm_num) h₁ hy.1]

end Planar.BBI
