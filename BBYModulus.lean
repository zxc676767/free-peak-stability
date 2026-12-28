import BBYUnique
import YFExact
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Ref XT YH ICZ
variable {n : ℕ} {s r t c x y ξ : ℝ}


variable {δ : ℝ}

def oscillation (n : ℕ) (s c δ : ℝ) :=
  (a n s (c-δ)-a n s (c+δ)) + (aStar n s (c-δ)-aStar n s (c+δ))

def distance (n : ℕ) (s c r t : ℝ) :=
  |r-a n s c| + |slope n t-aStar n s c|

def excess (n : ℕ) (s r t : ℝ) :=
  2*max (pos n s r t) (neg n s r t)/FG.J n s 0 - IDE.score n s 0 1 1

theorem oscillation_zero (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    Tendsto (oscillation n s c) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h₀ : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun d : ℝ => c-d) (𝓝[>] 0) (𝓝 c) := by simpa using h₀.const_sub c
  have hr : Tendsto (fun d : ℝ => c+d) (𝓝[>] 0) (𝓝 c) := by simpa using h₀.const_add c
  have ha := (a_contAt hs hc).tendsto
  have hb := ((IDE.star_cont hn hs).continuousAt (isOpen_Ioo.mem_nhds hc)).tendsto
  simpa only [Function.comp_def,sub_self,add_zero] using
    ((ha.comp hl).sub (ha.comp hr)).add ((hb.comp hl).sub (hb.comp hr))

theorem charge (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (r : ℝ) (ht : 0<t) :
    excess n s r t = cost n s r t + |shift n s r t| - IDE.score n s 0 1 1 := by
  have hJ := FG.J_pos hs
  obtain ⟨_,_,h₁,h₂⟩ := split hn hs r ht
  rw [excess,h₁,h₂]
  rcases le_total 0 (shift n s r t) with h|h
  · rw [abs_of_nonneg h,max_eq_left (by linarith only [mul_nonneg h hJ.le])]
    field_simp
  rw [abs_of_nonpos h,max_eq_right (by linarith only [mul_nonpos_of_nonpos_of_nonneg h hJ.le])]
  field_simp
  ring

theorem stability (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hb : IDE.Balance n s c 0 1 1) (r : ℝ) (ht : 0<t)
    (hδ : 0<δ) (hl : -c-δ∈Ioo (-1:ℝ) 1) (hr : -c+δ∈Ioo (-1:ℝ) 1) :
    δ*distance n s (-c) r t ≤ excess n s r t + δ*oscillation n s (-c) δ := by
  have hd := YJ.flip hc
  have ha := YF.scalar_stability (by omega) hs hd hδ hl hr 1 (r-q n s)
  have hB := YF.scalar_stability (by omega) (reduced_pos hn hs) hd hδ hl hr
    (factor n s) (slope n t-q n s)
  have hf := (factor_pos hn hs).le
  simp only [YJ.profile,YJ.bill,max_eq_left zero_le_one,max_eq_right (neg_nonpos.mpr zero_le_one),
    max_eq_left hf,max_eq_right (neg_nonpos.mpr hf),zero_mul,sub_zero,add_zero,one_mul,
    mul_sub,ICZ.mean_eq hn hs,sub_sub_sub_cancel_right] at ha hB
  have h₀ : (-c)*shift n s r t ≤ |shift n s r t| := by
    rcases le_total 0 (shift n s r t) with h|h
    · exact (mul_le_of_le_one_left h hd.2.le).trans (le_abs_self _)
    rw [abs_of_nonpos h]
    simpa only [neg_one_mul] using mul_le_mul_of_nonpos_right hd.1.le h
  rw [charge hn hs r ht,IDE.score_eq hn hs le_rfl zero_le_one zero_le_one hc hb]
  unfold distance oscillation aStar cost IDE.payoff priceStar
  unfold shift at h₀ ⊢
  linarith only [ha,hB,h₀]

end Planar.BBY
