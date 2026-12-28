import OKBlade

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f g : ℝ → ℝ} {e : ℝ} {D : Set E}
def tail (k b e : ℝ) := k*(e*(1+k)+b)
def thick (t γ k : ℝ) := t+γ*k*(t+1)
def oneSide (b e t : ℝ) := ∫ r, max (e*(t*r)-b) 0 ∂LB.unit

theorem wedge_bound (hm : MeasurableSet D) (hd : volume D ≠ ∞)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x∈D, x 1 ∈ Icc 0 (thick t γ k) ∧ x 0 ∈ Icc (f (x 1)) (g (x 1)))
    (heq : ∀ p, g p-f p=γ*(e*p-b))
    (hγ : γ∈Icc (0:ℝ) 1) (ht : 0≤t) (hk : 0≤k) :
    volume.real D ≤ γ*t*oneSide b e t + γ^2*tail k |b| |e| *(t+1)^2 := by
  have hp := hγ.1
  let l := fun p => max (g p-f p) 0
  have hl : Continuous l := (hg.sub hf).max continuous_const
  let T := thick t γ k
  let B := ( |e| *(1+k)+|b|)*(t+1)
  have h₁ : t≤T := le_add_of_nonneg_right (by positivity)
  have h₂ : T ≤ (1+k)*(t+1) := by
    unfold T thick
    linarith only [mul_le_mul_of_nonneg_right hγ.2 (show 0≤k*(t+1) by positivity)]
  have h₃ : (∫ p in t..T, l p) ≤ ∫ _ in t..T, γ*B := by
    refine intervalIntegral.integral_mono_on h₁ (hl.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..) ?_
    intro p hp'
    have h₄ : e*p-b ≤ B := by
      have hz := ht.trans hp'.1
      have hw := mul_le_mul (le_abs_self e) (hp'.2.trans h₂) hz (abs_nonneg _)
      unfold B
      linarith only [hw,neg_le_abs b,mul_nonneg (abs_nonneg b) ht]
    unfold l
    rw [heq]
    exact max_le (mul_le_mul_of_nonneg_left h₄ hp) (by unfold B;positivity)
  have h₄ : (∫ p in (0:ℝ)..t, l p) = γ*t*oneSide b e t := by
    have hx := intervalIntegral.smul_integral_comp_mul_left
      (a:=(0:ℝ)) (b:=(1:ℝ)) l t
    rw [smul_eq_mul,mul_zero,mul_one] at hx
    rw [← hx,intervalIntegral.integral_of_le zero_le_one]
    have he (r : ℝ) : l (t*r) = γ*max (e*(t*r)-b) 0 := by
      unfold l
      rw [heq,mul_max_of_nonneg _ _ hp,mul_zero]
    simp_rw [he,integral_const_mul]
    unfold oneSide LB.unit JW.unit
    ring
  refine (fiber_bound hm hd hf hg h).trans ?_
  change (∫ p in Ioc 0 T, l p) ≤ _
  rw [← intervalIntegral.integral_of_le (ht.trans h₁),
    ← intervalIntegral.integral_add_adjacent_intervals (hl.intervalIntegrable 0 t)
      (hl.intervalIntegrable t T),h₄]
  refine add_le_add le_rfl (h₃.trans_eq ?_)
  rw [intervalIntegral.integral_const,smul_eq_mul]
  unfold B T thick tail
  ring

theorem diff_cover {A B D : Set E} (ha : volume A ≠ ∞) :
    volume.real (A \ B) ≤ volume.real (A \ D) + volume.real ((A \ B) ∩ D) := by
  refine le_trans (measureReal_mono ?_ ?_) (measureReal_union_le _ _)
  · exact fun x hx => or_iff_not_imp_left.mpr fun h => ⟨hx,by
      by_contra hn;exact h ⟨hx.1,hn⟩⟩
  · exact measure_ne_top_of_subset (union_subset diff_subset
      (inter_subset_left.trans diff_subset)) ha

end Planar.OK
