import CXBLeft
import CXNoise

/-! Tail comparison by subtracting a multiple of the rate-one exponential. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.CX

variable {D : ℝ → ℝ} {a b u c : ℝ}

theorem Pattern.weighted_tail (h : Pattern D a b) (hu : b ≤ u) {t : ℝ} (ht : u < t) :
    (Real.exp (u+1) * D (u+1)) * (Real.exp (-t) * (t-u-1)) ≤ D t * (t-u-1) := by
  have h1 : u+1 ∈ Ioi b := by change b < u+1; linarith
  have h2 : t ∈ Ioi b := hu.trans_lt ht
  have e : D t * (t-u-1) = (Real.exp t * D t) * (Real.exp (-t) * (t-u-1)) := by
    rw [mul_mul_mul_comm, ← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  rw [e]
  rcases le_total (u+1) t with hlt|hlt
  · exact mul_le_mul_of_nonneg_right (h.tail h1 h2 hlt)
      (mul_nonneg (Real.exp_pos _).le (by linarith))
  · exact mul_le_mul_of_nonpos_right (h.tail h2 h1 hlt)
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))

theorem Balanced.tail_cost (hd : Balanced D) (h : Pattern D a b) (hu : b ≤ u) :
    0 ≤ rightCost D 1 u := by
  obtain ⟨hi,he⟩ := tail_moment u
  have hcmp := setIntegral_mono_on (hi.const_mul (Real.exp (u+1) * D (u+1)))
    (hd.cost_int u 1).integrableOn measurableSet_Ioi
    (fun _ ht => h.weighted_tail hu ht)
  rwa [integral_const_mul,he,mul_zero] at hcmp

theorem Balanced.right_cost (hd : Balanced D) (h : Pattern D a b) (hu : b ≤ u)
    (hc : c ≤ 1) : 0 ≤ rightCost D c u := by
  refine (hd.tail_cost h hu).trans ?_
  exact setIntegral_mono_on (hd.cost_int _ _).integrableOn (hd.cost_int _ _).integrableOn
    measurableSet_Ioi fun t ht => mul_le_mul_of_nonneg_left (sub_le_sub_left hc _)
      (h.right t (hu.trans_lt ht))


theorem Balanced.mid_right (hd : Balanced D) (h : Pattern D a b)
    (hl : a ≤ u) (hr : u ≤ b) (hc : c ≤ 1) (hm : 0 ≤ ∫ t in Ioi u, D t) :
    0 ≤ rightCost D c u := by
  have hi := (hd.cost_int b 1).integrableOn (s:=Ioi u)
  have hj := (hd.cost_int b 1).integrableOn (s:=Ioc u b)
  have hk := (hd.cost_int b 1).integrableOn (s:=Ioi b)
  have hdj : Disjoint (Ioc u b) (Ioi b) := disjoint_left.mpr
    (fun _ ht hu' => not_lt_of_ge ht.2 hu')
  have h₁ : 0 ≤ ∫ t in Ioi u, D t * (t-b-1) := by
    rw [← Ioc_union_Ioi_eq_Ioi hr,setIntegral_union hdj measurableSet_Ioi hj hk,
      integral_Ioc_eq_integral_Ioo]
    refine add_nonneg (setIntegral_nonneg measurableSet_Ioo ?_) (hd.tail_cost h le_rfl)
    intro t ht
    exact mul_nonneg_of_nonpos_of_nonpos (h.mid t ⟨hl.trans_lt ht.1,ht.2⟩)
      (by linarith only [ht.2])
  have e (t : ℝ) : D t * (t-u-c) = D t * (t-b-1) + D t * (b+1-u-c) := by ring
  simp_rw [rightCost,e]
  rw [integral_add hi (hd.int.mul_const _).integrableOn,integral_mul_const]
  exact add_nonneg h₁ (mul_nonneg hm (by linarith only [hr,hc]))

theorem Balanced.cost_nonneg (hd : Balanced D) (h : Pattern D a b)
    (hc : c ∈ Icc (0:ℝ) 1) (u : ℝ) : 0 ≤ rightCost D c u := by
  rcases le_total u a with ha|ha
  · exact hd.left_cost h ha hc.1
  rcases le_total b u with hb|hb
  · exact hd.right_cost h hb hc.2
  by_cases hm : 0 ≤ ∫ t in Iio u, D t
  · exact hd.mid_left h ha hb hc.1 hm
  exact hd.mid_right h ha hb hc.2 (by linarith only [hm,hd.mass_forms u])

end Planar.CX

