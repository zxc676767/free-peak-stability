import PRRoof

/-! Inverse interpolation in transformed time. Approaching the log levels
from above includes points on a plateau at the maximum. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.PR
open Ref CX
variable {s : ℝ} {F : ℝ → ℝ}
open Dimension
variable {n : ℕ} {m a b u v : ℝ} {x y : Space n}

theorem blend_time (s : ℝ) (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a+b=1) : ∃ t > 0, a*T s u + b*T s v = T s t := by
  let l := min u v
  let r := max u v
  have hp : 0 < l := lt_min hu hv
  have hl : l ≤ r := (min_le_left _ _).trans (le_max_left _ _)
  have h₁ := (T_strict s).monotone (show l ≤ u from min_le_left _ _)
  have h₂ := (T_strict s).monotone (show l ≤ v from min_le_right _ _)
  have h₃ := (T_strict s).monotone (show u ≤ r from le_max_left _ _)
  have h₄ := (T_strict s).monotone (show v ≤ r from le_max_right _ _)
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc hl (T_continuous s).continuousOn
    (show a*T s u+b*T s v ∈ Icc (T s l) (T s r) from
      (convex_Icc _ _) ⟨h₁,h₃⟩ ⟨h₂,h₄⟩ ha hb he)
  exact ⟨t,hp.trans_le ht.1,et.symm⟩

theorem interpolate (hm : 0 < m) (h : Arc s F) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hu : 0 < u) (hv : 0 < v) (hx : m*Real.exp (-u) ≤ roof m F x)
    (hy : m*Real.exp (-v) ≤ roof m F y) :
    0 < roof m F (a • x + b • y) ∧
    T s (Real.log (m / roof m F (a • x + b • y))) ≤ a*T s u + b*T s v := by
  obtain ⟨t,ht,et⟩ := blend_time s hu hv ha hb he
  have h₁ := (roof_level hm h hu).mp hx
  have h₂ := (roof_level hm h hv).mp hy
  have hh : m*Real.exp (-t) ≤ roof m F (a • x + b • y) := by
    apply (roof_level hm h ht).mpr
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
      (mul_le_mul_of_nonneg_left h₂ hb)).trans (h.chord _ _ _ _ _ hu hv ht ha hb he et)
  have hp := (mul_pos hm (Real.exp_pos _)).trans_le hh
  exact ⟨hp,((T_strict s).monotone ((log_level hm hp t).mp hh)).trans_eq et.symm⟩

theorem peak_join (hm : 0 < m) (h : Arc s F) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hx : 0 < roof m F x) (hy : 0 < roof m F y) :
    0 < roof m F (a • x + b • y) ∧
    T s (Real.log (m / roof m F (a • x + b • y))) ≤
      a*T s (Real.log (m / roof m F x)) + b*T s (Real.log (m / roof m F y)) := by
  let u := Real.log (m / roof m F x)
  let v := Real.log (m / roof m F y)
  have hu : 0 ≤ u := Real.log_nonneg ((one_le_div hx).mpr (roof_max hm F x).2)
  have hv : 0 ≤ v := Real.log_nonneg ((one_le_div hy).mpr (roof_max hm F y).2)
  have h₀ (δ : ℝ) (hδ : 0 < δ) :=
    interpolate hm h ha hb he (add_pos_of_nonneg_of_pos hu hδ)
      (add_pos_of_nonneg_of_pos hv hδ)
      ((log_level hm hx _).mpr (le_add_of_nonneg_right hδ.le))
      ((log_level hm hy _).mpr (le_add_of_nonneg_right hδ.le))
  have hc : Continuous (fun δ => a*T s (u+δ)+b*T s (v+δ)) :=
    (continuous_const.mul ((T_continuous s).comp (continuous_const.add continuous_id))).add
      (continuous_const.mul ((T_continuous s).comp (continuous_const.add continuous_id)))
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  simp only [add_zero] at ht
  refine ⟨(h₀ 1 zero_lt_one).1,ge_of_tendsto ht ?_⟩
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (h₀ δ hδ).2

theorem roof_cost (hm : 0 < m) (h : Arc s F) :
    ConvexOn ℝ (positive (roof m F : Space n → ℝ)) (fun x => T s (-Real.log (roof m F x))) := by
  refine ⟨fun _ hx _ hy _ _ ha hb he => (peak_join hm h ha hb he hx hy).1,?_⟩
  intro x hx y hy a b ha hb he
  have ht (w : Space n) (hw : 0 < roof m F w) :
      T s (Real.log (m/roof m F w)) =
      T s (Real.log m)+Real.exp (-s*Real.log m)*T s (-Real.log (roof m F w)) := by
    rw [Real.log_div hm.ne' hw.ne',sub_eq_add_neg,T_add]
  obtain ⟨hp,hg⟩ := peak_join hm h ha hb he hx hy
  rw [ht x hx,ht y hy,ht _ hp] at hg
  simp only [smul_eq_mul]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-s*Real.log m))
  linarith only [hg,congrArg (fun r => r*T s (Real.log m)) he]

end Planar.PR