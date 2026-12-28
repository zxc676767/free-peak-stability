import NLRoof

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NL
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}

theorem blend_time (s : ℝ) (hu : 0≤u) (hv : 0≤v) (ha : 0≤a) (hb : 0≤b)
    (he : a+b=1) : ∃ t≥0, a*T s u + b*T s v = T s t := by
  let l := min u v
  let r := max u v
  have hp : 0≤l := le_min hu hv
  have hl : l ≤ r := (min_le_left _ _).trans (le_max_left _ _)
  have h₁ := (T_strict s).monotone (show l ≤ u from min_le_left _ _)
  have h₂ := (T_strict s).monotone (show l ≤ v from min_le_right _ _)
  have h₃ := (T_strict s).monotone (show u ≤ r from le_max_left _ _)
  have h₄ := (T_strict s).monotone (show v ≤ r from le_max_right _ _)
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc hl (T_continuous s).continuousOn
    (show a*T s u+b*T s v ∈ Icc (T s l) (T s r) from
      (convex_Icc _ _) ⟨h₁,h₃⟩ ⟨h₂,h₄⟩ ha hb he)
  exact ⟨t,hp.trans ht.1,et.symm⟩

theorem roof_join (h : Flow K) (hm : 0<m) (ha : 0≤a) (hb : 0≤b) (he : a+b=1)
    (hp : 0<roof s m K p) (hq : 0<roof s m K q) :
    0<roof s m K (a • p + b • q) ∧
    T s (Real.log (m / roof s m K (a • p + b • q))) ≤
      a*T s (Real.log (m / roof s m K p)) + b*T s (Real.log (m / roof s m K q)) := by
  let u := Real.log (m / roof s m K p)
  let v := Real.log (m / roof s m K q)
  have hu : 0≤u := Real.log_nonneg ((one_le_div hp).mpr (roof_max hm s K p).2)
  have hv : 0≤v := Real.log_nonneg ((one_le_div hq).mpr (roof_max hm s K q).2)
  obtain ⟨t,ht,et⟩ := blend_time s hu hv ha hb he
  have h₁ := (roof_iff h hm hu).mp ((PR.log_level hm hp u).mpr le_rfl)
  have h₂ := (roof_iff h hm hv).mp ((PR.log_level hm hq v).mpr le_rfl)
  have hh : m*Real.exp (-t) ≤ roof s m K (a • p + b • q) := by
    rw [roof_iff h hm ht,← et]
    exact h.mix h₁ h₂ ha hb he
  have hp' := (mul_pos hm (Real.exp_pos _)).trans_le hh
  exact ⟨hp',((T_strict s).monotone ((PR.log_level hm hp' t).mp hh)).trans_eq et.symm⟩

theorem roof_cost (h : Flow K) (hm : 0<m) (s : ℝ) :
    ConvexOn ℝ (positive (roof s m K)) (fun x => T s (-Real.log (roof s m K x))) := by
  refine ⟨fun _ hx _ hy _ _ ha hb he => (roof_join h hm ha hb he hx hy).1,?_⟩
  intro x hx y hy a b ha hb he
  have ht (w : Space n) (hw : 0 < roof s m K w) :
      T s (Real.log (m/roof s m K w)) =
      T s (Real.log m)+Real.exp (-s*Real.log m)*T s (-Real.log (roof s m K w)) := by
    rw [Real.log_div hm.ne' hw.ne',sub_eq_add_neg,T_add]
  obtain ⟨hp,hg⟩ := roof_join h hm ha hb he hx hy
  rw [ht x hx,ht y hy,ht _ hp] at hg
  simp only [smul_eq_mul]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-s*Real.log m))
  linarith only [hg,congrArg (fun r => r*T s (Real.log m)) he]

end Planar.NL
