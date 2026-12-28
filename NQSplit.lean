import NQResult

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NQ
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}
variable {F G : ℝ → ℝ} {l d k : ℝ}

theorem far (h : u<v) (hr : 0≤r) (h₁ : r≤|x-u|) (h₂ : r≤|x-v|) :
    r ≤ 2/(v-u) * |JS.q u v x| := by
  have ht : v-u ≤ |x-u|+|x-v| := by
    have hz := abs_sub_le v x u
    rw [abs_sub_comm v x] at hz
    linarith only [hz,le_abs_self (v-u)]
  rw [JS.q,abs_mul,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr h)]
  linarith only [mul_le_mul_of_nonneg_left ht hr,mul_le_mul_of_nonneg_right h₁
    (abs_nonneg (x-v)),mul_le_mul_of_nonneg_right h₂ (abs_nonneg (x-u))]

theorem split {L : ℝ} (h : u<v) (hr : 0<r) (hL : 0≤L)
    (hF : IntegrableOn F (Ioi 0)) (hn : ∀ x, 0≤F x)
    (hi : IntegrableOn (fun x => F x*|JS.q u v x|) (Ioi 0))
    (he : ∀ x, |x-u|≤r ∨ |x-v|≤r → F x ≤ L) :
    r * (∫ x in Ioi (0:ℝ), F x) ≤
      4*r*(r*L) + 2/(v-u)*(∫ x in Ioi (0:ℝ), F x*|JS.q u v x|) := by
  let E := Icc (u-r) (u+r) ∪ Icc (v-r) (v+r)
  have hc : IsCompact E := isCompact_Icc.union isCompact_Icc
  have hE : volume.real E ≤ 4*r := by
    apply (measureReal_union_le _ _).trans
    rw [Real.volume_real_Icc,Real.volume_real_Icc,max_eq_left (by linarith),
      max_eq_left (by linarith)]
    linarith
  let G := E.indicator (fun _ => r*L)
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hm : μ E ≠ ∞ := (lt_of_le_of_lt
    (Measure.restrict_le_self (s:=Ioi 0) (μ:=volume) E) hc.measure_lt_top).ne
  have hG : Integrable G μ := (integrable_indicator_iff hc.measurableSet).mpr
    (integrableOn_const.mpr (Or.inr hm.lt_top))
  have hB : 0<2/(v-u) := div_pos (by norm_num) (sub_pos.mpr h)
  have hw : r*(∫ x, F x ∂μ) ≤ (∫ x, G x ∂μ) + 2/(v-u)*(∫ x, F x*|JS.q u v x| ∂μ) := by
    rw [←integral_const_mul,← integral_const_mul,← integral_add hG (hi.const_mul _)]
    apply integral_mono (hF.const_mul _) (hG.add (hi.const_mul _))
    intro x
    have hx : x∈E ↔ |x-u|≤r ∨ |x-v|≤r := by
      simp only [E,mem_union,mem_Icc,abs_le]
      constructor
      · rintro (h|h)
        · exact Or.inl ⟨by linarith,by linarith⟩
        exact Or.inr ⟨by linarith,by linarith⟩
      rintro (h|h)
      · exact Or.inl ⟨by linarith,by linarith⟩
      exact Or.inr ⟨by linarith,by linarith⟩
    simp only [Pi.add_apply]
    by_cases hp : x∈E
    · rw [show G x=r*L from indicator_of_mem hp _]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (he _ (hx.mp hp)) hr.le)
        (mul_nonneg hB.le (mul_nonneg (hn _) (abs_nonneg _)))
    rw [show G x=0 from indicator_of_not_mem hp _,zero_add]
    have hz := not_or.mp (mt hx.mpr hp)
    exact (mul_le_mul_of_nonneg_right
      (far h hr.le (le_of_not_ge hz.1) (le_of_not_ge hz.2)) (hn x)).trans_eq (by ring)
  refine hw.trans (add_le_add ?_ le_rfl)
  rw [show (∫ x, G x ∂μ) = μ.real E * (r*L) from integral_indicator_const _ hc.measurableSet]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hr.le hL)
  unfold μ
  rw [measureReal_restrict_apply hc.measurableSet]
  exact (measureReal_mono inter_subset_left hc.measure_lt_top.ne).trans hE

end Planar.NQ
