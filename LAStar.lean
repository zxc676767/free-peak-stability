import LABudget

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LA
open Dimension ND BP Ref CX JS JGTV
variable {s u v a b x y t l r c d e : ℝ} {z : Space 2} {f : Space 2 → ℝ}

/-- Uniform sharp bound on an entire compact window of pairs. It applies to
every lower bound on the pair energies, with arbitrary spatial centers. -/
theorem budget_window (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (hr : 1<r) :
    ∃ a b, 0<a ∧ a≤u ∧ v≤b ∧
    ∀ᶠ f in near 2 s, ∀ z e, (∀ x y, Star u v a b x y →
      e*(w s (offsetF s u v f) x-w s (offsetF s u v f) y)^2 ≤
        defect (H s u v f z x) (H s u v f z y)) → e ≤ r*mismatch s u v f := by
  have hu := T_pos s h.lo
  have hv := T_pos s (h.lo.trans h.hi)
  let R := normC 2 s/(T s u*T s v)
  have hR : 0<R := div_pos (tilted_exact hs).1 (mul_pos hu hv)
  have hp : 0<r*R := mul_pos (zero_lt_one.trans hr) hR
  obtain ⟨hi,he⟩ := kernel_integral hs h
  have hx : 1/(r*R) < ∫ x in Ioi (0:ℝ), kernel s u v x := by
    rw [div_lt_iff₀ hp,he,show T s u*T s v*moment 2 (T s) 0*(r*R)=r by
      unfold R
      field_simp
      linear_combination (T s u*T s v*r)*(ref_mass hs)]
    exact hr
  obtain ⟨a,b,ha,hl,hh,hp'⟩ := window hi h.lo v hx
  have ht := (gain_limit hs h).mul_const (∫ x in Icc a b, kernel s u v x)
  have hd : 1/r < R*(∫ x in Icc a b, kernel s u v x) := by
    rw [div_lt_iff₀ (zero_lt_one.trans hr)]
    linarith only [(div_lt_iff₀ hp).mp hp']
  refine ⟨a,b,ha,hl,hh,?_⟩
  filter_upwards [near_data 2 s,near_cross (by decide) hs h,
    ht.eventually (eventually_gt_nhds hd)] with f hf hc he
  intro z e hE
  have hn : 0≤mismatch s u v f := delta_nn _ _ _ _ _
  rcases le_or_gt e 0 with hd'|hd'
  · exact hd'.trans (mul_nonneg (zero_lt_one.trans hr).le hn)
  have hb := budget hs h hf.1 hc.1 hc.2.1 ha hl hh hE
  have hf' := mul_le_mul_of_nonneg_right he.le hd'.le
  rw [one_div,inv_mul_le_iff₀ (zero_lt_one.trans hr)] at hf'
  exact hf'.trans (mul_le_mul_of_nonneg_left (by linarith only [hb]) (zero_lt_one.trans hr).le)

/-- There is a separated pair, one of whose levels is a reference root. -/
theorem star_bound (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (hr : 1<r) :
    ∃ a b, 0<a ∧ a≤u ∧ v≤b ∧
    ∀ᶠ f in near 2 s, ∀ z, ∃ x y, Star u v a b x y ∧
      defect (H s u v f z x) (H s u v f z y) <
      r*V.errorV s f*(w s (offsetF s u v f) x-w s (offsetF s u v f) y)^2 := by
  obtain ⟨l,hl,hlr⟩ := exists_between hr
  have hl' := zero_lt_one.trans hl
  obtain ⟨a,b,ha,hu,hv,hw⟩ := budget_window hs h hl
  refine ⟨a,b,ha,hu,hv,?_⟩
  have hd : 0<(r-l)/(2*l) := by have hr' := sub_pos.mpr hlr; positivity
  filter_upwards [near_data 2 s,hw,cap hs h hd] with f hf h₁ h₂
  intro z
  by_contra! hn
  have he := (h₁ z _ hn).trans (mul_le_mul_of_nonneg_left h₂ hl'.le)
  rw [← mul_assoc] at he
  have hint := le_of_mul_le_mul_right he hf.2
  rw [show l*(1+(r-l)/(2*l))=(r+l)/2 by field_simp; ring] at hint
  linarith only [hint,hlr]

end Planar.LA
