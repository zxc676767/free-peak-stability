import PlaneGauge

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


open Geometry

/-- The boundary-centred square from the geometric discussion in §8. -/
def square : Set Plane := (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)

theorem square_body : Body square := by
  refine ⟨isCompact_Icc.prod isCompact_Icc, (convex_Icc _ _).prod (convex_Icc _ _), ?_⟩
  rw [area, square, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc]
  norm_num

theorem square_vertex : (0 : Plane) ∈ square := by
  exact ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩

theorem square_dilate {p : Plane} (ha : 0 ≤ a) :
    p ∈ dilate square 0 a ↔
      (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ max p.1 p.2 ≤ a := by
  constructor
  · rintro ⟨⟨x,y⟩,⟨⟨hx,hX⟩,⟨hy,hY⟩⟩,rfl⟩
    simp only [hom,smul_zero,add_zero,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    exact ⟨⟨mul_nonneg ha hx,mul_nonneg ha hy⟩,max_le (mul_le_of_le_one_right ha hX)
      (mul_le_of_le_one_right ha hY)⟩
  · rintro ⟨⟨hx,hy⟩,hm⟩
    obtain ⟨hX,hY⟩ := max_le_iff.mp hm
    rcases ha.eq_or_lt with rfl|hp
    · rw [dilate_zero square_body.nonempty]
      exact Prod.ext (le_antisymm hX hx) (le_antisymm hY hy)
    refine ⟨(p.1/a,p.2/a),⟨⟨div_nonneg hx ha,(div_le_one hp).mpr hX⟩,
      ⟨div_nonneg hy ha,(div_le_one hp).mpr hY⟩⟩,?_⟩
    ext <;> simp [hom,mul_div_cancel₀ _ hp.ne']

theorem square_gauge (p : Plane) :
    radialGauge square 0 p =
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then ENNReal.ofReal (max p.1 p.2) else ∞ := by
  by_cases h : 0 ≤ p.1 ∧ 0 ≤ p.2
  · rw [if_pos h]
    have hm : 0 ≤ max p.1 p.2 := h.1.trans (le_max_left _ _)
    have h₁ := (radialGauge_le_iff (x := p) square_body square_vertex hm).mpr
      ((square_dilate hm).mpr ⟨h,le_rfl⟩)
    have hf := ne_of_lt (h₁.trans_lt ENNReal.ofReal_lt_top)
    have h₂ := (radialGauge_le_iff (x := p) square_body square_vertex
      (ENNReal.toReal_nonneg (a := radialGauge square 0 p))).mp
      (le_of_eq (ENNReal.ofReal_toReal hf).symm)
    apply le_antisymm h₁
    exact (ENNReal.ofReal_le_ofReal ((square_dilate ENNReal.toReal_nonneg).mp h₂).2).trans_eq
      (ENNReal.ofReal_toReal hf)
  · rw [if_neg h,radialGauge,if_neg]
    rintro ⟨s,hs,hp⟩
    exact h ((square_dilate hs.le).mp hp).1

theorem square_counterexample :
    (0:Plane) ∈ {p | radialGauge square 0 p < 1} ∧
    (0:Plane) ∉ interior square ∧
    {p | radialGauge square 0 p < 1} ≠ interior square := by
  have h₁ : (0:Plane) ∈ {p | radialGauge square 0 p < 1} := by simp [square_gauge]
  have h₂ : (0:Plane) ∉ interior square := by
    rw [square, interior_prod_eq, interior_Icc]
    exact fun h => lt_irrefl (0:ℝ) h.1.1
  exact ⟨h₁,h₂,fun e => h₂ (e ▸ h₁)⟩

end Planar.JX
