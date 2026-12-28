import NDHeightBounds

/-! Geometric proof of concavity directly for the probability radius. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Dimension
variable {n : ℕ} {s t : ℝ} {f : Space n → ℝ}
variable {x y a b : ℝ}

def height_set (s : ℝ) (f : Space n → ℝ) (t : ℝ) := g s f ⁻¹' Ici t

theorem Density.height_set_eq (h : Density s f) (hs : 0 < s) (ht : 0 < t) :
    height_set s f t = {u | t^(s⁻¹) * M f ≤ f u} := by
  ext u
  have hp := (h.M_eq hs).1
  have hn := mul_pos (Real.rpow_pos_of_pos ht (s⁻¹)) hp
  change t ≤ (f u)^s/(M f)^s ↔ t^(s⁻¹) * M f ≤ f u
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hp _),← Real.rpow_le_rpow_iff hn.le
    (h.nonneg u) hs,Real.mul_rpow (Real.rpow_nonneg ht.le _) hp.le,
    Real.rpow_inv_rpow ht.le hs.ne']

theorem Density.height_set_body (h : Density s f) (hs : 0 < s) (ht : 0 < t) :
    IsCompact (height_set s f t) ∧ Convex ℝ (height_set s f t) ∧
      height_set s f t ⊆ positive f := by
  rw [h.height_set_eq hs ht]
  have hn := mul_pos (Real.rpow_pos_of_pos ht (s⁻¹)) (h.M_eq hs).1
  exact ⟨(ND.of_density hs h).compact_ge hn,(ND.of_density hs h).convex_ge hn,
    fun _ hx => hn.trans_le hx⟩

theorem Density.height_set_mass (h : Density s f) (hs : 0 < s) (ht : 0 < t) :
    (law s f).real (Ici t) = volume.real (height_set s f t) / area (positive f) := by
  have hm : MeasurableSet (positive f) := measurableSet_lt measurable_const h.usc.measurable
  have hi : g s f ⁻¹' Ici t ⊆ positive f := (h.height_set_body hs ht).2.2
  rw [law,map_measureReal_apply h.g_meas measurableSet_Ici,uniform,Measure.real,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' hm,inter_eq_left.mpr hi,
    ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm,← div_eq_mul_inv]
  rfl

theorem Density.height_set_pos (h : Density s f) (hs : 0 < s) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < volume.real (height_set s f t) := by
  have hp := (pow_pos (sub_pos.mpr ht.2) n).trans_le (h.tail hs ht).1
  rw [h.height_set_mass hs ht.1] at hp
  rwa [lt_div_iff₀ (h.area_pos hs),zero_mul] at hp

theorem Density.height_set_mix (h : Density s f) (hs : 0 < s)
    (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    ∀ u ∈ height_set s f x, ∀ v ∈ height_set s f y,
      a • u + b • v ∈ height_set s f (a*x+b*y) := by
  intro u hu v hv
  have hm := Real.rpow_pos_of_pos (h.M_eq hs).1 s
  have hl := h.concave.2 ((h.height_set_body hs hx).2.2 hu)
    ((h.height_set_body hs hy).2.2 hv) ha hb he
  simp only [smul_eq_mul] at hl
  apply (le_div_iff₀ hm).mpr
  rw [add_mul,mul_assoc,mul_assoc]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left ((le_div_iff₀ hm).mp hu) ha)
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ hm).mp hv) hb)) hl

theorem Density.D_formula (h : Density s f) (hs : 0 < s) (ht : 0 < t) :
    D s f t = (volume.real (height_set s f t))^(1/(n:ℝ)) /
      (area (positive f))^(1/(n:ℝ)) := by
  rw [D,h.height_set_mass hs ht,Real.div_rpow measureReal_nonneg (h.area_pos hs).le]

theorem Density.D_concave (h : Density s f) (hs : 0 < s) (hn : 0 < n) :
    ConcaveOn ℝ (Ioo (0:ℝ) 1) (D s f) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb he
  have hz : 0 < a*x+b*y := ND.weight_pos hx.1 hy.1 ha hb he
  obtain ⟨h₁,v₁,_⟩ := h.height_set_body hs hx.1
  obtain ⟨h₂,v₂,_⟩ := h.height_set_body hs hy.1
  obtain ⟨h₃,v₃,_⟩ := h.height_set_body hs hz
  have hbm := ND.bm hn h₁ h₂ h₃ v₁ v₂ v₃ (h.height_set_pos hs hx) (h.height_set_pos hs hy)
    ha hb he (h.height_set_mix hs hx.1 hy.1 ha hb he)
  simp only [smul_eq_mul]
  rw [h.D_formula hs hx.1,h.D_formula hs hy.1,h.D_formula hs hz,← mul_div_assoc,
    ← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hbm (Real.rpow_nonneg (h.area_pos hs).le _)

end Planar.Dimension