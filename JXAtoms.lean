import JXDensity

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {r q : ℝ}

theorem reciprocal_density (hs : ∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hb : c * (1-a) ≤ 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = c * hinge a t) :
    μ = mixed a (1-c*(1-a)) (fun t => c*a/t^2) := by
  have hpos (t : ℝ) (ht : t ∈ Icc a 1) : 0 < t := ha.1.trans_le ht.1
  refine mixed_eq (F:=fun t => c*(1-a/t)) ha.2.le ?_ ?_ ?_ (sub_nonneg.mpr hb)
    (by ring) (by simp [ha.1.ne']) (hs.mono fun _ hy => hy.2) ?_
  · exact continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (hpos _ ht).ne')
  · intro t ht
    exact div_nonneg (mul_pos hc ha.1).le (sq_nonneg _)
  · intro t ht
    have hd := ((hasDerivAt_const t a).div (hasDerivAt_id' t) (hpos t ht).ne').const_sub 1
    convert hd.const_mul c using 1
    ring
  · intro t ht
    rcases ht.2.eq_or_lt with rfl|hlt
    · simpa using cdfL_scale_one ha he
    rw [he t ⟨hpos t ht,hlt⟩,hinge,max_eq_left (sub_nonneg.mpr ((div_le_one
      (hpos t ht)).mpr ht.1))]

theorem aux_density_iff (hs : ∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) 1)
    (hq : 0 < q) (hh : 0 < momH μ q) :
    momW μ q = sharpC q * momH μ q ^ 2 ↔
    ∃ c : ℝ, 0 < c ∧ c * (1-xi q) ≤ 1 ∧
      μ = mixed (xi q) (1-c*(1-xi q)) (fun t => c*xi q/t^2) := by
  rw [aux_equality hs hq,or_iff_right (show ¬ ∀ᵐ t ∂μ, t = 0 ∨ t = 1 from
    fun h => hh.ne' ((momH_eq_zero_iff hs hq).mpr h))]
  constructor
  · rintro ⟨c,hc,hb,he⟩
    exact ⟨c,hc,hb,reciprocal_density hs (xi_mem hq) hc hb he⟩
  · rintro ⟨c,hc,hb,he⟩
    obtain ⟨ν,hν,hS,he'⟩ := scaled_hinge_law (xi_mem hq) hc hb
    have heq := he.trans (reciprocal_density hS (xi_mem hq) hc hb he').symm
    exact ⟨c,hc,hb,heq.symm ▸ he'⟩

open Geometry

theorem affine_density {g : Plane → ℝ} (h : Shape g)
    (hr : r ∈ Icc (0:ℝ) 1) (he : ∀ t ∈ Ioo (0:ℝ) 1, radius g t = 1-(1-r)*t) :
    heightLaw g = mixed 0 (r^2) (fun t => 2*(1-r)*(1-(1-r)*t)) ∧
    (heightLaw g).real {1} = r^2 := by
  letI := h.height_prob
  have hr' := h.extend (f:=fun t => 1-(1-r)*t) (by ring) (by fun_prop) he
  constructor
  · refine mixed_eq (F:=fun t => 1-(1-(1-r)*t)^2) zero_le_one (by fun_prop)
      ?_ ?_ (sq_nonneg _) (by ring) (by ring) (h.height_support.mono fun _ hy => hy.2) ?_
    · intro t ht
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.2))
        (sub_nonneg.mpr ((mul_le_of_le_one_right (sub_nonneg.mpr hr.2) ht.2).trans
          (sub_le_self _ hr.1)))
    · intro t ht
      have hd := (((hasDerivAt_id' t).const_mul (1-r)).const_sub 1).pow 2
      convert hd.const_sub 1 using 1
      ring
    · intro t ht
      rcases ht.1.eq_or_lt with rfl|hp
      · have hz : heightLaw g (Iio 0) = 0 := measure_zero_iff_ae_nmem.mpr
          (h.height_support.mono fun _ hy => not_lt.mpr hy.1.le)
        simp [cdfL,Measure.real,hz]
      rw [cdfL,← compl_Ici,measureReal_compl measurableSet_Ici,measureReal_univ_eq_one,
        h.height_tail hp,hr' t ht]
  · have hh : (heightLaw g).real {1} = (heightLaw g).real (Ici 1) := by
      apply measureReal_congr
      filter_upwards [h.height_support] with t ht
      exact propext ⟨fun he => (show t = 1 from he).ge, fun h1 => le_antisymm ht.2 h1⟩
    rw [hh,h.height_tail zero_lt_one,hr' _ (right_mem_Icc.mpr zero_le_one)]
    ring

end Planar.JX
