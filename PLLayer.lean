import PLBM

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
namespace Planar.PL
variable {a b c x y t : ℝ} {A B C : Set ℝ} {f g h : ℝ → ℝ}

def UnitPeak (f : ℝ → ℝ) : Prop :=
  (∀ x, f x ≤ 1) ∧ ∀ t, t < 1 → ∃ x, t < f x

theorem levels (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hf : Measurable f) (hg : Measurable g) (uf : UnitPeak f) (ug : UnitPeak g)
    (H : ∀ x y, (f x)^a*(g y)^b ≤ h (a*x+b*y)) (ht : 0 < t) :
    ENNReal.ofReal a * volume {x | t < f x} + ENNReal.ofReal b * volume {x | t < g x}
      ≤ volume {x | t < h x} := by
  by_cases ht1 : t < 1
  · refine bm ha hb (measurableSet_lt measurable_const hf)
      (measurableSet_lt measurable_const hg) (uf.2 _ ht1) (ug.2 _ ht1) ?_
    intro x hx y hy
    change t < h (a*x+b*y)
    calc
      t = t^a*t^b := by rw [← Real.rpow_add ht,hab,Real.rpow_one]
      _ < (f x)^a*t^b := mul_lt_mul_of_pos_right (Real.rpow_lt_rpow ht.le hx ha)
        (Real.rpow_pos_of_pos ht _)
      _ < (f x)^a*(g y)^b := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht.le hy hb)
        (Real.rpow_pos_of_pos (lt_trans ht hx) _)
      _ ≤ _ := H x y
  have hl {p : ℝ → ℝ} (u : UnitPeak p) : {x | t < p x} = ∅ := by
    ext x
    simp [not_lt.mpr ((u.1 x).trans (le_of_not_gt ht1))]
  simp [hl uf,hl ug]

theorem tail_meas (f : ℝ → ℝ) : Measurable (fun t => volume {x | t < f x}) :=
  Antitone.measurable (fun _ _ h => measure_mono fun _ hx => lt_of_le_of_lt h hx)

theorem cake (iF : Integrable f) (nf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x) = ∫⁻ t in Ioi (0:ℝ), volume {x | t < f x} :=
  (ofReal_integral_eq_lintegral_ofReal iF (Eventually.of_forall nf)).trans
    (lintegral_eq_lintegral_meas_lt volume (Eventually.of_forall nf) iF.aemeasurable)

theorem layer (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hf : Measurable f) (hg : Measurable g)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) (nh : ∀ x, 0 ≤ h x)
    (uf : UnitPeak f) (ug : UnitPeak g)
    (iF : Integrable f) (iG : Integrable g) (iH : Integrable h)
    (H : ∀ x y, (f x)^a*(g y)^b ≤ h (a*x+b*y)) :
    (∫ x, f x)^a*(∫ x, g x)^b ≤ ∫ x, h x := by
  have pf := integral_nonneg (μ:=volume) (f:=f) nf
  have pg := integral_nonneg (μ:=volume) (f:=g) ng
  apply le_trans (Real.geom_mean_le_arith_mean2_weighted ha.le hb.le pf pg hab)
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (f:=h) nh)).mp
  rw [ENNReal.ofReal_add (mul_nonneg ha.le pf) (mul_nonneg hb.le pg),
    ENNReal.ofReal_mul ha.le,ENNReal.ofReal_mul hb.le,cake iF nf,cake iG ng,cake iH nh,
    ← lintegral_const_mul _ (tail_meas f),← lintegral_const_mul _ (tail_meas g),
    ← lintegral_add_left (measurable_const.mul (tail_meas f))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact levels ha hb hab hf hg uf ug H ht

end Planar.PL
