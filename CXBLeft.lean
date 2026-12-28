import CXBalance

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.CX

variable {D : ℝ → ℝ} {a b u c : ℝ}

def rightCost (D : ℝ → ℝ) (c u : ℝ) := ∫ t in Ioi u, D t * (t-u-c)

theorem Balanced.cost_int (hd : Balanced D) (u c : ℝ) :
    Integrable (fun t => D t * (t-u-c)) := by
  simp_rw [mul_sub]
  exact (hd.mom.sub (hd.int.mul_const _)).sub (hd.int.mul_const _)

theorem Balanced.cost_zero (hd : Balanced D) (u c : ℝ) :
    (∫ t, D t * (t-u-c)) = 0 := by
  have hi : Integrable (fun t => D t * t - D t * u) := hd.mom.sub (hd.int.mul_const _)
  simp_rw [mul_sub]
  rw [integral_sub hi (hd.int.mul_const c),integral_sub hd.mom (hd.int.mul_const u),
    integral_mul_const, integral_mul_const, hd.mass, hd.mean]
  ring

theorem Balanced.left_form (hd : Balanced D) (c u : ℝ) :
    rightCost D c u = ∫ t in Iio u, D t * (u+c-t) := by
  have e (t : ℝ) : D t * (u+c-t) = -(D t * (t-u-c)) := by ring
  simp_rw [e]
  rw [integral_neg, ← integral_Iic_eq_integral_Iio]
  have hz := integral_add_compl (measurableSet_Iic (a:=u)) (hd.cost_int u c)
  rw [compl_Iic,hd.cost_zero] at hz
  unfold rightCost
  linarith only [hz]

theorem Balanced.mass_forms (hd : Balanced D) (u : ℝ) :
    (∫ t in Iio u, D t) + ∫ t in Ioi u, D t = 0 := by
  have hz := integral_add_compl (measurableSet_Iic (a:=u)) hd.int
  rwa [compl_Iic,hd.mass,integral_Iic_eq_integral_Iio] at hz

theorem Balanced.left_int (hd : Balanced D) (c u : ℝ) :
    Integrable (fun t => D t * (u+c-t)) := by
  have e : (fun t => D t * (u+c-t)) = fun t => -(D t * (t-u-c)) := by ext; ring
  rw [e]
  exact (hd.cost_int u c).neg

theorem Balanced.left_cost (hd : Balanced D) (h : Pattern D a b)
    (hu : u ≤ a) (hc : 0 ≤ c) : 0 ≤ rightCost D c u := by
  rw [hd.left_form]
  apply setIntegral_nonneg measurableSet_Iio
  intro t ht
  exact mul_nonneg (h.left t ((show t < u from ht).trans_le hu))
    (sub_nonneg.mpr ((show t < u from ht).le.trans (le_add_of_nonneg_right hc)))

theorem Balanced.left_pos (hd : Balanced D) (h : Pattern D a b)
    (hu : 0 < u) (hua : u ≤ a) (hp : ∀ t ∈ Ioo 0 u, 0 < D t)
    (hc : 0 ≤ c) : 0 < rightCost D c u := by
  rw [hd.left_form]
  have hn : 0 ≤ᵐ[volume.restrict (Iio u)] (fun t => D t * (u+c-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    exact mul_nonneg (h.left t ((show t < u from ht).trans_le hua))
      (sub_nonneg.mpr ((show t < u from ht).le.trans (le_add_of_nonneg_right hc)))
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn (hd.left_int c u).integrableOn).mpr
  have hm : 0 < volume (Ioo (0:ℝ) u) := by
    rw [Real.volume_Ioo,ENNReal.ofReal_pos,sub_zero]
    exact hu
  refine hm.trans_le (measure_mono ?_)
  intro t ht
  exact ⟨(mul_pos (hp t ht) (sub_pos.mpr
    (ht.2.trans_le (le_add_of_nonneg_right hc)))).ne',ht.2⟩

theorem Balanced.mid_left (hd : Balanced D) (h : Pattern D a b)
    (hl : a ≤ u) (hr : u ≤ b) (hc : 0 ≤ c) (hm : 0 ≤ ∫ t in Iio u, D t) :
    0 ≤ rightCost D c u := by
  rw [hd.left_form]
  have hk := sub_nonneg.mpr (hl.trans (le_add_of_nonneg_right hc))
  refine (mul_nonneg hm hk).trans ?_
  rw [← integral_mul_const]
  apply setIntegral_mono_on (hd.int.mul_const _).integrableOn
    (hd.left_int c u).integrableOn measurableSet_Iio
  intro t ht
  rcases lt_trichotomy t a with ht'|rfl|ht'
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht'.le _) (h.left _ ht')
  · exact le_rfl
  · exact mul_le_mul_of_nonpos_left (sub_le_sub_left ht'.le _)
      (h.mid t ⟨ht',(show t < u from ht).trans_le hr⟩)

end Planar.CX

