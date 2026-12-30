import Z9Frame
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace Planar.Z9
open Z9S Z8L ND Dimension
set_option maxHeartbeats 1400000
variable {D P Q : Measure ℝ} {p q h k X : ℝ → ℝ} {a b m w t x y : ℝ}

open JA
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1
variable {Y W r : ℝ → ℝ} {S : Set ℝ}


def outside (p k : ℝ → ℝ) (x : ℝ) := if p x = 0 then k x else 0
def regular (p k : ℝ → ℝ) (x : ℝ) := k x / p x

theorem osm (hp : Measurable p) (hk : Measurable k) : Measurable (outside p k) :=
  hk.ite (measurableSet_eq_fun hp measurable_const) measurable_const

theorem reg_sum (p k : ℝ → ℝ) (x : ℝ) :
    regular p k x*p x + outside p k x = k x := by
  by_cases hx : p x = 0
  · simp [regular,outside,hx]
  simp [regular,outside,hx]

theorem out_i (hp : Measurable p) (hi : Integrable k D) : Integrable (outside p k) D :=
  hi.indicator (measurableSet_eq_fun hp measurable_const)

theorem mul_out (hp : Measurable p) (hi : Integrable (fun x => X x*k x) D) :
    Integrable (fun x => X x*outside p k x) D := by
  simpa only [Set.indicator,outside,mul_ite,mul_zero,mem_setOf_eq] using
    hi.indicator (measurableSet_eq_fun hp (measurable_const (a:=(0:ℝ))))

theorem regular_moment (hp : Measurable p) (hn : ∀ x, 0 ≤ p x)
    (hk : Measurable k) (hx : Measurable X)
    (hi : Integrable (fun x => X x*k x) D)
    (hr : MeasurePreserving r unitM (wt D p)) :
    Integrable (fun u => X (r u)*regular p k (r u)) unitM ∧
    (∫ u, X (r u)*regular p k (r u) ∂unitM) =
    (∫ x, X x*k x ∂D) - ∫ x, X x*outside p k x ∂D := by
  have eq : (fun x => X x*regular p k x*p x) =
      fun x => X x*k x-X x*outside p k x := by
    ext x
    rw [mul_assoc,← mul_sub,eq_sub_iff_add_eq.mpr (reg_sum p k x)]
  have hm : Measurable (fun x => X x*regular p k x) := hx.mul (hk.div hp)
  have hj : Integrable (fun x => X x*regular p k x) (wt D p) := by
    rw [wt_iff hp hn,eq]
    exact hi.sub (mul_out hp hi)
  have hi' := integrable_map_measure (hm.aestronglyMeasurable (μ:=unitM.map r))
    hr.measurable.aemeasurable
  rw [hr.map_eq] at hi'
  refine ⟨hi'.mp hj,?_⟩
  have he := integral_map hr.measurable.aemeasurable
    (hm.aestronglyMeasurable (μ:=unitM.map r))
  rw [hr.map_eq,wt_int hp hn,eq,integral_sub hi (mul_out hp hi)] at he
  exact he.symm

theorem trend_regular (H : Trend D X p k) (hp : Measurable p)
    (hr : MeasurePreserving r unitM (wt D p)) :
    Integrable (fun u => regular p k (r u)) unitM ∧
    (∫ u, regular p k (r u) ∂unitM) = -(∫ x, outside p k x ∂D) := by
  simpa only [one_mul,H.zk,zero_sub] using
    (regular_moment (X:=fun _ => 1) hp H.nn H.ms measurable_const
      (by simpa only [one_mul] using H.ik) hr)

theorem out_bound (H : Trend D X p k) (hp : Measurable p)
    (hx : 0 < p x) :
    X x * (∫ y, outside p k y ∂D) ≤ ∫ y, X y*outside p k y ∂D := by
  rw [← integral_const_mul]
  apply integral_mono ((out_i hp H.ik).const_mul _) (mul_out hp H.ixk)
  intro y
  by_cases he : p y = 0
  · have hy : 0 ≤ k y := le_of_not_gt fun h => (H.supp _ h).ne' he
    rcases hy.eq_or_lt with hh|hh
    · simp [outside,← hh]
    have hl : x ≤ y := by
      by_contra! hh'
      have hz := H.ord y x hh'.le
      rw [he,mul_zero] at hz
      exact not_le_of_gt (mul_pos hh hx) hz
    simpa only [outside,if_pos he] using mul_le_mul_of_nonneg_right (H.mono hl) hy
  simp [outside,he]

theorem ratio_mono (h : OrderedRatio p k) (hx : 0 < p x) (hy : 0 < p y)
    (he : x ≤ y) : regular p k x ≤ regular p k y :=
  (div_le_div_iff₀ hx hy).2 (h x y he)

theorem neg_mass (H : Trend D X p k) (hp : Measurable p)
    (hr : MeasurePreserving r unitM (wt D p)) :
    (∫ u, partN (fun t => regular p k (r t)) u ∂unitM) = mass D k := by
  have e : Measurable (partN (regular p k)) := nms (H.ms.div hp)
  have he := integral_map hr.measurable.aemeasurable
    (e.aestronglyMeasurable (μ:=unitM.map r))
  rw [hr.map_eq,wt_int hp H.nn] at he
  apply he.symm.trans
  apply integral_congr_ae
  filter_upwards with x
  unfold partN regular
  rw [max_mul_of_nonneg _ _ (H.nn _),zero_mul,← neg_div]
  by_cases hx : p x = 0
  · have hx' : 0 ≤ k x := le_of_not_gt fun h => (H.supp _ h).ne' hx
    simp [hx,hx']
  rw [div_mul_cancel₀ _ hx]

end Planar.Z9
