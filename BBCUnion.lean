import BBCBase
import YKHull
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBC
open Dimension ND NP NJ OQ ON
variable {m : ℕ} {A B C D K : Set (Space (m+2))} {k : ℝ}


theorem inclusion (ha : PR.Solid A) (hb : PR.Solid B) (hc : PR.Solid C) (hd : PR.Solid D)
    (hl : ∀ p, supVal A p=min (supVal B p) (supVal C p))
    (hu : ∀ p, supVal D p=max (supVal B p) (supVal C p)) :
    volume.real B + volume.real C ≤ volume.real D + volume.real A := by
  have hi : B ∩ C ⊆ A := by
    intro x hx
    by_contra hn
    obtain ⟨p,c,hp,hc'⟩ := geometric_hahn_banach_closed_point ha.convex ha.compact.isClosed hn
    obtain ⟨y,hy,he,_⟩ := sup_bound ha p
    have hh := le_min (sup_mem hb hx.1 p) (sup_mem hc hx.2 p)
    rw [←hl,he] at hh
    exact not_lt.mpr hh ((hp y hy).trans hc')
  have hh : B ∪ C ⊆ D := union_subset
    (subset_support hb hd (fun p => by rw [hu];exact le_max_left _ _))
    (subset_support hc hd (fun p => by rw [hu];exact le_max_right _ _))
  rw [←measureReal_union_add_inter hc.compact.measurableSet
    hb.compact.measure_lt_top.ne hc.compact.measure_lt_top.ne]
  exact add_le_add (measureReal_mono hh hd.compact.measure_lt_top.ne)
    (measureReal_mono hi ha.compact.measure_lt_top.ne)

theorem second_sign (P : Polynomial ℝ) (h₀ : P.eval 0=0) (h₁ : P.derivative.eval 0=0)
    (hn : ∀ t∈Icc (0:ℝ) 1, 0≤P.eval t) : 0≤P.derivative.derivative.eval 0 := by
  let R := P /ₘ (Polynomial.X-Polynomial.C 0)
  have hp : Polynomial.X*R=P := by simpa only [R,ON.step,h₀,map_zero,zero_add,sub_zero] using restore P 0
  have hr : R.eval 0=0 := by
    rw [←hp] at h₁
    simpa using h₁
  have h : 0 ≤ R.derivative.eval 0 := by
    have ht : Tendsto shrink atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨shrink_lim,Eventually.of_forall fun j => (shrink_in j).1.ne'⟩
    have he := (R.hasDerivAt 0).tendsto_slope_zero.comp ht
    simp only [Function.comp_def,hr,smul_eq_mul,zero_add,sub_zero,inv_mul_eq_div] at he
    refine ge_of_tendsto he (Eventually.of_forall fun j => ?_)
    have hv := hn _ (Ioo_subset_Icc_self (shrink_in j))
    rw [←hp,Polynomial.eval_mul,Polynomial.eval_X] at hv
    exact div_nonneg (nonneg_of_mul_nonneg_right hv (shrink_in j).1) (shrink_in j).1.le
  rw [←hp]
  simpa using add_nonneg h h

theorem mixed_sign (hk : PR.Solid K) (ha : PR.Solid A) (hb : PR.Solid B)
    (hc : PR.Solid C) (hd : PR.Solid D)
    (hl : ∀ p, supVal A p=min (supVal B p) (supVal C p))
    (hu : ∀ p, supVal D p=max (supVal B p) (supVal C p)) :
    0 ≤ (path K D).derivative.derivative.eval 0 + (path K A).derivative.derivative.eval 0 -
      ((path K B).derivative.derivative.eval 0 + (path K C).derivative.derivative.eval 0) := by
  let P := path K D + path K A - (path K B + path K C)
  have h₀ : P.eval 0=0 := by
    simp only [P,Polynomial.eval_sub,Polynomial.eval_add,OQ.start hk ha,OQ.start hk hb,
      OQ.start hk hc,OQ.start hk hd,sub_self]
  have h₁ : P.derivative.eval 0=0 := by
    have he := (invariant hk ha hb hc hd (fun p => by
      rw [hl,hu]
      rcases le_total (supVal B p) (supVal C p) with h|h
      · rw [min_eq_left h,max_eq_right h,sub_self,sub_self]
      rw [min_eq_right h,max_eq_left h])).1
    unfold OQ.linear at he
    simp only [P,Polynomial.derivative_sub,Polynomial.derivative_add,Polynomial.eval_sub,Polynomial.eval_add]
    linarith only [he]
  have hn (t) (ht : t∈Icc (0:ℝ) 1) : 0≤P.eval t := by
    simp only [P,Polynomial.eval_sub,Polynomial.eval_add,OQ.value hk ha ht,OQ.value hk hb ht,
      OQ.value hk hc ht,OQ.value hk hd ht,sub_nonneg]
    refine inclusion (stable hk ha ht) (stable hk hb ht) (stable hk hc ht) (stable hk hd ht) ?_ ?_
    · intro p
      rw [support hk ha ht,support hk hb ht,support hk hc ht,hl]
      rcases le_total (supVal B p) (supVal C p) with h|h
      · rw [min_eq_left h,min_eq_left (add_le_add_left (mul_le_mul_of_nonneg_left h ht.1) _)]
      rw [min_eq_right h,min_eq_right (add_le_add_left (mul_le_mul_of_nonneg_left h ht.1) _)]
    intro p
    rw [support hk hd ht,support hk hb ht,support hk hc ht,hu]
    rcases le_total (supVal B p) (supVal C p) with h|h
    · rw [max_eq_right h,max_eq_right (add_le_add_left (mul_le_mul_of_nonneg_left h ht.1) _)]
    rw [max_eq_left h,max_eq_left (add_le_add_left (mul_le_mul_of_nonneg_left h ht.1) _)]
  simpa only [P,Polynomial.derivative_sub,Polynomial.derivative_add,Polynomial.eval_sub,Polynomial.eval_add]
    using second_sign P h₀ h₁ hn

end Planar.BBC