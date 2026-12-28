import BBCUnion
import BBCPara
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBC
open Dimension ND NP NJ OQ ON
variable {m : ℕ} {A B C D K : Set (Space (m+2))} {k : ℝ}


theorem sign_consequence (hk : PR.Solid K) (ha : PR.Solid A) (hb : PR.Solid B)
    (hc : PR.Solid C) (hd : PR.Solid D)
    (hl : ∀ p, supVal A p=min (supVal B p) (supVal C p))
    (hu : ∀ p, supVal D p=max (supVal B p) (supVal C p)) :
    quadratic K B C ≤ quadratic K A B + quadratic K A C := by
  have hp (p) : supVal A p+supVal D p=supVal B p+supVal C p := by
    rw [hl,hu,min_add_max]
  have he := parallelogram hk ha hb hc hd hp
  have hm : OQ.mid A D = OQ.mid B C := eq_support (middle ha hd) (middle hb hc) (fun p => by
    rw [mid_read ha hd,mid_read hb hc,hp])
  have hh := mixed_sign hk ha hb hc hd hl hu
  have hh' : quadratic K B C ≤ quadratic K A D := by
    rw [quadratic,quadratic,hm]
    linarith only [hh]
  linarith only [hh',he]

/-- Normalized mixed volume with two virtual arguments, each represented by
a difference of supports. The last quadratic term evaluates their difference. -/
def mixed (K A B C D : Set (Space (m+2))) :=
  (quadratic K A B + quadratic K C D - quadratic K (B+C) (A+D)) /
    (2 * ((m+2:ℕ):ℝ) * ((m+1:ℕ):ℝ) * volume.real K)

/-- Pointwise disjoint nonnegative virtual directions have nonnegative
mixed volume. This uses only inclusion-exclusion and polynomial jets. -/
theorem mixed_nonneg (hk : PR.Solid K) (ha : PR.Solid A) (hb : PR.Solid B)
    (hc : PR.Solid C) (hd : PR.Solid D)
    (hu : ∀ p, supVal A p ≤ supVal B p) (hv : ∀ p, supVal C p ≤ supVal D p)
    (hz : ∀ p, (supVal B p - supVal A p) * (supVal D p - supVal C p) = 0) :
    0 ≤ mixed K A B C D := by
  have hw := sum_solid ha hc
  have hx := sum_solid hb hc
  have hy := sum_solid ha hd
  have ht := sum_solid hb hd
  have hl (p) : supVal (A+C) p=min (supVal (B+C) p) (supVal (A+D) p) := by
    rw [sum_read ha hc,sum_read hb hc,sum_read ha hd]
    rcases mul_eq_zero.mp (hz p) with h|h
    · rw [sub_eq_zero.mp h,min_eq_left (add_le_add_left (hv p) _)]
    rw [sub_eq_zero.mp h,min_eq_right (add_le_add_right (hu p) _)]
  have hr (p) : supVal (B+D) p=max (supVal (B+C) p) (supVal (A+D) p) := by
    rw [sum_read hb hd,sum_read hb hc,sum_read ha hd]
    rcases mul_eq_zero.mp (hz p) with h|h
    · rw [sub_eq_zero.mp h,max_eq_right (add_le_add_left (hv p) _)]
    rw [sub_eq_zero.mp h,max_eq_left (add_le_add_right (hu p) _)]
  have hs := sign_consequence hk hw hx hy ht hl hr
  have h₁ := (invariant hk hw hx ha hb (fun p => by rw [sum_read ha hc,sum_read hb hc];ring)).2
  have h₂ := (invariant hk hw hy hc hd (fun p => by rw [sum_read ha hc,sum_read ha hd];ring)).2
  rw [h₁,h₂] at hs
  have hp := hk.pos
  exact div_nonneg (sub_nonneg.mpr hs) (by positivity)

theorem disjoint_energy (hk : PR.Solid K) (ha : PR.Solid A) (hb : PR.Solid B)
    (hc : PR.Solid C) (he : ∀ p, supVal C p=max (supVal A p) (supVal B p)) :
    Q K A C + Q K B C ≤ Q K A B + 2*M K A C*M K B C := by
  have hm := mixed_nonneg hk ha hc hb hc (fun p => by rw [he];exact le_max_left _ _)
    (fun p => by rw [he];exact le_max_right _ _) (fun p => by
      rw [he]
      rcases le_total (supVal A p) (supVal B p) with h|h
      · rw [max_eq_right h,sub_self,mul_zero]
      rw [max_eq_left h,sub_self,zero_mul])
  have h₁ := (invariant hk (sum_solid hc hb) (sum_solid ha hc) hb ha (fun p => by
    rw [sum_read hc hb,sum_read ha hc]
    ring)).2
  have hv := hk.pos
  have hh : quadratic K B A ≤ quadratic K A C + quadratic K B C := by
    unfold mixed at hm
    rw [h₁] at hm
    rw [le_div_iff₀ (by positivity),zero_mul] at hm
    exact sub_nonneg.mp hm
  have ht := div_le_div_of_nonneg_right hh
    (show 0 ≤ ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*volume.real K by positivity)
  rw [Q_symm K ha hb,Q,Q,Q,M,M]
  unfold OQ.linear
  linear_combination ht

end Planar.BBC