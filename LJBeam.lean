import LJBoth
import LKBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.LJ
open Dimension
variable {n : ℕ} {t : ℝ}

open LI
variable {A B : Set (E n)}

theorem base_pos (ha : IsCompact A) (ca : Convex ℝ A) (va : volume.real A = 1) :
    0 < volume.real (base A) := by
  refine ENNReal.toReal_pos ?_ (base_compact ha).measure_lt_top.ne
  intro he
  have hi := area ha ca
  rw [va,Measure.restrict_eq_zero.mpr he,integral_zero_measure] at hi
  exact zero_ne_one hi

theorem pair_of_bodies (ha : IsCompact A) (ca : Convex ℝ A)
    (hb : IsCompact B) (cb : Convex ℝ B) (h : base A = base B)
    (va : volume.real A = 1) (vb : volume.real B = 1) :
    Pair ⟨base A,base_compact ha,base_convex ca,base_pos ha ca va⟩
      (hi A) (lo A) (hi B) (lo B) (hi (middle A B)) (lo (middle A B)) := by
  have hm := middle_compact ha hb
  have cm := middle_convex ca cb
  have he := middle_base ca h
  refine ⟨midHi ha ca hb cb h,midLo ha ca hb cb h,?_,?_,?_,intHi ha,intLo ha,
    ?_,?_,?_,?_,(area ha ca).trans va,?_⟩
  · have hp := concaveHi hm cm
    rw [he] at hp
    exact hp
  · have hp := concaveLo hm cm
    rw [he] at hp
    exact hp
  · intro x hx
    have hh := edge hm (x:=x) (he.symm ▸ (show x ∈ base A from hx))
    linarith only [hh]
  · have hp := intHi hb
    rw [h.symm] at hp
    exact hp
  · have hp := intLo hb
    rw [h.symm] at hp
    exact hp
  · have hp := intHi hm
    rw [he] at hp
    exact hp
  · have hp := intLo hm
    rw [he] at hp
    exact hp
  · change (∫ x in base A, hi B x+lo B x) = 1
    rw [h,area hb cb,vb]

/-- Quantitative midpoint inequality above a common convex projection.
The translation only uses the fiber direction. -/
theorem beam (n : ℕ) : LK.Beam n := by
  intro A B ha ca hb cb h va vb
  have hp := pair_of_bodies ha ca hb cb h va vb
  have hc := area (middle_compact ha hb) (middle_convex ca cb)
  rw [middle_base ca h] at hc
  by_cases hs : volume.real (middle A B)-1 ≤ 1/16
  · rw [← hc] at hs ⊢
    let S : Base n := ⟨base A,base_compact ha,base_convex ca,base_pos ha ca va⟩
    refine ⟨mean S (fun x => hi A x-hi B x),?_⟩
    exact (translated ha ca hb cb h _).trans (hp.small hs)
  refine ⟨0,?_⟩
  refine (measureReal_mono diff_subset ha.measure_lt_top.ne).trans ?_
  rw [va]
  have hh : 1/4 ≤ Real.sqrt (volume.real (middle A B)-1) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hn : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  linarith only [mul_le_mul hn hh (by norm_num) (by positivity)]

end Planar.LJ
