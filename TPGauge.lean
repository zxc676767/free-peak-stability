import TPBase

/-! The explicit power gauge in all three parameter regimes, including
a base point on the boundary of the body. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TD
open Ref CX BP ND Dimension BL
variable {n : ℕ} {s m t r a b u v : ℝ} {f g : Space n → ℝ}
variable {K : Set (Space n)} {z x y : Space n}

theorem gauge_zero (m : ℝ) (K : Set (Space n)) (z : Space n) :
    gauge 0 m K z = exponentialGauge m K z := by
  ext x
  simp [gauge,exponentialGauge,BP.psi,BP.time]

theorem transform_time (hr : 0 ≤ r) (hc : s*r < 1) : T s (BP.time s r) = r := by
  rcases hr.eq_or_lt with rfl|hr
  · simp [BP.time,T_zero]
  exact T_time ⟨hr,hc⟩

theorem time_nonneg (hr : 0 ≤ r) (hc : s*r < 1) : 0 ≤ BP.time s r := by
  apply (T_strict s).le_iff_le.mp
  rw [T_zero,transform_time hr hc]
  exact hr

theorem bounds (hm : 0 < m) (s : ℝ) (K : Set (Space n)) (z x : Space n) :
    0 ≤ gauge s m K z x ∧ gauge s m K z x ≤ m := by
  unfold gauge
  split
  next h =>
    have hp : 0 ≤ sInf (times K z x) := le_csInf h.1 fun _ ht => ht.1.le
    exact ⟨(mul_pos hm (Real.exp_pos _)).le,mul_le_of_le_one_right hm.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (time_nonneg hp h.2)))⟩
  exact ⟨le_rfl,hm.le⟩

theorem level_gauge (hm : 0 < m) (h : PR.Solid K) (h0 : 0 ∈ K) (ht : 0 < t) :
    m * Real.exp (-t) ≤ gauge s m K z x ↔ x ∈ shell K z (T s t) := by
  have hp := T_pos s ht
  constructor
  · intro he
    unfold gauge at he
    split at he
    next hn =>
      have hx : 0 ≤ sInf (times K z x) := le_csInf hn.1 fun _ hr => hr.1.le
      have hh := (T_strict s).monotone (neg_le_neg_iff.mp
        (Real.exp_le_exp.mp (le_of_mul_le_mul_left he hm)))
      rw [transform_time hx hn.2] at hh
      apply (BL.gauge_level hm h h0 hp).mp
      rw [exponentialGauge,if_pos hn.1]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hh)) hm.le
    exact (not_le.mpr (mul_pos hm (Real.exp_pos _)) he).elim
  intro hx
  have hm' : T s t ∈ times K z x := ⟨hp,hx⟩
  have hh : (times K z x).Nonempty := ⟨_,hm'⟩
  have hn : 0 ≤ sInf (times K z x) := le_csInf hh fun _ hr => hr.1.le
  have hu := csInf_le (time_bdd K z x) hm'
  have hc : s * sInf (times K z x) < 1 := by
    rcases le_total 0 s with hs|hs
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hs) (cap_above s t)
    exact (mul_nonpos_of_nonpos_of_nonneg hs hn).trans_lt zero_lt_one
  rw [gauge,if_pos ⟨hh,hc⟩,BP.psi]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hm.le
  exact (T_strict s).le_iff_le.mp (by rw [transform_time hn hc]; exact hu)

theorem peak_gauge (hm : 0 < m) (s : ℝ) (h : PR.Solid K) (h0 : 0 ∈ K) (z : Space n) :
    gauge s m K z z = m ∧ M (gauge s m K z) = m := by
  have he : gauge s m K z z = m := by
    refine le_antisymm (bounds hm s K z z).2 ?_
    have hc : Continuous (fun t : ℝ => m * Real.exp (-t)) := by fun_prop
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    simp only [neg_zero,Real.exp_zero,mul_one] at ht
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (level_gauge hm h h0 ht').mpr ⟨0,h0,by simp⟩
  refine ⟨he,IsGreatest.csSup_eq ⟨⟨z,he⟩,?_⟩⟩
  rintro _ ⟨x,rfl⟩
  exact (bounds hm s K z x).2

end Planar.TD
