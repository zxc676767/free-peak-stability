import FOCoord
import TPCost

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FSO
open FO Dimension ND BP BL Ref
variable {f g : Space 1 → ℝ} {x z : Space 1} {s m a b c u v t y : ℝ}

variable {K : Set (Space 1)}

def base (K : Set (Space 1)) (z x : Space 1) (c : ℝ) :=
  max (sInf (times K z x)-c) 0

def cap (s c m : ℝ) (K : Set (Space 1)) (z x : Space 1) :=
  if (times K z x).Nonempty ∧ s * base K z x c < 1
  then m * BP.psi s (base K z x c) else 0

theorem base_nn : 0 ≤ base K z x c := le_max_right _ _

theorem bounds (hm : 0 < m) (s c : ℝ) (K : Set (Space 1)) (z x : Space 1) :
    0 ≤ cap s c m K z x ∧ cap s c m K z x ≤ m := by
  unfold cap
  split
  next h =>
    exact ⟨(mul_pos hm (Real.exp_pos _)).le,mul_le_of_le_one_right hm.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (TD.time_nonneg base_nn h.2)))⟩
  exact ⟨le_rfl,hm.le⟩

theorem level_cap (hm : 0 < m) (hc : 0 ≤ c) (h : PR.Solid K) (h0 : 0 ∈ K) (ht : 0 < t) :
    m * Real.exp (-t) ≤ cap s c m K z x ↔ x ∈ shell K z (T s t+c) := by
  have hp := T_pos s ht
  have hp' := add_pos_of_pos_of_nonneg hp hc
  constructor
  · intro he
    unfold cap at he
    split at he
    next hn =>
      have hh := (T_strict s).monotone (neg_le_neg_iff.mp
        (Real.exp_le_exp.mp (le_of_mul_le_mul_left he hm)))
      rw [TD.transform_time base_nn hn.2] at hh
      have he' := sub_le_iff_le_add.mp ((le_max_left _ _).trans hh)
      apply (BL.gauge_level hm h h0 hp').mp
      rw [exponentialGauge,if_pos hn.1]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg he')) hm.le
    exact (not_le.mpr (mul_pos hm (Real.exp_pos _)) he).elim
  intro hx
  have hm' : T s t+c ∈ times K z x := ⟨hp',hx⟩
  have hh : (times K z x).Nonempty := ⟨_,hm'⟩
  have hn : 0 ≤ base K z x c := base_nn
  have hu : base K z x c ≤ T s t :=
    max_le (sub_le_iff_le_add.mpr (csInf_le (time_bdd K z x) hm')) hp.le
  have hc' : s * base K z x c < 1 := by
    rcases le_total 0 s with hs|hs
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hs) (cap_above s t)
    exact (mul_nonpos_of_nonpos_of_nonneg hs hn).trans_lt zero_lt_one
  rw [cap,if_pos ⟨hh,hc'⟩,BP.psi]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hm.le
  exact (T_strict s).le_iff_le.mp (by rw [TD.transform_time hn hc']; exact hu)

theorem peak_cap (hm : 0 < m) (s : ℝ) (hc : 0 ≤ c) (h : PR.Solid K) (h0 : 0 ∈ K) (z : Space 1) :
    M (cap s c m K z) = m := by
  have he : cap s c m K z z = m := by
    refine le_antisymm (bounds hm s c K z z).2 ?_
    have h' : Continuous (fun t : ℝ => m * Real.exp (-t)) := by fun_prop
    have ht := (h'.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    simp only [neg_zero,Real.exp_zero,mul_one] at ht
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (level_cap hm hc h h0 ht').mpr ⟨0,h0,by simp⟩
  refine IsGreatest.csSup_eq ⟨⟨z,he⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (bounds hm s c K z x).2

end Planar.FSO
