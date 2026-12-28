import BPBase
import BLShell
import PRMass

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

variable {K : Set (Space n)} {x y z : Space n} {r t : ℝ}

def times (K : Set (Space n)) (z x : Space n) := {r : ℝ | 0 < r ∧ x ∈ shell K z r}

/-- This evaluates the exponential of the negative Minkowski functional,
taking the value zero for an empty set of admissible radii. -/
def exponentialGauge (k : ℝ) (K : Set (Space n)) (z x : Space n) :=
  if (times K z x).Nonempty then k * Real.exp (-sInf (times K z x)) else 0

theorem time_bdd (K : Set (Space n)) (z x : Space n) : BddBelow (times K z x) :=
  ⟨0,fun _ hr => hr.1.le⟩

theorem gauge_bounds (hk : 0 < k) (K : Set (Space n)) (z x : Space n) :
    0 ≤ exponentialGauge k K z x ∧ exponentialGauge k K z x ≤ k := by
  unfold exponentialGauge
  split
  next h =>
    exact ⟨(mul_pos hk (Real.exp_pos _)).le,mul_le_of_le_one_right hk.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_csInf h (fun _ h => h.1.le))))⟩
  exact ⟨le_rfl,hk.le⟩

theorem gauge_level (hk : 0 < k) (h : PR.Solid K) (h0 : 0 ∈ K) (ht : 0 < t) :
    k * Real.exp (-t) ≤ exponentialGauge k K z x ↔ x ∈ shell K z t := by
  constructor
  · intro he
    unfold exponentialGauge at he
    split at he
    next hn =>
      have hp := neg_le_neg_iff.mp (Real.exp_le_exp.mp (le_of_mul_le_mul_left he hk))
      rw [shell_iff ht]
      have hc : ContinuousAt (fun u : ℝ => u⁻¹ • (x-z)) t :=
        (continuousAt_id.inv₀ ht.ne').smul continuousAt_const
      apply h.compact.isClosed.mem_of_tendsto
        (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi t)))
      filter_upwards [self_mem_nhdsWithin] with u hu
      obtain ⟨v,hv,hvu⟩ := exists_lt_of_csInf_lt hn (hp.trans_lt hu)
      exact (shell_iff (ht.trans hu)).mp (shell_mono h h0 hv.1 hvu.le hv.2)
    exact (not_le.mpr (mul_pos hk (Real.exp_pos _)) he).elim
  intro hx
  have hm : t ∈ times K z x := ⟨ht,hx⟩
  rw [exponentialGauge,if_pos (show (times K z x).Nonempty from ⟨t,hm⟩)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (csInf_le (time_bdd _ _ _) hm))) hk.le

theorem level_ext {g : Space n → ℝ} (hk : 0 < k)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ k) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ k)
    (he : ∀ t > 0, ∀ x, k * Real.exp (-t) ≤ f x ↔ k * Real.exp (-t) ≤ g x) :
    f = g := by
  funext x
  rw [← PR.layer_at_point hk (hf x).1 (hf x).2,← PR.layer_at_point hk (hg x).1 (hg x).2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [PR.layer,he t ht x]

theorem gauge_peak (hk : 0 < k) (h : PR.Solid K) (h0 : 0 ∈ K) (z : Space n) :
    exponentialGauge k K z z = k ∧ M (exponentialGauge k K z) = k := by
  have he : exponentialGauge k K z z = k := by
    refine le_antisymm (gauge_bounds hk K z z).2 ?_
    have hc : Continuous (fun t : ℝ => k * Real.exp (-t)) := by fun_prop
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    simp only [neg_zero,Real.exp_zero,mul_one] at ht
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (gauge_level hk h h0 ht').mpr ⟨0,h0,by simp⟩
  refine ⟨he,IsGreatest.csSup_eq ⟨⟨z,he⟩,?_⟩⟩
  rintro _ ⟨x,rfl⟩
  exact (gauge_bounds hk K z x).2

end Planar.BL
