import HBBase
import FSOCap

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HB
open Dimension ND BP BL Ref
variable {n m : ℕ} {s a b c u v t y p : ℝ} {x : Space (m+1)}

def height (c : ℝ) (x : Space (m+1)) :=
  max (Finset.univ.sup' Finset.univ_nonempty (fun i => x i - side m c 0 i)) 0

theorem height_nn (c : ℝ) (x : Space (m+1)) : 0 ≤ height c x := le_max_right _ _

theorem height_iff (ht : 0 ≤ t) :
    (∀ i, 0 ≤ x i) ∧ height c x ≤ t ↔ x ∈ box m c t := by
  rw [height,max_le_iff,and_iff_left ht,Finset.sup'_le_iff,mem_box]
  simp only [Finset.mem_univ,true_implies,sub_le_iff_le_add]
  have e (i : Fin (m+1)) : t + side m c 0 i = side m c t i := by
    simp [side,apply_ite (t+·)]
  simp_rw [e]
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

def density (s c p : ℝ) (x : Space (m+1)) :=
  if (∀ i, 0 ≤ x i) ∧ s * height c x < 1 then p * BP.psi s (height c x) else 0

theorem bounds (hp : 0 < p) (s c : ℝ) (x : Space (m+1)) :
    0 ≤ density s c p x ∧ density s c p x ≤ p := by
  unfold density
  split
  next h =>
    exact ⟨(mul_pos hp (Real.exp_pos _)).le,mul_le_of_le_one_right hp.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (TD.time_nonneg (height_nn _ _) h.2)))⟩
  exact ⟨le_rfl,hp.le⟩

theorem lev (hp : 0 < p) (ht : 0 ≤ t) :
    p * Real.exp (-t) ≤ density s c p x ↔ x ∈ box m c (T s t) := by
  have he := (T_strict s).monotone ht
  rw [T_zero] at he
  rw [← height_iff he]
  constructor
  · intro h
    unfold density at h
    split at h
    next hn =>
      have hh := (T_strict s).monotone (neg_le_neg_iff.mp
        (Real.exp_le_exp.mp (le_of_mul_le_mul_left h hp)))
      rw [TD.transform_time (height_nn _ _) hn.2] at hh
      exact ⟨hn.1,hh⟩
    exact (not_le.mpr (mul_pos hp (Real.exp_pos _)) h).elim
  rintro ⟨hx,hu⟩
  have hc' : s * height c x < 1 := by
    rcases le_total 0 s with hs|hs
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hs) (cap_above s t)
    exact (mul_nonpos_of_nonpos_of_nonneg hs (height_nn _ _)).trans_lt zero_lt_one
  rw [density,if_pos ⟨hx,hc'⟩,BP.psi]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hp.le
  exact (T_strict s).le_iff_le.mp (by rw [TD.transform_time (height_nn _ _) hc']; exact hu)

end Planar.HB
