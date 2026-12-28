import BPBase
import CXChords

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

/-- Encode an interval of negative signs and the monotone part after its end. -/
structure Cross (F G : ℝ → ℝ) : Prop where
  mid : ∀ x y z, 0 < x → x < y → y < z → G x < F x → G z < F z → G y < F y
  tail : ∀ x y z, 0 < x → x < y → y < z → G x < F x → F y ≤ G y → G y-F y ≤ G z-F z

theorem upper_cross (h : Arc s F) (c k : ℝ) :
    Cross F (fun t => k * high s c t) := by
  let G := fun t => k * high s c t
  have hh (x y z : ℝ) (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b=1 ∧
        G y-F y ≤ a*(G x-F x)+b*(G z-F z) := by
    obtain ⟨a,b,ha,hb,he,_,hw⟩ := chord_weights (s:=s) (d:=0) hxy hyz
    have hd := h.chord x z y a b hx (hx.trans (hxy.trans hyz)) (hx.trans hxy)
      ha.le hb.le he hw
    refine ⟨a,b,ha,hb,he,?_⟩
    unfold G high
    linarith only [hd,congrArg (fun u => k*u) hw,congrArg (fun u => k*c*u) he]
  constructor
  · intro x y z hx hxy hyz h1 h2
    obtain ⟨a,b,ha,hb,_,ht⟩ := hh x y z hx hxy hyz
    exact sub_neg.mp (ht.trans_lt (add_neg (mul_neg_of_pos_of_neg ha (sub_neg.mpr h1))
      (mul_neg_of_pos_of_neg hb (sub_neg.mpr h2))))
  · intro x y z hx hxy hyz h1 h2
    obtain ⟨a,b,ha,hb,he,ht⟩ := hh x y z hx hxy hyz
    have hv : b*(G y-F y) ≤ G y-F y :=
      mul_le_of_le_one_left (sub_nonneg.mpr h2) (by linarith only [he,ha])
    exact le_of_mul_le_mul_left (hv.trans (ht.trans
      (le_of_lt (add_lt_of_neg_left _ (mul_neg_of_pos_of_neg ha (sub_neg.mpr h1)))))) hb

theorem lower_cross (h : Arc s F) (a k : ℝ) :
    Cross (fun t => k * low s a t) F := by
  have hl (x y : ℝ) (hx : 0 < x) (hxy : x < y) (he : F x < k * low s a x)
      (ht : T s y ≤ a) : F y < k * low s a y := by
    rw [low,min_eq_left ((T_strict s hxy).le.trans ht)] at he
    rw [low,min_eq_left ht]
    apply lt_of_mul_lt_mul_left _ (T_pos s hx).le
    refine (h.ratio x y hx hxy).trans_lt ?_
    exact (mul_lt_mul_of_pos_left he (T_pos s (hx.trans hxy))).trans_eq (by ring)
  constructor
  · intro x y z hx hxy hyz h1 h2
    rcases le_total (T s y) a with ht|ht
    · exact hl x y hx hxy h1 ht
    rw [low,min_eq_right (ht.trans (T_strict s hyz).le)] at h2
    rw [low,min_eq_right ht]
    exact (h.mono (hx.trans hxy) (hx.trans (hxy.trans hyz)) hyz.le).trans_lt h2
  · intro x y z hx hxy hyz h1 h2
    have ht := (lt_of_not_ge (fun ht => not_lt_of_ge h2 (hl x y hx hxy h1 ht))).le
    rw [low,low,min_eq_right ht,min_eq_right (ht.trans (T_strict s hyz).le)]
    exact sub_le_sub (h.mono (hx.trans hxy) (hx.trans (hxy.trans hyz)) hyz.le) le_rfl

end Planar.BL
