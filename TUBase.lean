import TFBase

/-! Cutoff parameters, reference CDF and continuity at the uniform endpoint. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {g w l : ℝ → ℝ} {a c t x y : ℝ} {n : ℕ}

def F (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (a : ℝ) :=
  mass I w (fun t => min (t^n) (a^n)) / J I n w

def quotient (I : Set ℝ) (n : ℕ) (w l : ℝ → ℝ) (a : ℝ) :=
  D I n w (U I n w a) / d I n w l (U I n w a)

def referenceMean (I : Set ℝ) (n : ℕ) (w l : ℝ → ℝ) := ∫ t in I, l t*T I n w t*w t

/-- A scalar multiple of the raw truncation. For every fixed t > 0 this
version is continuous in the cutoff, even at the uniform endpoint. -/
def unitClip (n : ℕ) (a t : ℝ) := t^n / max (t^n) (a^n)

theorem param_nn (hd : Dom I) (ha : a ∈ insert 0 I) : 0 ≤ a := by
  rcases ha with rfl|ha
  · exact le_rfl
  exact (hd.pos _ ha).le

theorem F_clip (n : ℕ) (w : ℝ → ℝ) (I : Set ℝ) (ha : 0 < a) :
    F I n w a = mass I w (clip n a) / J I n w := by
  unfold F clip
  simp only [if_neg ha.ne']

theorem F_zero (I : Set ℝ) (w : ℝ → ℝ) (hn : 0 < n) (hd : Dom I) :
    F I n w 0 = 0 := by
  rw [F,mass,setIntegral_eq_zero_of_forall_eq_zero,zero_div]
  intro t ht
  rw [zero_pow hn.ne',min_eq_right (pow_nonneg (hd.pos _ ht).le _),zero_mul]

theorem unitClip_bound (n : ℕ) (a : ℝ) (ht : 0 < t) :
    0 < unitClip n a t ∧ unitClip n a t ≤ 1 := by
  have h₁ := pow_pos ht n
  have h₂ := le_max_left (t^n) (a^n)
  have h₃ := h₁.trans_le h₂
  exact ⟨div_pos h₁ h₃,(div_le_one h₃).mpr h₂⟩

theorem unitClip_continuous (n : ℕ) (ht : 0 < t) :
    Continuous (fun a => unitClip n a t) := by
  unfold unitClip
  refine continuous_const.div (by fun_prop) (fun a => ?_)
  exact ((pow_pos ht n).trans_le (le_max_left _ _)).ne'

theorem unitClip_integral (hd : Dom I) (n : ℕ) (hi : IntegrableOn g I) :
    Continuous (fun a => mass I g (unitClip n a)) := by
  unfold mass
  apply continuous_of_dominated (bound:=fun t => |g t|)
  · intro a
    have hm : Measurable (unitClip n a) := by unfold unitClip; fun_prop
    exact hm.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · intro a
    filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with t ht
    obtain ⟨hp,hq⟩ := unitClip_bound n a (hd.pos t ht)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_left (abs_nonneg _) hq
  · exact hi.abs
  · filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with t ht
    exact (unitClip_continuous n (hd.pos t ht)).mul continuous_const

end Planar.TF

