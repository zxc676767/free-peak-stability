import BPBase
import BLLift
import CXEquality
import BPMoment

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

def mean (f : Space n → ℝ) := ∫ x,information f x ∂sampling f
def variance (f : Space n → ℝ) := ∫ x,(information f x - mean f)^2 ∂sampling f
def ProfileOf (f : Space n → ℝ) (F : ℝ → ℝ) :=
  ∀ y > 0, M f * volume.real (level f y) = (F y)^n / moment n F 0
def Same (f g : Space n → ℝ) :=
  ∀ y > 0, M f * volume.real (level f y) = M g * volume.real (level g y)

theorem moments (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hp : ProfileOf f F) : mean f = avg n F ∧ variance f = BP.var n F := by
  letI := hf.sampling_prob
  obtain ⟨hi,h₂,_⟩ := hf.moments hn hs
  have ht (y) (hy : 0 < y) := (tilt_info hf y).trans (hp y hy)
  have he := profile_moment (info_nn hf) ht 1
  simp only [pow_one,p_mean (info_meas hf) hi] at he
  have ha : mean f = avg n F := by rw [avg,← he,add_sub_cancel_right]; rfl
  have hv := profile_moment (info_nn hf) ht 2
  rw [p_square (info_meas hf) hi h₂] at hv
  refine ⟨ha,?_⟩
  rw [BP.var,← hv,← ha,variance,mean,var_eq hi h₂]
  ring

theorem profile_scale (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : Arc s F) (hp : ProfileOf f F) :
    ∃ k : ℝ, 0 < k ∧ ∀ t > 0, tilt (sampling f) (information f) t = (k * F t)^n := by
  have hp' := inv_pos.mpr (mass_pos h hs)
  refine ⟨_,Real.rpow_pos_of_pos hp' (1/(n:ℝ)),fun t ht => ?_⟩
  rw [tilt_info hf,hp t ht,mul_pow,rroot hp'.le hn,div_eq_inv_mul]

theorem normalize (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (h : Arc s F) :
    ∃ G, Arc s G ∧ moment n G 0 = 1 ∧ ∀ t, G t ^ n = F t ^ n / moment n F 0 := by
  have hp := mass_pos h hs
  let k := (moment n F 0)⁻¹ ^ (1/(n:ℝ))
  have hk : 0 < k := Real.rpow_pos_of_pos (inv_pos.mpr hp) _
  have e (t : ℝ) : (k*F t)^n = F t ^ n / moment n F 0 := by
    rw [mul_pow,show k^n = _ from rroot (inv_pos.mpr hp).le hn,div_eq_inv_mul]
  refine ⟨_,h.mul hk,?_,e⟩
  calc
    _ = moment n F 0 / moment n F 0 := by
      unfold moment
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards with t
      rw [e t,moment]
      ring
    _ = 1 := div_self hp.ne'

theorem same_profile (hp : ProfileOf g F) : Same f g ↔ ProfileOf f F := by
  exact forall_congr' fun y => forall_congr' fun hy => by rw [hp y hy]

end Planar.BL
