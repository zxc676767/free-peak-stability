import ZWResult
import OAAE
import LBPair

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Dimension ND Ref BP BL HG HI XT
variable {n : ℕ} {s u v a b r y d k : ℝ} {f g : Space n → ℝ}


theorem affine_vol (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ha : 0<a)
    (hg : Law s g) (hm : BL.mean g = Center.mu n s) :
    ∃ A L : ℝ, ∀ y, volume.real (slice g a y) = (max (A*T s y+L) 0)^n := by
  obtain ⟨z,K,hK,h₀,_,he⟩ := (TD.gauges hn hs hg.M_eq.1).mp ⟨hg,rfl,hm⟩
  let d := Real.log (M g/a)
  let r := volume.real K ^ (1/(n:ℝ))
  have hp := hg.M_eq.1
  have hr : 0<r := Real.rpow_pos_of_pos hK.pos _
  have hr' : r^n = volume.real K := by
    rw [show r=volume.real K ^ (1/(n:ℝ)) from rfl,one_div,Real.rpow_inv_natCast_pow hK.pos.le hn.ne']
  refine ⟨r*Real.exp (-s*d),r*Real.exp (-s*d)*T (-s) d,fun y => ?_⟩
  have hh : a*Real.exp (-y)=M g*Real.exp (-(d+y)) := by
    rw [neg_add,Real.exp_add,←mul_assoc,Real.exp_neg d,
      show Real.exp d=M g/a from Real.exp_log (div_pos hp ha),inv_div,mul_div_cancel₀ _ hp.ne']
  rw [show r*Real.exp (-s*d)*T s y+r*Real.exp (-s*d)*T (-s) d = r*T s (d+y)
    by rw [LB.shift_add];ring]
  rcases lt_or_ge 0 (d+y) with hy|hy
  · have hx : slice g a y=shell K z (T s (d+y)) := by
      ext w
      change a*Real.exp (-y)≤g w ↔ _
      rw [hh,show g w=TD.gauge s (M g) K z w from congrFun he w]
      exact TD.level_gauge hp hK h₀ hy
    rw [hx,shell_vol _ _ (T_pos s hy).le,max_eq_left (mul_pos hr (T_pos s hy)).le,
      mul_pow,hr',mul_comm]
  have ht : T s (d+y) ≤ 0 := ((T_strict s).monotone hy).trans_eq (T_zero s)
  have ha' : M g≤a*Real.exp (-y) := by
    rw [hh]
    exact le_mul_of_one_le_right hp.le (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hy))
  rw [XU.peak hn hg hK h₀ he ha',max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.le ht),
    zero_pow hn.ne']

def signedLoss (f g : Space n → ℝ) (d y : ℝ) :=
  Real.exp (-y)*(volume.real (level f y)-volume.real (slice g (M f) y))/d

theorem signed_int (hf : Law s f) (hg : Law s g) (hd : 0<d) :
    Integrable (signedLoss f g d) ∧ (∫ y, signedLoss f g d y)=0 ∧
      ∀ y, |signedLoss f g d y| ≤ XU.density f g d y := by
  have hp := hf.M_eq.1
  obtain ⟨hi,hi'⟩ := ZV.mass hp hf
  obtain ⟨hj,hj'⟩ := ZV.mass hp hg
  have he : signedLoss f g d = fun y => (Real.exp (-y)*volume.real (slice f (M f) y)-
      Real.exp (-y)*volume.real (slice g (M f) y))/d := by
    funext y; unfold signedLoss;rw [mul_sub];rfl
  refine ⟨he.symm ▸ (hi.sub hj).div_const _,?_,?_⟩
  · rw [he,integral_div,integral_sub hi hj, mul_left_cancel₀ hp.ne' (hi'.trans hj'.symm),
      sub_self,zero_div]
  intro y
  have hv := QD.volume_delta (hf.level_compact y)
    (show IsCompact (slice g (M f) y) from hg.compact_ge (mul_pos hp (Real.exp_pos _)))
  rw [signedLoss,abs_div,abs_of_pos hd,abs_mul,abs_of_pos (Real.exp_pos _),
    XU.density,gap_slice hp hf hg]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le) hd.le).trans_eq ?_
  change _=delta (level f y) _*_ / _
  field_simp
  ring

end Planar.ZZ

