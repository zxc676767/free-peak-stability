import Z7LGamma
import Z7LQuant
import QSScale
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z7
open JA
set_option maxHeartbeats 900000

open QC (Phi)
variable {P Q : Measure ℝ} {a b c x y δ u : ℝ} {n : ℕ}

def L : ℝ := QG.constant + 1/TG.K + (2+2/TG.K)
theorem Lpos : 0 < L := by
  have := TG.K_pos
  have := QG.constant_pos
  unfold L
  positivity

theorem normal (hn : 0 < n) (t : ℝ) :
    |cdf (law n) (t+n) - Phi (t/Real.sqrt n)| ≤ QG.constant / Real.sqrt (n:ℝ) := by
  have he := nat_error hn (t/Real.sqrt n)
  rw [mul_div_cancel₀ _ (by positivity : Real.sqrt (n:ℝ) ≠ 0),JA.center,
    map_measureReal_apply (by fun_prop) measurableSet_Iic] at he
  have h : (fun x : ℝ => x-(n:ℝ)) ⁻¹' Iic t = Iic (t+n) := by
    ext; simp [sub_le_iff_le_add]
  rwa [h,← cdf_eq_real] at he

theorem root_le {b : ℝ} (hb : 0 < b) : Real.sqrt b ≤ b+1 := by
  nlinarith [Real.sq_sqrt hb.le, sq_nonneg (Real.sqrt b-1)]

theorem normal_step (hn : 0 < n) (t : ℝ) :
    |cdf (law ((n:ℝ)+1)) (t+n) - Phi (t/Real.sqrt n)| ≤ L / Real.sqrt n := by
  let s := Real.sqrt (n:ℝ)
  let r := Real.sqrt ((n:ℝ)+1)
  have hs : 0 < s := by unfold s; positivity
  have hr : 0 < r := by unfold r; positivity
  have hh : s ≤ r := Real.sqrt_le_sqrt (by linarith)
  have hm := normal (Nat.succ_pos n) (t-1)
  rw [Nat.cast_succ,show t-1+((n:ℝ)+1) = t+n by ring] at hm
  have hb := QE.phi_abs ((t-1)/r) (t/r)
  rw [show (t-1)/r-t/r = -(1/r) by ring,abs_neg,abs_of_pos (by positivity : 0 < 1/r)] at hb
  have hx := QS.scale (div_nonneg hs.le hr.le) ((div_le_one hr).mpr hh) (t/s)
  rw [show (s/r)*(t/s)=t/r by field_simp; ring,div_pow,
    show s^2 = (n:ℝ) from Real.sq_sqrt (by positivity),
    show r^2 = (n:ℝ)+1 from Real.sq_sqrt (by positivity),
    show 1-(n:ℝ)/(n+1)=1/((n:ℝ)+1) by field_simp] at hx
  have hk := TG.K_pos
  have hq := div_le_div_of_nonneg_left QG.constant_pos.le hs hh
  have hz := div_le_div_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one hs hh) hk.le
  have hu := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left zero_le_one hs (root_le (by positivity : 0 < (n:ℝ))))
    (by positivity : 0 ≤ 2+2/TG.K)
  change |cdf _ _ - Phi ((t-1)/r)| ≤ QG.constant / r at hm
  change |cdf _ _ - Phi (t/s)| ≤ L / s
  rw [L,add_div,add_div,show 1/TG.K/s = 1/s/TG.K by ring,div_eq_mul_one_div (2+2/TG.K)]
  exact (abs_sub_le _ (Phi (t/r)) _).trans
    (add_le_add ((abs_sub_le _ (Phi ((t-1)/r)) _).trans
      (add_le_add (hm.trans hq) (hb.trans hz))) (hx.trans hu))

theorem qapprox (hn : 0 < n) (hu : u ∈ Ioo (0:ℝ) 1) :
    |Phi (centeredQ (law n) n u /Real.sqrt n) - u| ≤ QG.constant / Real.sqrt (n:ℝ) := by
  let q := centeredQ (law n) n u
  have ha := normal hn q
  rw [show q+(n:ℝ) = quantile (law n) u from sub_add_cancel _ _] at ha
  have hh : u ≤ cdf (law n) (quantile (law n) u) := (quantile_le hu _).mp le_rfl
  apply abs_le.mpr
  constructor
  · change _ ≤ Phi (q/Real.sqrt n)-u
    linarith only [hh,(abs_le.mp ha).2]
  have hcont : Continuous (fun z : ℝ => Phi (z/Real.sqrt n)-u) :=
    (QS.Phi_cont.comp (continuous_id.div_const _)).sub continuous_const
  apply le_of_tendsto (hcont.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Iio q)))
  filter_upwards [self_mem_nhdsWithin] with z hz
  have he : cdf (law n) (z+n) < u := by
    apply lt_of_not_ge
    intro hl
    exact (mem_Iio.mp hz).not_le (sub_le_iff_le_add.mpr ((quantile_le hu _).mpr hl))
  linarith only [he,(abs_le.mp (normal hn z)).1]

end Planar.Z7
