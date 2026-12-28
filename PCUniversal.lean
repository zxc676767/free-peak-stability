import PCProbe
import JSProfile
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open BP JS
theorem profile_floor (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f) :
    T s 1^n/moment n (high s (T s 1)) 0 ≤ profile s f 1^n := by
  let F := profile s f
  have h := profile_arc hf hn
  have hp : 0<F 1 := h.pos _ zero_lt_one
  have ht := T_pos s zero_lt_one
  have hG := high_arc s ht.le
  have hd := mass_pos hG hs
  have he : moment n F 0 ≤ moment n (fun y => F 1 / T s 1 * high s (T s 1) y) 0 := by
    apply setIntegral_mono_on (moment_int h hs (by norm_num))
      (moment_int (hG.mul (div_pos hp ht)) hs (by norm_num)) measurableSet_Ioi
    intro y hy
    have hy' : 0<y := hy
    have hu : F y ≤ F 1/T s 1*high s (T s 1) y := by
      rw [BP.high,mul_add,div_mul_cancel₀ _ ht.ne']
      rcases le_or_gt y 1 with he|he
      · exact (h.mono hy (mem_Ioi.mpr zero_lt_one) he).trans
          (le_add_of_nonneg_left (mul_nonneg (div_pos hp ht).le (T_pos s hy').le))
      refine le_add_of_le_of_nonneg ?_ hp.le
      rw [div_mul_eq_mul_div,le_div_iff₀ ht]
      exact (mul_comm _ _).trans_le ((h.ratio 1 y zero_lt_one he).trans_eq (mul_comm _ _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (h.pos y hy').le hu n) (Real.exp_pos _).le) (pow_nonneg hy'.le _)
  rw [moment_scale,div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos ht _)] at he
  rw [div_le_iff₀ hd]
  simpa only [F,profile_mass hf hn,one_mul] using he

/-- The dimensional factor is independent of the base body, the peak,
the facet count, and the choice of the density. -/
theorem uniform_probe (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ k>0, ∀ (f : Space n → ℝ), Law s f → ∀ c : ℝ, 0<c →
      (∀ (z : Space n), ∀ a∈Ioo (1:ℝ) 2, ∀ b∈Ioo (3:ℝ) 4,
        c≤delta (chart (level f a) z) (chart (level f b) z)) →
      k*c≤FP.dist s f := by
  have ht := T_pos s zero_lt_one
  have hG := high_arc s ht.le
  have hd := mass_pos hG hs
  refine ⟨(T s 1^n/moment n (high s (T s 1)) 0)*Real.exp (-4)/8,by positivity,?_⟩
  intro f hf c hc hh
  have hL : PR.Solid (level f 1) := ⟨hf.level_compact _,hf.level_convex _,hf.vol_pos zero_lt_one⟩
  have he : ∀ y∈Ioo (1:ℝ) 4, volRadius (level f 1)≤volRadius (level f y) := by
    intro y hy
    have h := profile_arc hf hn
    have hm := pow_le_pow_left₀ (h.pos _ zero_lt_one).le (h.mono (mem_Ioi.mpr zero_lt_one)
      (mem_Ioi.mpr (zero_lt_one.trans hy.1)) hy.1.le) n
    rw [profile_pow hf hn,profile_pow hf hn] at hm
    exact Real.rpow_le_rpow measureReal_nonneg (le_of_mul_le_mul_left hm hf.M_eq.1) (by positivity)
  apply le_trans _ (tv_lower hf hn hs le_rfl hf.M_eq.1 (vol_pos hL) he hh)
  have hp := profile_floor hn hs hf
  rw [profile_pow hf hn] at hp
  rw [volRadius,one_div,Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne']
  linarith only [mul_le_mul_of_nonneg_right hp (mul_pos hc (Real.exp_pos (-4))).le]

end Planar.PC