import FSAffine
import FSHHinge

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

def residual (s a y : ℝ) := min (T s y) (T s a) - (FSH.base s a + FSH.slope s a*T s y)
def penalty (s a : ℝ) := ∫ y, |residual s a y| ∂noise
def armDiff (s : ℝ) (R : ℝ → ℝ) (b u : ℝ) :=
  ∫ y in I, Real.exp (-y)*|R (T s y)-(b+u*T s y)|

theorem residual_int (hs : 0 < 1+s) (a : ℝ) : Integrable (residual s a) noise :=
  (min_int hs a).sub ((integrable_const _).add ((lin_int hs).const_mul _))

theorem penalty_le (hs : 0 < 1+s) (ha : 0 ≤ a) :
    penalty s a ≤ Real.exp (-((1+s)*a))*a^2 := by
  rw [penalty,noise_int,integral_Ici_eq_integral_Ioi]
  exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp (FSH.hinge hs ha)

theorem penalty_lt (hs : 0 < 1+s) (ha : 0 < a) :
    penalty s a < Real.exp (-((1+s)*a))*a^2 := by
  rw [penalty,noise_int,integral_Ici_eq_integral_Ioi]
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp (FSH.hinge_lt hs ha)

theorem norm_int (s a : ℝ) : (∫ y, ‖residual s a y‖ ∂noise) = penalty s a := by
  simp only [Real.norm_eq_abs,penalty]

variable (h : Mix s R α β A) (hs : 0 < 1+s)
include h

theorem Mix.meas_prod :
    AEStronglyMeasurable (Function.uncurry (fun u => residual s (A u)))
      ((volume.restrict I).prod noise) := by
  have hm : Measurable (fun z : ℝ × ℝ => A z.1) := h.meas.comp measurable_fst
  have ht := (T_continuous s).measurable
  exact ((ht.comp measurable_snd).min (ht.comp hm) |>.sub (((FSH.base_meas s).comp hm).add
    (((FSH.slope_meas s).comp hm).mul (ht.comp measurable_snd)))).aestronglyMeasurable

include hs

theorem Mix.prod_int :
    Integrable (Function.uncurry (fun u => residual s (A u)))
      ((volume.restrict I).prod noise) := by
  apply (integrable_prod_iff h.meas_prod).mpr
  constructor
  · filter_upwards with u
    exact residual_int hs (A u)
  refine (h.cost hs).1.mono' h.meas_prod.norm.integral_prod_right' ?_
  filter_upwards with u
  change ‖∫ y, ‖residual s (A u) y‖ ∂noise‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),norm_int]
  exact penalty_le hs (h.nn _)

theorem Mix.residual_eq (hy : 0 < y) :
    R (T s y)-(intercept s α A + slope s β A*T s y) = ∫ u in I, residual s (A u) y := by
  simp only [residual]
  have hi : IntegrableOn (fun u => FSH.base s (A u) + FSH.slope s (A u)*T s y) I :=
    (h.int_base hs).add ((h.int_slope' hs).mul_const _)
  have he := h.rep _ (PR.time_mem s hy)
  rw [he.2,integral_sub he.1 hi,integral_add (h.int_base hs)
      ((h.int_slope' hs).mul_const _),integral_mul_const,intercept,slope]
  ring

theorem Mix.arm_le :
    armDiff s R (intercept s α A) (slope s β A) ≤ ∫ u in I, penalty s (A u) := by
  have hi := h.prod_int hs
  have hh : (∫ u in I, penalty s (A u)) =
      ∫ y, ∫ u in I, |residual s (A u) y| ∂volume ∂noise :=
    integral_integral_swap (f:=fun u y => |residual s (A u) y|) hi.abs
  rw [hh,armDiff,I,← integral_Ici_eq_integral_Ioi,← noise_int]
  have he : (fun y => R (T s y) - (intercept s α A + slope s β A*T s y)) =ᵐ[noise]
      (fun y => ∫ u in I, residual s (A u) y) := by
    filter_upwards [ae_pos] with y hy
    exact h.residual_eq hs hy
  refine integral_mono_ae (hi.integral_prod_right.congr he.symm).abs hi.abs.integral_prod_right ?_
  filter_upwards [he] with y hy
  rw [hy,← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ:=volume.restrict I) (fun u => residual s (A u) y)

omit h in
theorem arm (hr : MT.Adm (BP.interval s) R) :
    ∃ b u : ℝ, 0 ≤ b ∧ 0 ≤ u ∧ 0 ≤ cost s R ∧ b+u/(1+s)=raw s R 0 ∧
      b ≤ bias s R + factor s * cost s R ∧ armDiff s R b u ≤ cost s R := by
  obtain ⟨α,β,A,h⟩ := mixture hr
  obtain ⟨ha,hb,hc,hm,hl⟩ := h.param hs
  refine ⟨_,_,ha,hb,hc,hm,hl,(h.arm_le hs).trans ?_⟩
  rw [(h.cost hs).2]
  exact integral_mono (h.prod_int hs).abs.integral_prod_left (h.cost hs).1
    (fun u => penalty_le hs (h.nn u))

end Planar.FS
