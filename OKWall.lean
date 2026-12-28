import OKCut

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {e : ℝ}

def wall (b e t : ℝ) := ∫ r, |e*(t*r)-b| ∂LB.unit

theorem identities (b e t : ℝ) :
    oneSide b e t = (wall b e t + (e*t/2-b))/2 ∧
    oneSide (-b) (-e) t = (wall b e t - (e*t/2-b))/2 := by
  let f := fun r => e*(t*r)-b
  have hi : Integrable f LB.unit :=
    ((show Continuous f by unfold f;fun_prop).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have he : (∫ r, f r ∂LB.unit) = e*t/2-b := by
    have hh : Integrable (fun r : ℝ => r) LB.unit :=
      ((continuous_id' : Continuous fun r : ℝ => r).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    unfold f
    rw [integral_sub ((hh.const_mul t).const_mul e) (integrable_const _),
      integral_const_mul,integral_const_mul,integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    unfold LB.unit JW.unit
    rw [← intervalIntegral.integral_of_le zero_le_one,integral_id]
    ring
  have h₁ (r : ℝ) : max (e*(t*r)-b) 0 = (|f r| + f r)/2 := by
    change max (f r) 0 = _
    rcases le_total 0 (f r) with h|h
    · rw [max_eq_left h,abs_of_nonneg h];ring
    rw [max_eq_right h,abs_of_nonpos h];ring
  have h₂ (r : ℝ) : max (-e*(t*r)- -b) 0 = (|f r| - f r)/2 := by
    rw [show -e*(t*r)- -b = -f r by unfold f;ring]
    rcases le_total 0 (f r) with h|h
    · rw [max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h];ring
    rw [max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h];ring
  unfold oneSide
  simp_rw [h₁,h₂,integral_div,integral_add hi.abs hi,integral_sub hi.abs hi,he]
  exact ⟨rfl,rfl⟩

def q₂ (u γ b d e t : ℝ) := γ*t*(1-(u+1)*b-(d-e/2)*t)
def cost₂ (u b d e t : ℝ) := |1-u*b-d*t| + wall b e t
def C₂ (u b d e : ℝ) := rem₂ u b d e + d*b

theorem bal_diff (q : ℝ) (A B : Set E) (ha : IsCompact A) (hb : IsCompact B) :
    bal q A B = max (volume.real (A \ B) - q/2) (volume.real (B \ A) + q/2) := by
  have h₁ := measureReal_diff_add_inter (μ:=volume) hb.measurableSet ha.measure_lt_top.ne
  have h₂ := measureReal_diff_add_inter (μ:=volume) ha.measurableSet hb.measure_lt_top.ne
  rw [inter_comm B A] at h₂
  have hs (a b c : ℝ) : max a b - c = max (a-c) (b-c) := by
    rcases le_total a b with h|h
    · rw [max_eq_right h,max_eq_right (sub_le_sub_right h c)]
    rw [max_eq_left h,max_eq_left (sub_le_sub_right h c)]
  rw [bal_eq q A B ha hb,hs]
  congr 1 <;> linarith

theorem blade_bound (hg : γ∈Icc (0:ℝ) 1) (ht : 0<t) (hu : 0<u)
    (hb : 0≤b) (hd : 0≤d) (he : 0≤e) (h : γ*e*(1+u)≤1) :
    bal (q₂ u γ b d e t) (LB.slice u γ t) (tilted u γ b e d t) ≤
      γ*t/2*cost₂ u b d e t + γ^2*C₂ u b d e*(t+1)^2 := by
  have hp := hg.1
  obtain ⟨h₁,h₂⟩ := differences hg ht hu hb hd he h
  rw [bal_diff _ _ (tilted u γ b e d t) (LB.compact ..)
    (shell_compact (blade_solid hu hp he hd h).1 _ _),max_le_iff]
  have h₃ : max (1-side u γ b d t) 0 ≤ (|1-u*b-d*t|+(1-u*b-d*t))/2 + γ*d*b := by
    unfold side
    rw [max_le_iff]
    constructor <;> linarith only [le_abs_self (1-u*b-d*t),neg_le_abs (1-u*b-d*t),
      mul_nonneg (mul_nonneg hp hd) hb]
  have h₄ : max (side u γ b d t-1) 0 ≤ (|1-u*b-d*t|-(1-u*b-d*t))/2 + γ*d*b := by
    unfold side
    rw [max_le_iff]
    constructor <;> linarith only [le_abs_self (1-u*b-d*t),neg_le_abs (1-u*b-d*t),
      mul_nonneg (mul_nonneg hp hd) hb]
  have hv := mul_le_mul_of_nonneg_left (show t≤(t+1)^2 by nlinarith only [ht,sq_nonneg t])
    (show 0≤γ^2*d*b by positivity)
  obtain ⟨hq,hr⟩ := identities b e t
  rw [hq] at h₁
  rw [hr] at h₂
  unfold cost₂ q₂ C₂
  constructor
  · linarith only [h₁,mul_le_mul_of_nonneg_left h₃ (mul_nonneg hp ht.le),hv]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₄ (mul_nonneg hp ht.le),hv]

end Planar.OK
