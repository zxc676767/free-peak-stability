import OKBalance
import OKTr

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {v w X Y D : ℝ}

theorem gapI (a b : ℝ) : a+b-2*min a b = |a-b| := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem gap_lin (u a b : ℝ) :
    lin u 0 1 + lin u a b - 2*lin u (min 0 a) (min 1 b) = u*|a| + |1-b| := by
  rw [← gapI 1 b,show |a| = 0+a-2*min 0 a by rw [gapI,zero_sub,abs_neg]]
  unfold lin;ring

theorem rem_le (ha : |a| ≤ k) (hb : |b| ≤ k) (u : ℝ) :
    |rem u a b| ≤ (|(u-1)/2|+1)*k^2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_pow,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha 2) (abs_nonneg _))
    (by rw [sq];exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))

theorem bal_bound (hu : 0<u) (hγ : 0≤γ) (ht : 0≤t) (ha : 0≤t+γ*a) (hab : a≤b)
    (hk : 1≤k) (hx : |a| ≤ k) (hy : |b| ≤ k)
    (hv : |a-v| ≤ D) (hw : |b-w| ≤ D) :
    bal (γ*t*(1-lin u v w)) (tr u t γ 0 1) (tr u t γ a b) ≤
      γ*t/2*(u*|v|+|1-w|) + γ*t*(u+1)*D + 2*γ^2*((|(u-1)/2|+1)*k^2) := by
  have hx' : |min 0 a| ≤ k := by rcases min_choice (0:ℝ) a with h|h <;> rw [h] <;> simp [hx]; linarith
  have hy' : |min 1 b| ≤ k := by rcases min_choice (1:ℝ) b with h|h <;> rw [h] <;> simp [hy,hk]
  have ht' : 0≤t+γ*min 0 a := by rw [mul_min_of_nonneg _ _ hγ,add_min,mul_zero,add_zero];exact le_min ht ha
  rw [bal_eq _ (tr u t γ 0 1) (tr u t γ a b) (LB.compact ..) (LB.compact ..),tr_inter hγ,tr_vol hu hγ
    (by simpa using ht : 0≤t+γ*0) zero_le_one,tr_vol hu hγ ha hab,
    tr_vol hu hγ ht' (min_le_min zero_le_one hab), show rem u 0 1 = 0 by simp [rem],
    sub_le_iff_le_add,max_le_iff]
  have h₁ : u*|a|+|1-b| ≤ u*|v|+|1-w|+(u+1)*D := by
    have h₁ : |a| ≤ |v| + D := by simpa only [show v+(a-v)=a by ring] using (abs_add_le v (a-v)).trans (add_le_add le_rfl hv)
    have h₂ : |1-b| ≤ |1-w| + D := by
      have h : |w-b| ≤ D := by rwa [abs_sub_comm]
      simpa only [sub_add_sub_cancel] using
        (abs_add_le (1-w) (w-b)).trans (add_le_add le_rfl h)
    linarith only [mul_le_mul_of_nonneg_left h₁ hu.le,h₂]
  rw [← gap_lin] at h₁
  have h₂ : |lin u a b-lin u v w| ≤ (u+1)*D := by
    rw [show lin u a b-lin u v w = u*(a-v)+(b-w) by unfold lin;ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos hu,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hv hu.le) hw
  have i := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hγ ht)
  have j := mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 (mul_nonneg hγ ht)
  have l := mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 (mul_nonneg hγ ht)
  have p := mul_le_mul_of_nonneg_left (abs_le.mp (rem_le hx hy u)).2 (sq_nonneg γ)
  have q := mul_le_mul_of_nonneg_left (abs_le.mp (rem_le hx' hy' u)).1 (sq_nonneg γ)
  have z : 0 ≤ γ^2*((|(u-1)/2|+1)*k^2) := by positivity
  simp only [show lin u 0 1 = 1 by simp [lin]] at i ⊢
  constructor <;> linarith only [i,j,l,p,q,z]

end Planar.OK
