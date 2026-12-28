import OKArea

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

def κ (b d : ℝ) := 1+|b|+|d|
def C₀ (u b d : ℝ) := (u+1)*κ b d + 2*(|(u-1)/2|+1)*(κ b d)^2
def q (u γ a b d t : ℝ) := γ*t*(1-lin u (a+b*t) (a+d*t))
def cost (u a b d t : ℝ) := u*|a+b*t| + |1-(a+d*t)|

theorem slope_bound (ha : a∈Icc (0:ℝ) 1) (hγ : γ∈Icc (0:ℝ) 1) (ht : 0≤t)
    (hb : |b|+1≤k) :
    |a+b*(t+γ*a)|≤k*(t+1) ∧ |a+b*(t+γ*a)-(a+b*t)| ≤ γ*k := by
  have ha' := ha.1
  have hγ' := hγ.1
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg ha',abs_of_nonneg (by positivity : 0≤t+γ*a)]
    have hga := mul_le_one₀ hγ.2 ha' ha.2
    linarith only [mul_le_mul_of_nonneg_left hga (abs_nonneg b),ha.2,
      mul_le_mul_of_nonneg_right hb (show 0≤t+1 by positivity),ht]
  rw [show a+b*(t+γ*a)-(a+b*t)=γ*(b*a) by ring,abs_mul,abs_mul,
    abs_of_nonneg hγ',abs_of_nonneg ha']
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) ha.2).trans
    (by linarith only [hb])) hγ'

theorem shell_bound (hu : 0<u) (hγ : γ∈Icc (0:ℝ) 1) (ht : 0<t)
    (ha : a∈Icc (0:ℝ) 1) (hb : b≤d) (h : 0<1+γ*b) :
    bal (q u γ a b d t) (LB.slice u γ t) (shell (tr u 1 γ b d) 0 (t+γ*a)) ≤
      γ*t/2*cost u a b d t + γ^2*C₀ u b d*(t+1)^2 := by
  have hg := hγ.1
  have ha' := ha.1
  have hp : 0<t+γ*a := by positivity
  rw [tr_shell _ _ _ _ _ _ hp,← tr_zero]
  have hx : 0≤t+γ*(a+b*(t+γ*a)) := by linarith only [mul_pos hp h]
  have hxy : a+b*(t+γ*a)≤a+d*(t+γ*a) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hb hp.le)
  have h₁ : |b|+1≤κ b d := by unfold κ;linarith only [abs_nonneg d]
  have h₂ : |d|+1≤κ b d := by unfold κ;linarith only [abs_nonneg b]
  have hk : 1≤κ b d := by linarith only [h₁,abs_nonneg b]
  have hk' : 1≤κ b d*(t+1) := one_le_mul_of_one_le_of_one_le hk (by linarith only [ht])
  obtain ⟨hb',he⟩ := slope_bound ha hγ ht.le h₁
  obtain ⟨hd',hf⟩ := slope_bound ha hγ ht.le h₂
  refine (bal_bound hu hg ht.le hx hxy hk' hb' hd' he hf).trans ?_
  have ht' : t≤(t+1)^2 := by nlinarith only [sq_nonneg t,ht]
  have h₃ : 0≤γ^2*(u+1)*κ b d := by have := hk.trans' zero_le_one;positivity
  unfold C₀ cost
  linarith only [mul_le_mul_of_nonneg_left ht' h₃]

end Planar.OK
