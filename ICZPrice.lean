import ICZQuantile
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.ICZ
open Ref XT YH
variable {n : ℕ} {s c d y z : ℝ}


theorem weight_scale (hn : 0<n) (hp : 0<1+s) (y : ℝ) :
    w (n-1) (s/(1+s)) ((1+s)*y) =
      (1+s)^(n-1)*(w (n-1) s y-s*w n s y) := by
  have he : Real.exp (-s*y) = 1-s*T s y := by
    by_cases h : s=0
    · simp [h]
    rw [T,if_neg h,mul_div_cancel₀ _ h]
    ring
  unfold w
  rw [T_scale hp,show -((1+s)*y) = -y + -s*y by ring,Real.exp_add,he,mul_pow,
    show T s y^n=T s y^(n-1)*T s y by rw [←pow_succ,Nat.sub_add_cancel hn]]
  ring

theorem massTo_scale (hn : 0<n) (hp : 0<1+s) (hy : 0<y) :
    (n:ℝ)/(1+s)^n * massTo (n-1) (s/(1+s)) ((1+s)*y) = massTo n s y + w n s y := by
  have h := intervalIntegral.integral_comp_mul_left (a:=0) (b:=y)
    (w (n-1) (s/(1+s))) hp.ne'
  rw [mul_zero,intervalIntegral.integral_of_le hy.le,
    intervalIntegral.integral_of_le (mul_pos hp hy).le,smul_eq_mul] at h
  simp_rw [weight_scale hn hp] at h
  have hi (k : ℕ) : IntegrableOn (w k s) (Ioc 0 y) :=
    (w_cont k s).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_const_mul,integral_sub (hi _) ((hi _).const_mul _),integral_const_mul] at h
  rw [massTo,massTo,←w_primitive hn s hy]
  rw [show (1+s)^n=(1+s)^(n-1)*(1+s) by rw [←pow_succ,Nat.sub_add_cancel hn]]
  field_simp at h ⊢
  linear_combination -(n:ℝ)*h

theorem bStar_mass (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    massTo n s (bStar n s c) + w n s (bStar n s c) = (1+c)*FG.J n s 0/2 := by
  rw [←massTo_scale (by omega : 0<n) (scale_pos hn hs) (bStar_pos hn hs hc),
    scale_b hn hs,massTo,b_mass (reduced_pos hn hs) hc,scale_mass hn hs]
  ring

theorem bStar_unique (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (hy : 0<y)
    (h : massTo n s y + w n s y = (1+c)*FG.J n s 0/2) : bStar n s c=y := by
  have hp := scale_pos hn hs
  rw [←massTo_scale (by omega : 0<n) hp hy,scale_mass hn hs] at h
  apply mul_left_cancel₀ hp.ne'
  rw [scale_b hn hs]
  apply b_unique (reduced_pos hn hs) hc (mul_pos hp hy)
  apply mul_left_cancel₀ (by positivity : (n:ℝ)/(1+s)^n≠0)
  exact h.trans (by ring)

theorem priceStar_formula (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    priceStar n s c = 2*(w (n-1) s (bStar n s c)-s*w n s (bStar n s c))/FG.J n s 0 := by
  have hp := scale_pos hn hs
  have hm : (1:ℝ)<n := by exact_mod_cast hn
  have hp' := sub_pos.mpr hm
  have hj := FG.J_pos (reduced_pos hn hs)
  rw [priceStar,price_formula (by omega) (reduced_pos hn hs) hc,←scale_b hn hs,
    weight_scale (by omega) hp,scale_mass hn hs,factor,Nat.cast_sub (by omega : 1≤n),Nat.cast_one,
    show (1+s)^n=(1+s)^(n-1)*(1+s) by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
  field_simp
  ring

end Planar.ICZ
