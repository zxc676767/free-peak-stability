import BBUScale
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBU
open BBG Dimension Ref HG BAV NP
variable {n : ℕ} {s c d y r t a b z u v w ε η ρ δ X : ℝ} {K P W A : Set (Space n)}
  {x p : Space n} {f g : Space n → ℝ}

theorem at_zero (hn : 1<n) (ε r : ℝ) :
    inc n ε 0 r = BBX.area n ε*r ∧
      r*ε^(n-1)/(n.factorial:ℝ) = BBX.area n ε*r/n := by
  have hp : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hf : (n.factorial:ℝ)=n*((n-1).factorial:ℝ) := by
    norm_cast
    conv => lhs; rw [show n=n-1+1 by omega,Nat.factorial_succ, Nat.sub_add_cancel (show 1≤n by omega)]
  simp only [inc,zero_mul,add_zero,geom_sum₂_self,BBX.area,hf]
  constructor <;> field_simp <;> ring

theorem minim (ht : 0<t) (X : ℝ) : min t X=t*min 1 (X/t) := by
  rw [mul_min_of_nonneg _ _ ht.le,mul_one,mul_div_cancel₀ _ ht.ne']

theorem strip (r X : ℝ) : X-min r X=max (X-r) 0 := by
  rcases le_total r X with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
  rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),sub_self]

theorem inc_cone (hn : 1<n) (ht : 0<t) (ε X : ℝ) :
    cone n ε 0 t X=BBX.area n ε*t/n*(min 1 (X/t))^n := by
  rw [cone,zero_mul,add_zero,minim ht,mul_pow,div_pow,←(at_zero hn ε t).2]
  have he : t^n=t^(n-1)*t := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤n)]
  rw [he]
  field_simp
  ring

theorem coefficients (hn : 1<n) (ht : 0<t) (ε r X : ℝ) :
    extra n ε 0 r t X=BBX.area n ε*BBY.minus n r t X ∧
    miss n ε 0 r t X=BBX.area n ε*BBY.plus n r t X := by
  have hp : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have ha : X*(min 1 (X/t))^(n-1) = t*(min 1 (X/t))^n + (X-min t X) := by
    rcases le_total t X with h|h
    · rw [min_eq_left h,min_eq_left ((one_le_div ht).mpr h),one_pow,one_pow]
      ring
    rw [min_eq_right h,min_eq_right ((div_le_one ht).mpr h),sub_self,add_zero]
    conv => rhs; rhs; rw [show n=n-1+1 by omega,pow_succ]
    field_simp
    ring
  have hs : max (r-X) 0=r-min r X := by rw [min_comm,strip]
  simp only [miss,extra,(at_zero hn ε _).1,inc_cone hn ht,zero_mul,add_zero,
    (at_zero hn ε t).2,BBY.minus,BBY.plus,←strip,hs,ha]
  constructor <;> field_simp <;> ring

end Planar.BBU
