import BBUVol
import BBYBase
import BBXBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBU
open BBG Dimension Ref HG BAV NP
variable {n : ℕ} {s c d y r t a b z u v w ε η ρ δ X : ℝ} {K P W A : Set (Space n)}
  {x p : Space n} {f g : Space n → ℝ}

def inc (n : ℕ) (ε d a : ℝ) :=
  (∑ i ∈ Finset.range n, (ε+d*a)^i*ε^(n-1-i))*a/(n.factorial:ℝ)

def cone (n : ℕ) (ε d t x : ℝ) :=
  (min t x)^n*((ε+d*t)/t)^(n-1)/(n.factorial:ℝ)

def extra (n : ℕ) (ε d r t x : ℝ) :=
  cone n ε d t x + (inc n ε d x-inc n ε d (min t x)) +
    (inc n ε d x-inc n ε d (min r x))

def miss (n : ℕ) (ε d r t x : ℝ) :=
  extra n ε d r t x + (inc n ε d t + inc n ε d r -
    t*(ε+d*t)^(n-1)/(n.factorial:ℝ) - 2*inc n ε d x)

theorem power (n : ℕ) (ε d a : ℝ) :
    (ε+d*a)^n/(n.factorial:ℝ) = ε^n/(n.factorial:ℝ)+d*inc n ε d a := by
  have h := geom_sum₂_mul (ε+d*a) ε n
  rw [add_sub_cancel_left] at h
  unfold inc
  rw [← sub_eq_iff_eq_add',←sub_div,←h]
  ring

theorem min_depth (hd : 0<d) (ε t X : ℝ) :
    min (ε+d*t) (ε+d*X) = ε+d*min t X := by
  rcases le_total t X with h|h
  · rw [min_eq_left h,min_eq_left (add_le_add_left (mul_le_mul_of_nonneg_left h hd.le) _)]
  rw [min_eq_right h,min_eq_right (add_le_add_left (mul_le_mul_of_nonneg_left h hd.le) _)]

theorem apex (hn : 1<n) (hd : 0<d) (ε t X : ℝ) :
    (d*min t X)^n*((ε+d*t)/(d*t))^(n-1)/(n.factorial:ℝ) = d*cone n ε d t X := by
  have h : (ε+d*t)/(d*t)=((ε+d*t)/t)/d := by rw [div_div, mul_comm t]
  rw [cone,h,mul_pow,div_pow (a:= (ε+d*t)/t)]
  have he : d^n=d^(n-1)*d := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤n)]
  rw [he]
  by_cases ht : t=0
  · simp [ht,zero_pow (show n-1≠0 by omega)]
  field_simp
  ring

theorem ratios (hn : 1<n) (hd : 0<d) (ε r t X : ℝ) :
    surplus n ε (ε+d*t) (ε+d*r) (ε+d*X) = d*extra n ε d r t X ∧
    deficit n ε (ε+d*t) (ε+d*r) (ε+d*X) = d*miss n ε d r t X := by
  have h : surplus n ε (ε+d*t) (ε+d*r) (ε+d*X) = d*extra n ε d r t X := by
    rw [surplus,capPrice,min_depth hd,min_depth hd,add_sub_cancel_left,add_sub_cancel_left,
      apex hn hd,sub_div,sub_div,power,power,power,extra]
    ring
  refine ⟨h,?_⟩
  rw [deficit,h,base,add_sub_cancel_left,sub_div,add_div,
    mul_div_assoc (2:ℝ),power,power,power,miss]
  ring

end Planar.BBU

