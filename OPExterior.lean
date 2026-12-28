import OPAsymptote
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension JS JGTV ND Ref
variable {n m : ℕ} {s u v y a t c E : ℝ}
  {f : Space n → ℝ}

open LU
variable {F : ℕ → Space (m+2) → ℝ} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {o w : ℕ → Space (m+2)} {z : Space (m+2)}
  {K : Set (Space (m+2))} {C : ℕ → Set (Space (m+2))}
  {g : NJ.Dir (m+2) → ℝ}

variable {x b d : ℝ}

def rate (s u v : ℝ) (f : Space n → ℝ) (y : ℝ) :=
  |profile s f y-secant s u v f y|/V.errorV s f

def weightNow (s u v y : ℝ) (f : Space n → ℝ) :=
  Real.exp (-y)*|q u v y| * |divided n (profile s f y) (secant s u v f y)|

theorem rate_identity (s u v y : ℝ) (f : Space n → ℝ) :
    bills s u v f y=weightNow s u v y f*rate s u v f y := by
  rw [bills,weightNow,rate,diff,abs_mul,Real.abs_exp,abs_sub_comm,divided_eq,abs_mul]
  ring


theorem left_slant (hf : 0<V.errorV s f)
    (hc : Cross s u v (profile s f) (secant s u v f))
    (hy : 0<y) (hy' : y<u) (hx : x∈Ioo u v) :
    (T s u-T s y)/(T s x-T s u)*rate s u v f x ≤ rate s u v f y := by
  have hu := hc.bends y u x hy hy' hx.1
  dsimp only at hu
  rw [hc.lo,sub_self,mul_zero] at hu
  rw [rate,rate,abs_of_nonneg (sub_nonneg.mpr (hc.middle hx.1.le hx.2.le)),
    abs_of_nonpos (sub_nonpos.mpr (hc.below hy hy')),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hf.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr (T_strict s hx.1))]
  linarith only [hu]

theorem right_slant (hf : 0<V.errorV s f)
    (hc : Cross s u v (profile s f) (secant s u v f))
    (hy : v<y) (hx : x∈Ioo u v) :
    (T s y-T s v)/(T s v-T s x)*rate s u v f x ≤ rate s u v f y := by
  have hu := hc.bends x v y (hc.left.trans hx.1) hx.2 hy
  dsimp only at hu
  rw [hc.hi,sub_self,mul_zero] at hu
  rw [rate,rate,abs_of_nonneg (sub_nonneg.mpr (hc.middle hx.1.le hx.2.le)),
    abs_of_nonpos (sub_nonpos.mpr (hc.above hy)),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hf.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr (T_strict s hx.2))]
  linarith only [hu]

end Planar.OP
