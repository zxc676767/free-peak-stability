import LLBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LL
open Dimension ND BP Ref

variable {n : ℕ} {s u v a b t r C D ε : ℝ}
  {A B : Set (LI.E n)} {f : Space (n+1) → ℝ}

def coeff (n : ℕ) (C : ℝ) := 1+(8000*2^n+3*((n+1:ℕ):ℝ))*Real.sqrt C

theorem coeff_pos (n : ℕ) (C : ℝ) : 0 < coeff n C := by unfold coeff; positivity

theorem coeff_one (n : ℕ) (C : ℝ) : 1 ≤ coeff n C := by
  unfold coeff
  exact le_add_of_nonneg_right (by positivity)

theorem coeff_sqrt (n : ℕ) (C : ℝ) : Real.sqrt C ≤ coeff n C := by
  have h : 1 ≤ 8000*(2:ℝ)^n+3*((n+1:ℕ):ℝ) := by
    have h := one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=n)
    linarith only [h,Nat.cast_nonneg (α:=ℝ) (n+1)]
  exact (le_mul_of_one_le_left (Real.sqrt_nonneg C) h).trans (le_add_of_nonneg_left zero_le_one)

theorem scalar (hG : Gap n) (hC : 0<C) (hr : 0<r) (hr' : r≤1)
    (ht : (1+r^(n+1))/2 ≤ t) (hm : t ≤ ((1+r)/2)^(n+1) + C*ε) :
    8000*2^n*Real.sqrt (t-(1+r^(n+1))/2)+|1-r^(n+1)| ≤ coeff n C*Real.sqrt ε := by
  let N := ((n+1:ℕ):ℝ)
  have hN : 0<N := by unfold N;positivity
  let d := (1+r^(n+1))/2 - ((1+r)/2)^(n+1)
  have h := hG r hr hr'
  have hd : 0≤d := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h)
    (show 0<8*N^2 by positivity)
  have hε : d ≤ C*ε := by unfold d; linarith only [ht,hm]
  have he := hd.trans hε
  have hu : t-(1+r^(n+1))/2 ≤ C*ε := by unfold d at hd;linarith only [hm,hd]

  have hw : |1-r^(n+1)| ≤ 3*N*Real.sqrt (C*ε) := by
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤3*N*Real.sqrt (C*ε))).mp ?_
    rw [sq_abs,mul_pow,Real.sq_sqrt he]
    exact h.trans (mul_le_mul (show 8*N^2≤(3*N)^2 by nlinarith [sq_nonneg N]) hε hd (sq_nonneg _))
  have hx := add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu)
    (show (0:ℝ)≤8000*2^n by positivity)) hw
  rw [Real.sqrt_mul hC.le] at hx
  unfold coeff
  refine hx.trans ?_
  unfold N
  linarith only [Real.sqrt_nonneg ε]

end Planar.LL
