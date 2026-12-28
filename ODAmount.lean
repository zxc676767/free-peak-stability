import ODScalar
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

variable {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}


theorem amount_limit (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) :
    Tendsto (fun j => (amount s u v (F j) (clockAt s u v (F j))-1)/rate s F j)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hB⟩ := lost_bound s
  obtain ⟨A,hA,hD⟩ := near_bound (by decide) hs h
  have hh := (offset_limit (by decide) hs h).comp hf
  have h₁ := ((error_limit 2 s).comp hf).sqrt
  rw [Real.sqrt_zero] at h₁
  have h₂ := hh.const_mul (-s)
  rw [mul_zero] at h₂
  let D := 4/V.coeff 2 s
  have h₃ := ((error_limit 2 s).comp hf).const_mul (C*D)
  rw [mul_zero] at h₃
  have h₄ := h₁.const_mul (2*(A+C*D))
  rw [mul_zero] at h₄
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₄
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hf.eventually hD,hf.eventually (near_data 2 s),
    hf.eventually (near_cross (by decide) hs h),hh.eventually hB,
    h₂.eventually_lt_const zero_lt_one,h₃.eventually_lt_const (by norm_num : (0:ℝ)<1/2)]
    with j hj hi hc hb hx hv
  let r := V.Free.lost 2 s (offsetF s u v (F j))
  let e := V.errorV s (F j)
  have he : 0<e := hi.2
  have hr : |r|≤C*D*e := by
    rw [mul_assoc]
    exact (hb hc.2.1).trans (mul_le_mul_of_nonneg_left hj.2.2.2 hC.le)
  have h₅ : 1/2≤1-r := by
    have h₆ : |r|<1/2 := hr.trans_lt hv
    linarith only [(abs_lt.mp h₆).2]
  let a := amount s u v (F j) (clockAt s u v (F j))
  have ht : |(1-r)*(a-1)| ≤ (A+C*D)*e := by
    rw [show (1-r)*(a-1)=JS.mass s u v (F j)-1+r by
      rw [amount_eq hs hc.2.1 hx];change _=(1-r)*a-1+r;ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add hj.2.2.1 hr)
  rw [abs_mul,abs_of_pos (by linarith only [h₅] : 0<1-r)] at ht
  change |(a-1)/Real.sqrt e|≤2*(A+C*D)*Real.sqrt e
  rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr he),div_le_iff₀ (Real.sqrt_pos.mpr he),
    mul_assoc (2*(A+C*D)),← sq,Real.sq_sqrt he.le]
  linarith only [ht,mul_le_mul_of_nonneg_right h₅ (abs_nonneg (a-1))]

end Planar.OD
