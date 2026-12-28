import ODMeasure
import ODCommon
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


variable {a : ℕ → Dual 2 → ℝ}

def variation (K : Profile₂) (U : Dual 2 → ℝ) := ∫ ω, (K.r ω)^2*U (normal K ω) ∂σ 2

theorem Sweep.mass_limit (hg : closeTo K G) (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hx : Sweep a U) :
    Tendsto (fun j => (volume.real (slice (G j) (δ j) (a j))-volume.real (G j).body)/δ j) atTop
      (𝓝 (variation K U)) := by
  have hz : Sweep (fun _ _ => 0) (fun _ => 0) :=
    ⟨fun _ => continuous_const,fun _ _ _ _ => (mul_zero _).symm,
      fun _ _ _ _ _ => tendsto_const_nhds⟩
  have he (j : ℕ) : slice (G j) (δ j) (fun _ => 0)=(G j).body := by
    ext x
    simp only [slice,mul_zero,add_zero,mem_setOf_eq]
    exact ⟨NL.from_ht (solid _),fun h p => NL.le_ht (solid _) h p⟩
  simpa only [variation,he,sub_zero] using Sweep.signed_limit hg hd ht hx hz

theorem square_rate {δ A B : ℕ → ℝ} {v : ℝ}
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hb : Tendsto B atTop (𝓝 1))
    (he : Tendsto (fun j => (A j-B j)/δ j) atTop (𝓝 v)) :
    Tendsto (fun j => (Real.sqrt (B j/A j)-1)/δ j) atTop (𝓝 (-v/2)) := by
  have ha : Tendsto A atTop (𝓝 1) := by
    have hh := (he.mul ht).add hb
    rw [mul_zero,zero_add] at hh
    exact hh.congr' (Eventually.of_forall fun j => by simp only [div_mul_cancel₀ _ (hd j).ne',sub_add_cancel])
  have hr := (hb.div ha one_ne_zero).sqrt
  rw [div_one,Real.sqrt_one] at hr
  have hl := he.neg.div (ha.mul (hr.add_const 1)) (by norm_num)
  rw [show (1:ℝ)*(1+1)=2 by norm_num] at hl
  refine hl.congr' ?_
  filter_upwards [ha.eventually_const_lt zero_lt_one,hb.eventually_const_lt zero_lt_one] with j hj hk
  have hh := Real.sq_sqrt (div_pos hk hj).le
  have hp := hd j
  have hq : 0<Real.sqrt (B j/A j)+1 := by positivity
  change -((A j-B j)/δ j)/(A j*(Real.sqrt (B j/A j)+1))=_
  generalize Real.sqrt (B j/A j)=r at hh hq ⊢
  rw [div_eq_div_iff (mul_pos hj hq).ne' hp.ne',neg_mul,div_mul_cancel₀ _ hp.ne']
  have hi := (eq_div_iff hj.ne').mp hh
  linarith only [hi]

end Planar.OD
