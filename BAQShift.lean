import Mathlib.Analysis.Calculus.DSlope
import BAQDef
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension JS JGTV ND Ref BP
variable {n : ℕ} {s u v y c : ℝ} {f : Space n → ℝ}
  {F : ℕ → Space n → ℝ} {U : ℕ → Set (Space n)} {a : ℝ}


variable {b : ℝ}

theorem chain {g : ℝ → ℝ} {x t : ℝ} {X d : ℕ → ℝ}
    (hg : HasDerivAt g t x) (hx : Tendsto X atTop (𝓝 x))
    (ht : Tendsto (fun j => (X j - x)/d j) atTop (𝓝 a)) :
    Tendsto (fun j => (g (X j) - g x)/d j) atTop (𝓝 (a*t)) := by
  have hr := (continuousAt_dslope_same.mpr hg.differentiableAt).tendsto.comp hx
  rw [dslope_same,hg.deriv] at hr
  refine (ht.mul hr).congr' (Eventually.of_forall fun j => ?_)
  rw [Function.comp_apply,div_mul_eq_mul_div,← smul_eq_mul,sub_smul_dslope]

/-- The secant offset can be much larger than the square root of
the deficit. The exact time change must precede the expansion. -/
theorem shift_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s))
    (hv : Tendsto (fun j => (volume.real (U j)-1)/Real.sqrt (V.errorV s (F j))) atTop
      (𝓝 (-a*(n:ℝ)*YH.q n s*b))) :
    Tendsto (fun j => shift s u v (F j) (U j)) atTop (𝓝 0) ∧
    Tendsto (fun j => (shift s u v (F j) (U j) - clockAt s u v (F j)) /
      Real.sqrt (V.errorV s (F j))) atTop (𝓝 (a*b)) ∧
    Tendsto (fun j => (T (-s) (shift s u v (F j) (U j)) - offsetF s u v (F j)) /
      Real.sqrt (V.errorV s (F j))) atTop (𝓝 (a*b)) := by
  let d := fun j => Real.sqrt (V.errorV s (F j))
  let B := fun j => amount s u v (F j) (clockAt s u v (F j))
  let R := fun j => B j * volume.real (U j)
  let l := fun j => -(Real.log (R j)/(1+(n:ℝ)*s))
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using ((error_limit n s).comp hf).sqrt
  have hp : ∀ᶠ j in atTop, 0<d j :=
    (hf.eventually (near_data n s)).mono fun j hj => Real.sqrt_pos.mpr hj.2
  have h₁ := amount_limit hn hs h hf
  have hB : Tendsto B atTop (𝓝 1) := by
    have hh := (h₁.mul hd).add_const 1
    rw [mul_zero,zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hp] with j hj
    change (B j-1)/d j*d j+1=B j
    rw [div_mul_cancel₀ _ hj.ne',sub_add_cancel]
  have hR : Tendsto (fun j => (R j-1)/d j) atTop (𝓝 (-a*(n:ℝ)*YH.q n s*b)) := by
    have hh := (hB.mul hv).add h₁
    rw [one_mul,add_zero] at hh
    refine hh.congr' (Eventually.of_forall fun j => ?_)
    change B j*((volume.real (U j)-1)/d j) + (B j-1)/d j = (B j*volume.real (U j)-1)/d j
    ring
  have hr : Tendsto R atTop (𝓝 1) := by
    have hh := (hR.mul hd).add_const 1
    rw [mul_zero,zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hp] with j hj
    rw [div_mul_cancel₀ _ hj.ne', sub_add_cancel]
  have hl : Tendsto (fun j => l j/d j) atTop (𝓝 (a*b)) := by
    have hh := ((chain (Real.hasDerivAt_log one_ne_zero) hr hR).div_const (1+(n:ℝ)*s)).neg
    rw [Real.log_one,inv_one,mul_one,show -(-a*(n:ℝ)*YH.q n s*b/(1+(n:ℝ)*s)) = a*b by
      have hn' : (n:ℝ) ≠ 0 := by positivity
      unfold YH.q
      field_simp
      ring] at hh
    refine hh.congr' (Eventually.of_forall fun j => ?_)
    unfold l
    rw [sub_zero]
    ring
  have hl' : Tendsto l atTop (𝓝 0) := by
    have hh := hl.mul hd
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hp] with j hj
    rw [div_mul_cancel₀ _ hj.ne']
  have hc := (offset_limit hn hs h).comp hf
  have h₀ : Tendsto (fun j => clockAt s u v (F j)) atTop (𝓝 0) := by
    simpa only [clockAt,show BP.time (-s) 0=0 by simp [BP.time],Function.comp_def] using
      (LB.time_cont (-s)).tendsto.comp hc
  have ht (j) : shift s u v (F j) (U j) = clockAt s u v (F j) + l j := sub_eq_add_neg _ _
  refine ⟨by simpa only [ht,add_zero] using h₀.add hl',hl.congr' ?_,?_⟩
  · filter_upwards with j
    rw [ht,add_sub_cancel_left]
  have hT := chain (T_deriv (-s) 0) hl' (by simpa only [sub_zero] using hl :
    Tendsto (fun j => (l j-0)/d j) atTop (𝓝 (a*b)))
  simp only [T_zero,sub_zero,mul_zero,Real.exp_zero,mul_one] at hT
  have he := (h₀.const_mul (- -s)).rexp.mul hT
  rw [mul_zero,Real.exp_zero,one_mul] at he
  have hx := hc.const_mul (-s)
  rw [mul_zero] at hx
  refine he.congr' ?_
  filter_upwards [hf.eventually (near_cross hn hs h),hx.eventually_lt_const zero_lt_one] with j hj hv'
  have hei : T (-s) (clockAt s u v (F j))=offsetF s u v (F j) :=
    (inverse_offset hj.2.1 hv').2
  rw [ht,T_add,hei,add_sub_cancel_left,mul_div_assoc]

end Planar.BAQ
