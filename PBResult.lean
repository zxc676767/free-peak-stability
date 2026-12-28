import PBCap
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PB
open Dimension ND Ref JS NA OD
variable {s u v a : ℝ} {F G : ℕ → Space 2 → ℝ} {P : ℕ → Space 2}
  {D : ℕ → Set (Space 2)} {l d : ℕ → ℝ} {j : ℕ} {g : Space 2 → ℝ}

private theorem cube_control {x c b e k : ℝ}
    (hx : 0≤x) (hc : 0≤c) (hb : 0≤b) (he : 0<e) (he' : e≤1)
    (hl : x-c≤b*e) (hu : c^3≤k*e^2) :
    x^3≤4*(k+b^3)*e^2 := by
  have h : (b*e)^3≤b^3*e^2 := by
    rw [mul_pow,pow_succ e 2]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) he') (by positivity)
  calc
    _ ≤ (c+b*e)^3 := pow_le_pow_left₀ hx (by linarith only [hl]) _
    _ ≤ 4*(c^3+(b*e)^3) := by
      linarith only [mul_nonneg (add_nonneg hc (mul_nonneg hb he.le)) (sq_nonneg (c-b*e))]
    _ ≤ _ := by linarith only [h,hu]

/-- The nonnegative cap above the input peak has mass at most a constant
times the variance deficit, including when the fitted clock is negative. -/
theorem cap_bound (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) (hd : ∀ j, 0<OD.rate s F j) (a : ℝ) :
    ∃ C>0, ∀ᶠ j in atTop, |V.Flat.small 2 s 0 (clockShift s u v F a j)|≤C*(OD.rate s F j)^2 := by
  obtain ⟨A,hA,hB⟩ := lost_bound s
  obtain ⟨_,_,hb⟩ := JS.near_bound (by decide) hs h
  obtain ⟨ht,hu⟩ := shift_limit hs h hf hd a
  have hq := ((T_continuous (-s)).tendsto 0).comp ht
  rw [T_zero] at hq
  have hv : Tendsto (OD.rate s F) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using ((error_limit 2 s).comp hf).sqrt
  have hk := V.coeff_pos (by decide) hs
  let b := |a|+1
  let k := 4/V.coeff 2 s
  have hp : 0<b := by unfold b; positivity
  have hk' : 0<k := by unfold k; positivity
  refine ⟨A*(4*(k+b^3)),by positivity,?_⟩
  filter_upwards [hf.eventually hb,hf.eventually (near_cross (by decide) hs h),
      hf.eventually (near_data 2 s),hq.eventually hB,
      hu.eventually_lt_const (show a<b from (le_abs_self a).trans_lt (lt_add_one _)),
      hv.eventually_lt_const zero_lt_one] with j hj hc hi hq' hu' hv'
  rcases le_or_gt (clockShift s u v F a j) 0 with ht' | ht'
  · rw [V.Flat.small,Ioc_eq_empty_of_le ht',setIntegral_empty,abs_zero]
    positivity
  have hd' : (OD.rate s F j)^2=V.errorV s (F j) := Real.sq_sqrt hi.2.le
  have hu₁ : (offsetF s u v (F j))^3 ≤ k*(OD.rate s F j)^2 := by
    rw [hd']
    exact hj.2.2.2
  have hz := T_pos (-s) ht'
  have hw := hq' hz.le
  change |V.Free.lost 2 s (T (-s) (clockShift s u v F a j))| ≤ _ at hw
  rw [V.Free.lost,BP.time_T] at hw
  rw [mul_assoc A]
  exact hw.trans (mul_le_mul_of_nonneg_left
    (cube_control hz.le hc.2.1 hp.le (hd j) hv'.le ((div_lt_iff₀ (hd j)).mp hu').le hu₁) hA.le)

/-- The contribution from the upper cap is negligible after division by
the scale of the first variation. -/
theorem cap_limit (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) (hd : ∀ j, 0<OD.rate s F j)
    (hg : ∀ᶠ j in atTop, Matches s u v F P D l d a j (G j)) :
    Tendsto (fun j => (∫ y in Iic (0:ℝ), priceGap s u v (M (F j))
      (level (F j) u) (level (F j) v) (G j) y)/OD.rate s F j) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := cap_bound hs h hf hd a
  have hv : Tendsto (OD.rate s F) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using ((error_limit 2 s).comp hf).sqrt
  have h₀ := hv.const_mul C
  rw [mul_zero] at h₀
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hc,hg] with j hj hgj
  rw [Function.comp_apply,cap_eq hs hgj,abs_div,abs_of_pos (hd j),div_le_iff₀ (hd j),mul_assoc,← sq]
  exact hj

end Planar.PB
