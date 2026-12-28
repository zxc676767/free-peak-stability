import JAMixture
import JASecond

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


open JP

theorem coupled {P : ℕ → Measure ℝ} {n : ℕ → ℕ} {A L : ℕ → ℝ} {u v : ℝ}
    (hp : ∀ j, IsProbabilityMeasure (P j))
    (hi : ∀ j, Integrable (fun t : ℝ => t^2) (P j))
    (h0 : Tendsto (fun j => (∫ t, t^2 ∂P j)/(L j)^2) atTop (𝓝 0))
    (hn : Tendsto n atTop atTop) (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
    (hu : 0 < u) (_hv : 0 < v)
    (hr : Tendsto (fun j => Real.sqrt (A j)/L j) atTop (𝓝 u))
    (hc : Tendsto (fun j => Real.sqrt (n j:ℝ)/L j) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun j => (divide (plus (P j)
        (plus ((JH.cond (n j)).map (JH.centered (n j))) (center (A j)))) ((L j)^2)).real (Iic t))
      atTop (𝓝 ((JH.limitLaw u v).real (Iic t))) := by
  have he := (budget_limit.comp hA).add ((small hp hi h0 hL hu hr).div_const TG.K)
  rw [zero_div,add_zero] at he
  have hm := mixture hn hA hL hu hr hc t
  have hl := hm.sub he
  have hh := hm.add he
  rw [sub_zero] at hl
  rw [add_zero] at hh
  have hcon := (hA.eventually (eventually_ge_atTop 1)).and (hL.eventually (eventually_gt_atTop 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [hcon] with j hj
    letI := hp j
    letI := JH.cond_all (n j)
    letI := isProbabilityMeasure_map (μ:=JH.cond (n j)) (JH.centered_meas (n j)).aemeasurable
    have h := (abs_le.mp (total_error ((JH.cond (n j)).map (JH.centered (n j)))
      (hi j) hj.1 hj.2 t)).1
    simp only [Function.comp_apply,Pi.sub_apply]
    linarith only [h]
  · filter_upwards [hcon] with j hj
    letI := hp j
    letI := JH.cond_all (n j)
    letI := isProbabilityMeasure_map (μ:=JH.cond (n j)) (JH.centered_meas (n j)).aemeasurable
    exact sub_le_iff_le_add'.mp (abs_le.mp (total_error ((JH.cond (n j)).map (JH.centered (n j)))
      (hi j) hj.1 hj.2 t)).2

end Planar.JA
