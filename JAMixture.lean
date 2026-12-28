import JACompare
import JASmooth

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


open JH QC
variable {A L u v : ℝ}

theorem compare_eq (hn : 0 < n) (hA : 0 < A) (hL : 0 < L) (t : ℝ) :
    compare ((JH.cond n).map (centered n)) A (t*L) =
      average n ((t-Real.sqrt n/L*(d n/Real.sqrt n))/(Real.sqrt A/L))
        ((Real.sqrt n/L)/(Real.sqrt A/L)) := by
  have hm : Measurable (fun y => Phi ((t*L-y)/Real.sqrt A)) :=
    QS.Phi_cont.measurable.comp (by fun_prop)
  rw [compare,integral_map (centered_meas n).aemeasurable hm.aestronglyMeasurable]
  unfold average probe
  apply integral_congr_ae
  filter_upwards with z
  unfold centered U
  congr 1
  field_simp
  ring

theorem mixture {n : ℕ → ℕ} {A L : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
    (hu : 0 < u) (hr : Tendsto (fun j => Real.sqrt (A j)/L j) atTop (𝓝 u))
    (hc : Tendsto (fun j => Real.sqrt (n j:ℝ)/L j) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun j => compare ((JH.cond (n j)).map (centered (n j))) (A j) (t*L j))
      atTop (𝓝 ((limitLaw u v).real (Iic t))) := by
  have hd : Tendsto (fun j => d (n j) / Real.sqrt (n j)) atTop (𝓝 α) := d_limit.comp hn
  have hf := varying hn (((hc.mul hd).const_sub t).div hr hu.ne') (hc.div hr hu.ne')
  rw [limit_cdf hu]
  have he : (fun y => Phi ((t-v*(y+α))/u)) = probe ((t-v*α)/u) (v/u) := by
    ext y
    unfold probe
    congr 1
    ring
  rw [he]
  apply hf.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hA.eventually (eventually_gt_atTop 0),
    hL.eventually (eventually_gt_atTop 0)] with j hj hA' hL'
  exact (compare_eq hj hA' hL' t).symm

end Planar.JA
