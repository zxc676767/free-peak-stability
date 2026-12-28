import JYBind

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

def addNoise (x : ℝ) := CX.noise.map (fun t => x + t)

theorem noise_meas : Measurable addNoise := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [addNoise,Measure.map_apply (measurable_const.add measurable_id') hA]
  exact measurable_measure_prodMk_left ((measurable_fst.add measurable_snd) hA)

theorem lifted_bind {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {X : Ω → ℝ} (hx : Measurable X) :
    (μ.prod CX.noise).map (Z X) = (μ.map X).bind addNoise := by
  have hz : Measurable (Z X) := (hx.comp measurable_fst).add measurable_snd
  ext A hA
  have hh : Measurable (fun t => addNoise t A) := (Measure.measurable_coe hA).comp noise_meas
  rw [Measure.map_apply hz hA,Measure.prod_apply (hz hA),
    Measure.bind_apply hA noise_meas.aemeasurable,lintegral_map hh hx]
  apply lintegral_congr
  intro x
  rw [addNoise,Measure.map_apply (measurable_const.add measurable_id') hA]
  rfl

theorem lifted_mixture (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ((sampling f).prod CX.noise).map (Z (information f)) =
      (prior s f).bind (fun u => ((kernel s f u).prod CX.noise).map (Z (BP.time s))) := by
  letI := hf.sampling_prob
  have hm : Measurable (fun u => (kernel s f u).map (BP.time s)) :=
    (Measure.measurable_map _ (time_meas s)).comp (kernel_meas s f)
  have hh (u) : ((kernel s f u).prod CX.noise).map (Z (BP.time s)) =
      ((kernel s f u).map (BP.time s)).bind addNoise := by
    letI := kernel_prob hn hs f u
    exact lifted_bind _ (time_meas s)
  rw [lifted_bind _ (info_meas hf),time_mixture hf hn hs,
    Measure.bind_bind hm.aemeasurable noise_meas.aemeasurable]
  exact congrArg ((prior s f).bind ·) (funext hh).symm

end Planar.JY
