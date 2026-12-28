import BDWOverlap
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}


theorem directed (hk : PR.Solid K) (hf : Facets K l h m) (hz : 0∈K) (b a : ι → ℝ) :
    Tendsto (fun t => volume.real (body l h a t \ trial l h b t)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (∑ i, m i*BDS.plus (n+1) (h i) (b i) (a i))) ∧
    Tendsto (fun t => volume.real (trial l h b t \ body l h a t)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (∑ i, m i*BDS.minus (n+1) (h i) (b i) (a i))) := by
  have hx := overlap hk hf hz b a
  have hp := (first hk.compact hf a).sub hx
  have hq := (fan_first hk hf hz b).sub hx
  rw [← Finset.sum_sub_distrib] at hp hq
  have h₁ (i) : m i*a i-(m i*min (b i) (a i)+BDO.gain n h m b a i) =
      m i*BDS.plus (n+1) (h i) (b i) (a i) := by
    unfold BDS.plus BDO.gain
    rcases le_total (b i) (a i) with hi|hi
    · rw [min_eq_left hi,max_eq_left (sub_nonneg.mpr hi)];ring
    rw [min_eq_right hi,max_eq_right (sub_nonpos.mpr hi)];ring
  have h₂ (i) : m i*b i + m i*BDS.depth (h i) (b i)/((n+1:ℕ):ℝ)-
      (m i*min (b i) (a i)+BDO.gain n h m b a i) =
      m i*BDS.minus (n+1) (h i) (b i) (a i) := by
    unfold BDS.minus BDO.gain
    rcases le_total (a i) (b i) with hi|hi
    · rw [min_eq_right hi,max_eq_left (sub_nonneg.mpr hi)];ring
    rw [min_eq_left hi,max_eq_right (sub_nonpos.mpr hi)];ring
  simp_rw [h₁] at hp
  simp_rw [h₂] at hq
  constructor
  · refine hp.congr' ?_
    filter_upwards [tight hk hf b] with t ht
    have he := measureReal_diff_add_inter (μ:=volume) ht.measurableSet
      (compact hk.compact hf a t).measure_lt_top.ne
    rw [inter_comm] at he
    rw [←sub_div,←he]
    ring
  refine hq.congr' ?_
  filter_upwards [tight hk hf b] with t ht
  have he := measureReal_diff_add_inter (μ:=volume) (compact hk.compact hf a t).measurableSet
    ht.measure_lt_top.ne
  rw [←sub_div,←he]
  ring

end Planar.BDW
