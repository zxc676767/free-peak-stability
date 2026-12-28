import NIResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

theorem dilation (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) (p : Space n) (ha : 0<a) :
    volume.real (cell L (off L (a • h) ((a-1) • p))) = a^n*volume.real (cell L h) := by
  rw [off_cell,PR.vol_translate,cell_smul _ _ ha,smul_volume _ ha.le]

variable [Finite ι]

theorem perturb (hk : IsCompact (cell L h)) (hp : ∀ i, L i p<h i) (d : ι → ℝ) :
    Tendsto (fun t => volume.real (cell L (h+t • d))) (𝓝[>] (0:ℝ)) (𝓝 (volume.real (cell L h))) := by
  obtain ⟨a,ha,he⟩ := lift_pos hp d
  obtain ⟨b,hb,hf⟩ := lift_pos hp (-d)
  have hv (c : ℝ) : Tendsto (fun t : ℝ => (1+t*c)^n*volume.real (cell L h))
      (𝓝[>] (0:ℝ)) (𝓝 (volume.real (cell L h))) := by
    simpa using (show Continuous (fun t : ℝ => (1+t*c)^n*volume.real (cell L h)) by
      fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hv (-a)) (hv b) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (one_div_pos.mpr ha))] with t ht hu
    change 0<t at ht
    have hd : 0<1+t*(-a) := by linarith only [(lt_div_iff₀ ha).mp hu]
    rw [←dilation L h p hd]
    refine measureReal_mono (mono ?_) (compact_any hk hp _).measure_lt_top.ne
    intro i
    simp only [off,Pi.add_apply,Pi.smul_apply,map_smul,smul_eq_mul]
    linarith only [mul_pos ht (he i)]
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0<t at ht
  have hd : 0<1+t*b := by positivity
  rw [←dilation L h p hd]
  refine measureReal_mono (mono ?_) (compact_any hk hp _).measure_lt_top.ne
  intro i
  simp only [off,Pi.add_apply,Pi.smul_apply,map_smul,smul_eq_mul]
  have hi := hf i
  rw [Pi.neg_apply] at hi
  linarith only [mul_pos ht hi]

end Planar.NN
