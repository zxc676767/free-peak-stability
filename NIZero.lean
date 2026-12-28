import NIVolume
import NIRealize
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable [Finite ι]

theorem start (hk : IsCompact (cell L h)) (hp : ∀ i, L i p < h i)
    (hw : ∀ i, 0≤w i) :
    Tendsto (fun t => volume.real (cell L (h+t • w))) (𝓝[>] (0:ℝ)) (𝓝 (volume.real (cell L h))) := by
  obtain ⟨b,hb,he⟩ := lift_pos hp (-w)
  have hu : Tendsto (fun t : ℝ => (1+t*b)^n*volume.real (cell L h))
      (𝓝[>] (0:ℝ)) (𝓝 (volume.real (cell L h))) := by
    simpa using (show Continuous (fun t : ℝ => (1+t*b)^n*volume.real (cell L h)) by
      fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0<t at ht
    refine measureReal_mono (mono ?_) (compact_any hk hp _).measure_lt_top.ne
    intro i
    exact le_add_of_nonneg_right (mul_nonneg ht.le (hw i))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0<t at ht
  have hd : 0<1+t*b := by positivity
  rw [←smul_volume _ hd.le,←cell_smul _ _ hd,
    ←PR.vol_translate (cell L ((1+t*b) • h)) (-((t*b) • p)),←off_cell]
  refine measureReal_mono (mono ?_) (compact_any hk hp _).measure_lt_top.ne
  intro i
  simp only [off,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_smul]
  have hi := he i
  rw [Pi.neg_apply] at hi
  linarith only [mul_pos ht hi]

theorem Fits.expansion (hf : Fits L h w) (hk : IsCompact (cell L h)) (hp : ∀ i, L i p < h i)
    (hw : ∀ i, 0≤w i) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧ P.coeff 0 = volume.real (cell L h) ∧
      ∀ t>0, P.eval t=volume.real (cell L (h+t • w)) := by
  obtain ⟨P,hd,he⟩ := polynomial n L h w hk (compact_any hk hp _) hf
  refine ⟨P,hd,?_,he⟩
  rw [Polynomial.coeff_zero_eq_eval_zero]
  apply tendsto_nhds_unique (P.continuous.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  refine (start hk hp hw).congr' ?_
  exact eventually_mem_nhdsWithin.mono fun t ht => (he t ht).symm

end Planar.NI
