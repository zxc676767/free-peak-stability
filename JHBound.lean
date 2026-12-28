import JHRaw
import JHCdf

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem S_int (hn : 0 < n) : Integrable (S n) (cond n) := by
  simpa using (raw_moment hn 1).1

theorem centered_int (hn : 0 < n) : Integrable (centered n) (cond n) := by
  letI := cond_prob hn
  exact (S_int hn).sub (integrable_const _)

theorem centered_mean (hn : 0 < n) : (∫ z, centered n z ∂cond n) = 0 := by
  letI := cond_prob hn
  unfold centered
  rw [integral_sub (S_int hn) (integrable_const _),mean hn]
  simp

theorem centered_sq (hn : 0 < n) :
    Integrable (fun z => centered n z ^ 2) (cond n) ∧
    (∫ z, centered n z ^ 2 ∂cond n) = (n:ℝ) - (d n + d n ^ 2) := by
  letI := cond_prob hn
  let m := (n:ℝ)-d n
  have e : (fun z => centered n z ^ 2) =
      fun z => S n z ^ 2 - (2*m)*S n z + m^2 := by ext; unfold centered m; ring
  have hi := (raw_moment hn 2).1
  have hj := (S_int hn).const_mul (2*m)
  rw [e]
  refine ⟨(hi.sub hj).add (integrable_const _),?_⟩
  erw [integral_add (hi.sub hj) (integrable_const _),integral_sub hi hj,integral_const_mul,
    second hn,mean hn,integral_const,measureReal_univ_eq_one,one_smul]
  unfold m;ring

theorem centered_pos (hn : 0 < n) : 0 < (∫ z, centered n z^2 ∂cond n) := by
  letI := cond_prob hn
  have he : ∀ᵐ z ∂cond n, S n z ≠ (n:ℝ)-d n := by
    apply ae_iff.mpr
    simp only [not_not]
    change cond n (S n ⁻¹' {(n:ℝ)-d n}) = 0
    rw [← Measure.map_apply (S_meas n) (measurableSet_singleton _),S_cond hn,HR.kernelLaw]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  refine lt_of_le_of_ne (integral_nonneg fun z => sq_nonneg _) ?_
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _)
    (centered_sq hn).1).mp h.symm
  obtain ⟨z,hz',he'⟩ := (hz.and he).exists
  exact he' (sub_eq_zero.mp (sq_eq_zero_iff.mp hz'))

theorem δ_mem (hn : 0 < n) : δ n ∈ Ioo 0 1 := by
  have hs := centered_pos hn
  rw [(centered_sq hn).2] at hs
  have hd := d_pos hn
  refine ⟨by unfold δ;positivity,(div_lt_one (by positivity)).mpr (sub_pos.mp hs)⟩

end Planar.JH
