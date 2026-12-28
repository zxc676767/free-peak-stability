import QSTwo
import QGGamma

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QS
variable {n : ℕ} {a b x y z t u p : ℝ}


open QC ND Dimension

variable {f : Space n → ℝ}

theorem raw (hn : 0 < n) (hf : Law 0 f) (hu : 0 < u) (t : ℝ) :
    BL.variance f ≤ n ∧
    (Center.cube n).real {y | Center.W n 0 y - (n:ℝ) ≤ t-u} -
      ((n:ℝ)-BL.variance f)/u^2 ≤
      (sampling f).real {x | information f x - BL.mean f ≤ t} ∧
    (sampling f).real {x | information f x - BL.mean f ≤ t} ≤
      (Center.cube n).real {y | Center.W n 0 y - (n:ℝ) ≤ t+u} +
      ((n:ℝ)-BL.variance f)/u^2 := by
  letI := hf.sampling_prob
  have hs : 0 < 1+(n:ℝ)*0 := by simp
  have ho := (hf.centered hn hs).2.2.2.1
  obtain ⟨hi,h₂,_⟩ := hf.moments hn hs
  have hx := (Ref.square_center hi h₂ (BL.mean f)).1
  have hy := (Ref.square_center (Ref.W_integrable hs) (Ref.W_second_integrable hs)
    (Center.mu n 0)).1
  have hcv : ConvexOn ℝ univ (fun x : ℝ => x^2) := by
    have h0 (x : ℝ) : cap 0 x = 0 := by
      rw [cap,zero_pow (by decide : 2 ≠ 0),min_eq_right (sq_nonneg _)]
    simpa only [h0,sub_zero] using test_convex (by norm_num : (1:ℝ)^2=1) 0 0
  have hv := ho _ hcv hx hy
  have h := two_sided ((CX.info_meas hf).sub measurable_const)
    ((Center.W_measurable n 0).sub measurable_const) hx hy ho hu t
  dsimp only at h
  rw [Ref.W_variance hs,BL.sigma_log] at hv
  rw [Ref.W_variance hs,BL.sigma_log,BL.mu_log] at h
  exact ⟨hv,h⟩

end Planar.QS
