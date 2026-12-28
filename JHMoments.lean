import JHBound

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


def thirdC (n : ℕ) := ∫ z, centered n z ^ 3 ∂cond n

theorem centered_cube (hn : 0 < n) :
    Integrable (fun z => centered n z ^ 3) (cond n) ∧
    thirdC n = 2*n + ((n:ℝ)-2)*d n - 3*d n^2 - 2*d n^3 := by
  letI := cond_prob hn
  let m := (n:ℝ) - d n
  have he : (fun z => centered n z ^ 3) =
      fun z => S n z^3 - (3*m) * S n z ^2 + (3*m^2) * S n z - m^3 := by
    ext;unfold centered m;ring
  have hi := (raw_moment hn 3).1
  have hj := (raw_moment hn 2).1.const_mul (3*m)
  have hk := (S_int hn).const_mul (3*m^2)
  rw [thirdC,he]
  refine ⟨((hi.sub hj).add hk).sub (integrable_const _),?_⟩
  erw [integral_sub ((hi.sub hj).add hk) (integrable_const _),integral_add (hi.sub hj) hk,
    integral_sub hi hj,integral_const_mul,integral_const_mul,third hn,second hn,mean hn,
    integral_const,measureReal_univ_eq_one,one_smul]
  unfold m;ring

theorem moments (hn : 0 < n) :
    Moments (cond n) (centered n) ((n:ℝ) - (d n + d n ^ 2)) (thirdC n) :=
  ⟨centered_meas n,centered_int hn,(centered_sq hn).1,(centered_cube hn).1,
    centered_mean hn,(centered_sq hn).2,rfl⟩

end Planar.JH
