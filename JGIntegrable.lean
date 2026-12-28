import JGLog
import JGSupport
import JPDensity

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

theorem add_power {μ : Measure (Vec k)} {f g : Vec k → ℝ} (j : ℕ)
    (hf : Measurable f) (hg : Measurable g)
    (if' : Integrable (fun x => f x ^ j) μ)
    (ig : Integrable (fun x => g x ^ j) μ) :
    Integrable (fun x => (f x + g x) ^ j) μ := by
  refine ((if'.norm.add ig.norm).const_mul ((2:ℝ)^j)).mono'
    ((hf.add hg).pow_const _).aestronglyMeasurable ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs,Pi.add_apply,abs_pow]
  have he : |f x + g x| ≤ 2 * max |f x| |g x| := by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (pow_le_pow_left₀ (abs_nonneg _) he j).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |f x| |g x| with h|h
  · rw [max_eq_right h];exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h];exact le_add_of_nonneg_right (by positivity)

theorem info_shift_power (hn : 0 < n) (h : k ≤ n) {j : ℕ} (hj : 0 < j) (c : ℝ) :
    Integrable (fun x => (info (dens n k) x - c)^j) (law h) := by
  letI := law_prob hn h
  have hl : Integrable (fun x => (-logP n k x)^j) (law h) := by
    simp_rw [show ∀ x : Vec k, -logP n k x = (-1:ℝ) * logP n k x by intro x;ring,mul_pow]
    exact (log_power hn h hj).const_mul _
  refine (add_power j ((S_meas k).add (logP_meas n k).neg)
    (measurable_const (a:=Real.log (JH.F n n)-c))
    (add_power j (S_meas _) (logP_meas _ _).neg (S_power_int hn h j) hl)
    (integrable_const _)).congr ?_
  filter_upwards [info_formula hn h] with x hx
  rw [hx,logP]
  ring

theorem info_int (hn : 0 < n) (h : k ≤ n) : Integrable (info (dens n k)) (law h) := by
  simpa using info_shift_power hn h (by decide : 0 < 1) 0

theorem cent_int (hn : 0 < n) (h : k ≤ n) {j : ℕ} (hj : 0 < j) :
    Integrable (fun x => QP.centered (law h) (dens n k) x ^ j) (law h) :=
  info_shift_power hn h hj _

theorem density (hn : 0 < n) (h : k ≤ n) : QP.Density (law h) (dens n k) :=
  ⟨dens_meas _ _,dens_nn n,JP.density_shape hn _,law_density hn h,law_pos hn h,
    info_int hn h,cent_int hn h (by decide),cent_int hn h (by decide)⟩

end Planar.JG
