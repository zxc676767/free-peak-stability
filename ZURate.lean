import ZUBase

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s u d₀ y z : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {f : Space (m+2) → ℝ}
  {d l a b : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

def observed (s u d : ℝ) (f : Space (m+2) → ℝ) (x : Space (m+2)) (y z : ℝ) :=
  delta (sectionAt s u y f) (shell (sectionAt s u z f) (step s u d y z • x) 1) / |step s u d y z|

def drift (s u d : ℝ) (f : Space (m+2) → ℝ) (y z : ℝ) :=
  (volume.real (sectionAt s u y f) - volume.real (sectionAt s u z f)) / step s u d y z

theorem step_swap (s u d y z : ℝ) : step s u d z y = -step s u d y z := by
  rw [step,step,shift,shift,←neg_sub,mul_neg]

theorem observed_symm (s u d : ℝ) (f : Space (m+2) → ℝ) (x : Space (m+2)) (y z : ℝ) :
    observed s u d f x y z = observed s u d f x z y := by
  have he (A B : Set (Space (m+2))) (v : Space (m+2)) :
      delta A (shell B v 1)=delta B (shell A (-v) 1) := by
    have hh := delta_shell A (shell B v 1) (-v) one_pos
    rw [JS.shell_double,neg_add_cancel,one_pow,one_mul] at hh
    rw [←hh,delta_symm]
    simp [shell]
  rw [observed,observed,step_swap,abs_neg,neg_smul,he,neg_neg]

theorem drift_symm (s u d : ℝ) (f : Space (m+2) → ℝ) (y z : ℝ) :
    drift s u d f y z = drift s u d f z y := by
  rw [drift,drift,step_swap,div_neg,←neg_div,neg_sub]

theorem step_same (s u d y : ℝ) : step s u d y y=0 := by simp [step,shift]

theorem observed_same (s u d : ℝ) (f : Space (m+2) → ℝ) (x : Space (m+2)) (y : ℝ) :
    observed s u d f x y y = 0 := by simp [observed,step_same]

theorem drift_same (s u d : ℝ) (f : Space (m+2) → ℝ) (y : ℝ) :
    drift s u d f y y = 0 := by simp [drift]

end Planar.ZU
