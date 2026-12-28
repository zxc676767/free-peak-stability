import ZURate

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s u d₀ y z : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {f : Space (m+2) → ℝ}
  {d l a b : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

theorem scaled_section (f : Space (m+2) → ℝ) (s : ℝ) (hu : 0<u) (hy : 0<y) :
    shell (sectionAt s u y f) 0 (rad s u y) = level f y := by
  rw [XU.origin_shell]
  exact smul_inv_smul₀ (rad_pos s hu hy).ne' (level f y)

theorem scaled_model (f : Space (m+2) → ℝ) (s d₀ : ℝ) (x : Space (m+2))
    (hu : 0<u) (hy : 0<y) :
    shell (shell (sectionAt s u (XT.cut (m+2) s) f)
      (step s u d₀ y (XT.cut (m+2) s) • x) 1) 0 (rad s u y) = model s u d₀ f x y := by
  have he (z : ℝ) : rad s u y*step s u d₀ y z =
      u*d₀*(1-rad s u y/rad s u z) := by
    rw [step,shift,mul_left_comm,mul_sub,mul_inv_cancel₀ (rad_pos s hu hy).ne',div_eq_mul_inv]
  rw [XU.origin_shell,XU.scaled_shell,mul_one,smul_smul,he]
  rfl

theorem step_ne (s : ℝ) (hu : 0<u) (hd : 0<d₀) (hy : 0<y) (hz : 0<z) (hne : y≠z) :
    step s u d₀ y z≠0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact (step_pos s hu hd hy h).ne'
  rw [step_swap]
  exact neg_ne_zero.mpr (step_pos s hu hd hz h).ne'

theorem raw_exact (f : Space (m+2) → ℝ) (s : ℝ) (x : Space (m+2))
    (hu : 0<u) (hd : 0<d₀) (hy : 0<y) (ht : 0<XT.cut (m+2) s) :
    delta (level f y) (model s u d₀ f x y)/(u*d₀) =
      rad s u y^(m+2)*|shift s u y (XT.cut (m+2) s)| * 
        observed s u d₀ f x y (XT.cut (m+2) s) := by
  rw [←scaled_section f s hu hy,←scaled_model f s d₀ x hu hy,
    delta_shell _ _ _ (rad_pos s hu hy),observed]
  by_cases he : y=XT.cut (m+2) s
  · subst y
    simp [step_same,shell,delta]
  have hn := step_ne s hu hd hy ht he
  have hp := mul_pos hu hd
  have hh : u*d₀*|shift s u y (XT.cut (m+2) s)|=|step s u d₀ y (XT.cut (m+2) s)| := by
    rw [step,abs_mul,abs_of_pos hp]
  rw [div_eq_iff hp.ne']
  generalize delta _ _=D
  rw [mul_right_comm _ (_ / _) (u*d₀),mul_assoc _ (|_|),mul_comm (|_|),hh,
    mul_assoc,mul_div_cancel₀ _ (abs_ne_zero.mpr hn)]

theorem volume_exact (f : Space (m+2) → ℝ) (s : ℝ) (x : Space (m+2))
    (hu : 0<u) (hd : 0<d₀) (hy : 0<y) (ht : 0<XT.cut (m+2) s) :
    (volume.real (level f y)-volume.real (model s u d₀ f x y))/(u*d₀) =
      rad s u y^(m+2)*shift s u y (XT.cut (m+2) s)*
        drift s u d₀ f y (XT.cut (m+2) s) := by
  rw [←scaled_section f s hu hy,←scaled_model f s d₀ x hu hy,
    shell_vol _ _ (rad_pos s hu hy).le,shell_vol _ _ (rad_pos s hu hy).le,
    shell_vol _ _ zero_le_one,one_pow,one_mul,←mul_sub,drift]
  by_cases he : y=XT.cut (m+2) s
  · subst y
    simp
  have hn := step_ne s hu hd hy ht he
  rw [div_eq_iff (mul_pos hu hd).ne',mul_right_comm _ (_ / _) (u*d₀),
    mul_assoc _ (shift _ _ _ _),mul_comm (shift _ _ _ _)]
  rw [show u*d₀*shift s u y (XT.cut (m+2) s)=step s u d₀ y (XT.cut (m+2) s) from rfl,
    mul_assoc,mul_div_cancel₀ _ hn]

end Planar.ZU
