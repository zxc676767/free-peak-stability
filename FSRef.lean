import FPBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

theorem one (hs : 0 < 1+s) : 0 < 1+((1:ℕ):ℝ)*s := by simpa using hs

theorem ref0 (hs : 0 < 1+s) : moment 1 (T s) 0 = 1/(1+s) := by
  have h := ref_mass (one hs)
  simp [normC] at h
  exact (eq_div_iff hs.ne').mpr (by rw [mul_comm]; exact h)

theorem lin_mean (hs : 0 < 1+s) : (∫ y, T s y ∂noise) = 1/(1+s) := by
  rw [noise_int,integral_Ici_eq_integral_Ioi,← ref0 hs]
  simp [moment]

theorem lin_int (hs : 0 < 1+s) : Integrable (T s) noise := by
  rw [noise_iff,integrableOn_Ici_iff_integrableOn_Ioi]
  simpa using ref_int (one hs) (by decide : 0 ≤ 2)

theorem min_int (hs : 0 < 1+s) (l : ℝ) : Integrable (fun y => min (T s y) (T s l)) noise :=
  (lin_int hs).inf (integrable_const _)

end Planar.FS
