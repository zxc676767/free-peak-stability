import Z8EPositive
noncomputable section
open Set
namespace Planar.Z8E
set_option maxHeartbeats 800000

variable {K l h d a b x y z c p q w t r m : ℝ} {n : ℕ}



open QC

theorem phi_chord (ht : 0 ≤ t) (hu : t ≤ 1) :
    0.5 + 0.34*t ≤ Phi t := by
  obtain ⟨u,hu',h₁⟩ := TZ.mvt ht (fun x _ => dPhi x)
  obtain ⟨v,hv',h₂⟩ := TZ.mvt hu (fun x _ => dPhi x)
  rw [JH.Phi_zero,sub_zero] at h₁
  have hp := phi_decr hu'.1 (hu'.2.trans hv'.1)
  linarith only [mul_le_mul_of_nonneg_left one_cdf ht,
    congrArg (fun x : ℝ => x*(1-t)) h₁,congrArg (fun x : ℝ => x*t) h₂,
    mul_le_mul_of_nonneg_right hp (mul_nonneg ht (sub_nonneg.mpr hu))]

/-- Largest absolute one-sided derivative at the kink. Reflection
interchanges the two magnitudes, so the argument is |t|. -/
def jump (u : ℝ) :=
  max (u*top u + 1-Phi u) (Phi u - u*top u)

theorem jump_bound (ht : 0 ≤ t) (hu : t ≤ 1) : jump t ≤ 0.8 := by
  refine max_le ?_ ?_
  · have he : top t ≤ 0.63 := by linarith only [top_bound t,Z8B.pi_bracket.2]
    linarith only [mul_le_mul_of_nonneg_left he ht, phi_chord ht hu, hu]
  have he : top t = Phi t * mills t := by rw [top,mills,mul_div_assoc]
  have hp : 0.5 ≤ mills t := by
    linarith only [line_mills (m:=0.16) (c:=0.66) (by norm_num) (by norm_num) t,hu]
  have hq : 0.5 ≤ Phi t := by linarith only [phi_chord ht hu,ht]
  have h₁ : 0.25 ≤ top t := by
    rw [he]
    exact (le_of_eq (by norm_num : (0.25:ℝ) = 0.5*0.5)).trans
      (mul_le_mul hq hp (by norm_num) (Phi_bounds _).1)
  have h₂ := QS.Phi_lip ht
  rw [JH.Phi_zero,sub_zero] at h₂
  have h₃ : t/TG.K ≤ 0.4*t := by
    rw [div_le_iff₀ TG.K_pos]
    linarith only [mul_le_mul_of_nonneg_left Z8B.K_low.le ht]
  linarith only [mul_le_mul_of_nonneg_left h₁ ht,h₂,h₃,hu]

end Planar.Z8E