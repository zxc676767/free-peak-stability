import FPMom

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FP
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}

theorem eq_moment (n : ℕ) (R : ℝ → ℝ) : raw R n = moment 1 R n := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  unfold HD.w
  ring

theorem stats {f : Space 1 → ℝ} (hf : Law 0 f) (hr : MT.Adm I R) (hs : MT.Adm I S)
    (he : ∀ y > 0, R y + S y = radius 0 f y) :
    raw R 0 + raw S 0 = 1 ∧ bias R + bias S = 1 - BL.mean f ∧
      cost R + cost S + (bias R + bias S)^2 = V.errorV 0 f := by
  have h₀ : moment 1 (R+S) 0 = 1 := by
    refine Eq.trans ?_ (pR_mass hf one_pos).2
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [pow_zero,mul_one,pR,show T 0 y = y by simp [T],Pi.add_apply,he y hy]
  have hp : BL.ProfileOf f (R+S) := by
    intro y hy
    rw [h₀,div_one,Pi.add_apply,he y hy,radius_power hf one_pos]
    have hh := K_T (f:=f) (s:=0) y
    rw [show T 0 y = y by simp [T]] at hh
    rw [hh]
  obtain ⟨hm,hv⟩ := BL.moments hf one_pos (by simp) hp
  have hc (i : ℕ) : moment 1 (R+S) i = raw R i + raw S i := by rw [← eq_moment,raw_add hr hs]
  rw [avg,h₀,div_one,hc] at hm
  rw [BP.var,avg,h₀,div_one,div_one,hc,hc] at hv
  rw [hc] at h₀
  refine ⟨h₀,?_,?_⟩
  · unfold bias
    linarith
  rw [V.errorV_log,Nat.cast_one,hv]
  simp only [cost,bias]
  rw [show raw S 0 = 1-raw R 0 by linarith only [h₀]]
  ring

end Planar.FP
