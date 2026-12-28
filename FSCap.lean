import FSRaw

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

theorem cap0 (hs : 0 < 1+s) (hl : 0 ≤ l) :
    cap s l 0 = (1-Real.exp (-((1+s)*l)))/(1+s) := by
  simpa only [cap,raw,pow_zero,mul_one] using min_mean hs hl

theorem cap1 (hs : 0 < 1+s) (hl : 0 ≤ l) :
    cap s l 1 = lin s 1 - Real.exp (-((1+s)*l)) * (l*lin s 0 + lin s 1) := by
  have hh := shifted hs hl (by decide : 1 ≤ 2)
  simp only [pow_one,mul_add,mul_comm (T s _) l] at hh
  have hi : Integrable (fun y => T s y*y) noise := by
    simpa only [pow_one] using lin_int_pow hs (by decide : 1 ≤ 2)
  rw [integral_add ((lin_int hs).const_mul l) hi,integral_const_mul] at hh
  simpa only [lin,raw,id_eq,pow_zero,mul_one,pow_one] using (show ∀ a b c : ℝ, a - b = c → b = a - c from by intros; linarith) _ _ _ hh

theorem cap2 (hs : 0 < 1+s) (hl : 0 ≤ l) :
    cap s l 2 = lin s 2 - Real.exp (-((1+s)*l)) * (l^2*lin s 0 + 2*l*lin s 1 + lin s 2) := by
  have hh := shifted hs hl (le_refl 2)
  have he (y : ℝ) : T s y*(l+y)^2 = l^2*T s y+2*l*(T s y*y^1)+T s y*y^2 := by ring
  simp_rw [he] at hh
  have hi := (lin_int hs).const_mul (l^2)
  have hj := (lin_int_pow hs (by decide : 1 ≤ 2)).const_mul (2*l)
  have hk : Integrable (fun y => l^2*T s y + 2*l*(T s y*y^1)) noise := hi.add hj
  rw [integral_add hk (lin_int_pow hs le_rfl),integral_add hi hj,integral_const_mul,
    integral_const_mul] at hh
  simpa only [lin,raw,id_eq,pow_zero,mul_one] using (show ∀ a b c : ℝ, a - b = c → b = a - c from by intros; linarith) _ _ _ hh

theorem cap_values (hs : 0 < 1+s) (hl : 0 ≤ l) :
    ((1+s)+1)*cap s l 0-(1+s)*cap s l 1 = l * Real.exp (-((1+s)*l)) ∧
    2*((1+s)+1)*cap s l 1-2*cap s l 0-(1+s)*cap s l 2 = Real.exp (-((1+s)*l))*l^2 := by
  obtain ⟨h₀,h₁,h₂⟩ := lin_values hs
  rw [cap0 hs hl,cap1 hs hl,cap2 hs hl,h₀,h₁,h₂]
  constructor <;> field_simp <;> ring

end Planar.FS
