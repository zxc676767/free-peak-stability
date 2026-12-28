import BPReference

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
open BP Ref Center
variable {n m : ℕ} {s x z t : ℝ}

/-- Raw lifted moments before normalization. -/
def J (n : ℕ) (s : ℝ) : ℕ → ℝ := BP.moment n (T s)
def D (n : ℕ) (s : ℝ) (A : ℕ → ℝ) := (mu n s+1)*A 0-A 1
def Q (n : ℕ) (s : ℝ) (A : ℕ → ℝ) :=
  A 2-2*(mu n s+1)*A 1+((mu n s+1)^2-(sigma2 n s+1))*A 0

theorem J_pos (hs : 0 < 1+(n:ℝ)*s) : 0 < J n s 0 := mass_pos (T_arc s) hs

theorem raw (hs : 0 < 1+(n:ℝ)*s) :
    J n s 1=(mu n s+1)*J n s 0 ∧
    J n s 2=(sigma2 n s+1+(mu n s+1)^2)*J n s 0 := by
  have ha := ref_avg hs
  have hv := ref_var hs
  rw [BP.var,ha] at hv
  rw [BP.avg] at ha
  constructor
  · exact (div_eq_iff (J_pos hs).ne').mp (by unfold J;linarith only [ha])
  exact (div_eq_iff (J_pos hs).ne').mp (by unfold J;linarith only [hv])

theorem J_next (hs : 0 < 1+((n+1:ℕ):ℝ)*s) :
    J (n+1) s 0 = ((n:ℝ)+1)*(1/(1+((n:ℝ)+1)*s))*J n s 0 := by
  have hp := smaller hs (Nat.le_succ n)
  have hm := ref_mass hs
  rw [normC_succ] at hm
  have hr : 0 < 1+((n:ℝ)+1)*s := by simpa using hs
  apply mul_left_cancel₀ (tilted_exact hp).1.ne'
  have he := ref_mass hp
  change normC n s * J n s 0 = 1 at he
  change normC n s * ((1+((n:ℝ)+1)*s)/((n:ℝ)+1)) * J (n+1) s 0 = 1 at hm
  field_simp at hm ⊢
  linear_combination hm - ((n:ℝ)+1)*he

theorem D_J (hs : 0 < 1+(m:ℝ)*s) (n : ℕ) :
    D n s (J m s) = (mu n s-mu m s)*J m s 0 := by
  rw [D,(raw hs).1]
  ring

theorem Q_J (hs : 0 < 1+(m:ℝ)*s) (n : ℕ) :
    Q n s (J m s) = ((mu n s-mu m s)^2+sigma2 m s-sigma2 n s)*J m s 0 := by
  rw [Q,(raw hs).1,(raw hs).2]
  ring

theorem J_rules (hs : 0 < 1+((m+2:ℕ):ℝ)*s) :
    D (m+2) s (J (m+2) s)=0 ∧
    (↑(m+2:ℕ):ℝ)*D (m+2) s (J (m+1) s)=J (m+2) s 0 ∧
    Q (m+2) s (J (m+2) s)=0 ∧ Q (m+2) s (J (m+1) s)=0 ∧
    (↑(m+2:ℕ):ℝ)*(↑(m+1:ℕ):ℝ)/2*Q (m+2) s (J m s)=J (m+2) s 0 := by
  have hp := smaller hs (Nat.le_succ (m+1))
  have hp' := smaller hp (Nat.le_succ m)
  rw [D_J hs,D_J hp,Q_J hs,Q_J hp,Q_J hp',J_next hs,J_next hp,
    mu_succ (m+1),sigma2_succ (m+1),mu_succ m,sigma2_succ m]
  simp only [Nat.cast_succ,← one_div_pow,one_pow]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end Planar.FG
