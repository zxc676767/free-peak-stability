import BBXRobust
import BAVEnergy
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBX
open Dimension BAV YH ICZ
variable {n : ℕ} {s c ε η β l L C h a : ℝ} {x : Space n}


variable {m : ℕ}

theorem cancel_energy (m : ℕ) (hε : ε∈Ioo (0:ℝ) 1) (η : ℝ) :
    ((m+2).factorial:ℝ)*(volume.real (cut (m+2) ε))^2*energy m ε η =
      2*ε^m*(η-ε)^2*2^(m+2) := by
  have hn : 1<m+2 := by omega
  have hv := (cut_solid hn hε).pos
  unfold energy
  dsimp only
  field_simp
  rw [cut_volume hn hε]
  field_simp
  ring

def weight (m : ℕ) (ε η : ℝ) :=
  area (m+2) ε*(η-ε)/(2*volume.real (cut (m+2) ε)*Real.sqrt (energy m ε η))

theorem weight_pos (m : ℕ) (hε : ε∈Ioo (0:ℝ) 1) (he : ε<η) :
    0<weight m ε η := by
  have hv := (cut_solid (show 1<m+2 by omega) hε).pos
  have ht := energy_pos m hε he
  exact div_pos (mul_pos (area_pos _ hε.1) (sub_pos.mpr he)) (by positivity)

theorem weight_sq (m : ℕ) (hε : ε∈Ioo (0:ℝ) 1) (he : ε<η) :
    weight m ε η ^ 2 =
      ((m+2:ℕ):ℝ)^2*ε^(m+2) / (2^(m+2+3)*((m+2).factorial:ℝ)) := by
  have hv := (cut_solid (show 1<m+2 by omega) hε).pos
  have ht := energy_pos m hε he
  have hd := sub_pos.mpr he
  have hp := hε.1
  have heq : energy m ε η =
      (2*ε^m*(η-ε)^2*2^(m+2)) / (((m+2).factorial:ℝ)*(volume.real (cut (m+2) ε))^2) :=
    (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans (cancel_energy m hε η))
  rw [weight,div_pow,mul_pow _ (Real.sqrt _),Real.sq_sqrt ht.le,heq,area,
    show m+2-1=m+1 by omega,Nat.factorial_succ (m+1),Nat.cast_mul]
  field_simp
  ring

end Planar.BBX
