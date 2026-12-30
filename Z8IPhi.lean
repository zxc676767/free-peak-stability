import Z8IPoints
open Set
namespace Planar.Z8I
open QC TG
set_option maxHeartbeats 900000
variable {n : ℕ} {a x y : ℝ} {j F : ℤ}

theorem phiCheck_sound {x F : ℚ} (h : phiCheck x F = true) :
    (F : ℝ) ≤ QC.Phi x := by
  apply le_trans _ (phi_ok (j:=⌊x*4000⌋) (F:=⌈F*10^8⌉) h _)
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<10^8)]
    have he := Rat.cast_le (K:=ℝ) |>.mpr (Int.le_ceil (F*(10:ℚ)^(8:ℕ)))
    push_cast at he
    exact he
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<4000)]
  exact_mod_cast (Int.floor_le (x*4000))

#print axioms phiCheck_sound
end Planar.Z8I