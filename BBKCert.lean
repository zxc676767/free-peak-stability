import BBKBase

noncomputable section
namespace Planar.BBK

def poly (x : ℝ) :=
  ∑ m ∈ Finset.range 8, (-x/8)^m / (m.factorial:ℝ)

def remainder (x : ℝ) :=
  |-x/8|^8 * ((9:ℝ) / ((Nat.factorial 8:ℝ)*8))

/-- A degree-seven Taylor enclosure at one eighth the argument.
The final power is evaluated using rational arithmetic. -/
theorem bracket {x l u : ℝ} (hx : |-x/8|≤1) (hp : 0≤poly x - remainder x)
    (hl : l < (poly x - remainder x)^8) (hu : (poly x + remainder x)^8 < u) :
    l < Real.exp (-x) ∧ Real.exp (-x) < u := by
  have ht : |Real.exp (-x/8) - poly x| ≤ remainder x := by
    simpa only [poly,remainder,Nat.cast_ofNat] using
      Real.exp_bound hx (by decide : 0 < 8)
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  have ha := pow_le_pow_left₀ hp
    (by linarith only [h₁] : poly x - remainder x ≤ Real.exp (-x/8)) 8
  have hb := pow_le_pow_left₀ (Real.exp_pos (-x/8)).le
    (by linarith only [h₂] : Real.exp (-x/8) ≤ poly x + remainder x) 8
  have he : Real.exp (-x/8)^8 = Real.exp (-x) := by
    rw [←Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [←he]
  exact ⟨hl.trans_le ha,hb.trans_lt hu⟩

set_option maxHeartbeats 600000 in
theorem two : 13533/100000 < Real.exp (-2) ∧ Real.exp (-2) < 13534/100000 := by
  apply bracket (x:=2) <;> norm_num [abs_div,abs_neg,poly,remainder,Finset.sum_range_succ,Nat.factorial]

end Planar.BBK

