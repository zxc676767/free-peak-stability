import QBBase

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.JP
variable {β : ℝ} {r k j t : ℕ}


def width (j : ℕ) : ℕ := 2^(2^(j+1))

def offset (r j : ℕ) := r * (∑ i ∈ Finset.range j, width i)

theorem width_succ (j : ℕ) : width (j+1) = width j ^ 2 := by
  unfold width
  rw [show j+1+1=j+1+1 by omega,pow_succ 2 (j+1),pow_mul]

theorem width_ge (j : ℕ) : 4 ≤ width j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [width_succ]
    exact le_trans (by decide : 4 ≤ (4:ℕ)^2) (Nat.pow_le_pow_left ih 2)

theorem width_pos (j : ℕ) : 0 < width j := lt_of_lt_of_le (by decide) (width_ge j)

theorem width_strict : StrictMono width := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [width_succ,sq]
  exact lt_mul_of_one_lt_right (width_pos j) (lt_of_lt_of_le (by decide) (width_ge j))

theorem width_tendsto : Tendsto width atTop atTop := width_strict.tendsto_atTop

@[simp] theorem offset_zero (r : ℕ) : offset r 0 = 0 := by simp [offset]

theorem offset_succ (r j : ℕ) : offset r (j+1) = offset r j + r * width j := by
  rw [offset,offset, Finset.sum_range_succ, Nat.mul_add]

theorem offset_strict (hr : 0 < r) : StrictMono (offset r) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [offset_succ]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hr (width_pos j))

theorem offset_tendsto (hr : 0 < r) : Tendsto (offset r) atTop atTop := (offset_strict hr).tendsto_atTop

theorem offset_index (hr : 0 < r) (ht : 0 < t) :
    ∃! j, offset r j < t ∧ t ≤ offset r (j+1) := by
  have he : ∃ j, t ≤ offset r j := ((offset_tendsto hr).eventually (eventually_ge_atTop t)).exists
  have hs : t ≤ offset r (Nat.find he) := Nat.find_spec he
  have hpos : Nat.find he ≠ 0 := by
    intro hz
    rw [hz,offset_zero] at hs;omega
  let j := Nat.find he - 1
  have hj : j+1 = Nat.find he := Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)
  have hlt : offset r j < t := lt_of_not_ge (Nat.find_min he (by omega : j < Nat.find he))
  rw [← hj] at hs
  refine ⟨j,⟨hlt,hs⟩,?_⟩
  rintro i ⟨hl,hu⟩
  rcases lt_trichotomy i j with hij|hij|hij
  · exact False.elim (not_lt_of_ge (hu.trans ((offset_strict hr).monotone hij)) hlt)
  · exact hij
  exact False.elim (not_lt_of_ge (hs.trans ((offset_strict hr).monotone hij)) hl)

theorem sum_width_le (j : ℕ) : (∑ i ∈ Finset.range j, width i) ≤ width j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,width_succ,sq]
    have hj := width_ge j
    calc
      _ ≤ width j + width j := Nat.add_le_add_right ih _
      _ = 2*width j := (two_mul _).symm
      _ ≤ width j * width j := Nat.mul_le_mul_right _ (by omega)

theorem width_ratio : Tendsto
    (fun j => (↑(∑ i ∈ Finset.range j, width i):ℝ)/width j) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hh := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp width_tendsto).const_div_atTop 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · exact Eventually.of_forall (fun j => by positivity)
  filter_upwards with j
  change (↑(∑ i ∈ Finset.range (j+1), width i):ℝ)/width (j+1) ≤ (2:ℝ)/width j
  rw [Finset.sum_range_succ,width_succ,Nat.cast_add,Nat.cast_pow,sq,← div_div]
  have hn : (0:ℝ) < width j := by exact_mod_cast width_pos j
  apply div_le_div_of_nonneg_right _ hn.le
  rw [div_le_iff₀ hn]
  have he : (↑(∑ i ∈ Finset.range j, width i):ℝ) ≤ width j := by exact_mod_cast sum_width_le j
  linarith only [he]

theorem offset_ratio (hr : 0 < r) : Tendsto
    (fun j => (offset r j:ℝ)/(r*width j)) atTop (𝓝 0) := by
  apply width_ratio.congr'
  filter_upwards with j
  rw [offset,Nat.cast_mul,mul_div_mul_left _ _ (by positivity : (r:ℝ) ≠ 0)]

theorem offset_small (hr : 0 < r) : Tendsto
    (fun j => (offset r j:ℝ)/offset r (j+1)) atTop (𝓝 0) := by
  have hb := offset_ratio hr
  have ht := hb.div (hb.add_const 1) (by norm_num)
  norm_num at ht
  apply ht.congr'
  filter_upwards with j
  have hn := width_pos j
  rw [offset_succ,Nat.cast_add,Nat.cast_mul]
  field_simp

theorem offset_main (hr : 0 < r) : Tendsto
    (fun j => (r:ℝ)*width j/offset r (j+1)) atTop (𝓝 1) := by
  have ht := (offset_small hr).const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with j
  have hn := width_pos j
  rw [offset_succ,Nat.cast_add,Nat.cast_mul]
  field_simp

end Planar.JP
