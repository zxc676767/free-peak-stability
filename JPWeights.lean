import JPLayout
import JHBound
import QBNormal

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {R T : Measure ℝ} {v w a b β : ℝ} {r n k m t j i : ℕ}

def weight (r : ℕ) (β : ℝ) (n i : ℕ) :=
  if i < (r-1)*n then
    ((r:ℝ)*β - 1 + JH.δ n * (2*((i/(r-1):ℕ):ℝ)+1)/n)/((r:ℝ)-1)
  else 1

def budget (r : ℕ) (β : ℝ) (n m : ℕ) := ∑ i ∈ Finset.range m, weight r β n i

theorem weight_good (h : Rate r β) (hn : 0 < n) (i : ℕ) :
    weight r β n i ∈ Ioc (0:ℝ) 1 := by
  have hr := h.r_large
  have h' : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<r by omega))
  obtain ⟨hd,hu⟩ := JH.δ_mem hn
  unfold weight
  split_ifs with hi
  · have ht := (Nat.div_lt_iff_lt_mul (show 0 < r-1 by omega)).mpr
      (by rw [Nat.mul_comm];exact hi : i < n*(r-1))
    have hs : 2*((i/(r-1):ℕ):ℝ)+1 < 2*n := by
      exact_mod_cast (show 2*(i/(r-1))+1 < 2*n by omega)
    have hh : JH.δ n * (2*((i/(r-1):ℕ):ℝ)+1)/n < 2 :=
      (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr
        ((mul_lt_of_lt_one_left (by positivity) hu).trans hs)
    have hl := sub_pos.mpr h.lower
    exact ⟨by positivity,(div_le_one h').mpr (by linarith [h.upper])⟩
  exact ⟨one_pos,le_rfl⟩

theorem budget_pos (h : Rate r β) (hn : 0 < n) (hm : 0 < m) : 0 < budget r β n m :=
  Finset.sum_pos (fun i _ => (weight_good h hn i).1) ⟨0,Finset.mem_range.mpr hm⟩

theorem budget_full (h : Rate r β) (hk : k ≤ n) :
    budget r β n ((r-1)*k) = ((r:ℝ)*β-1)*k + JH.δ n*(k:ℝ)^2/n := by
  have hr := h.r_large
  have h' : 0 < r-1 := by omega
  have hr' : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<r by omega))
  induction k with
  | zero => simp [budget]
  | succ k ih =>
    have he (i : ℕ) (hi : i ∈ Finset.range (r-1)) :
        weight r β n ((r-1)*k+i) =
          ((r:ℝ)*β-1+JH.δ n*(2*k+1)/n)/((r:ℝ)-1) := by
      have hi' := Finset.mem_range.mp hi
      have hl : (r-1)*k+i < (r-1)*n := by
        apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (r-1) hk)
        rw [Nat.mul_succ];omega
      rw [weight,if_pos hl,Nat.mul_add_div h',Nat.div_eq_of_lt hi',Nat.add_zero]
    unfold budget at *
    rw [Nat.mul_succ,Finset.sum_range_add,ih (by omega),
      Finset.sum_congr rfl he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_sub (by omega)]
    push_cast
    rw [mul_div_cancel₀ _ hr'.ne']
    ring

end Planar.JP
