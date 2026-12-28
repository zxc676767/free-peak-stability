import JPWeights

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {R T : Measure ℝ} {v w a b β : ℝ} {r n k m t j i : ℕ}

def size (r : ℕ) (β : ℝ) (n : ℕ) := ((r:ℝ)*β - 1 + JH.δ n)*n
def before (r : ℕ) (β : ℝ) (n t : ℕ) :=
  budget r β n (other r t)

theorem limit_count (hr : 0 < r) (k : ℕ) :
    other r (r*k) = (r-1)*k := by
  rw [other,groups_end hr,Nat.sub_mul,Nat.one_mul]

theorem before_end (h : Rate r β) (hn : 0 < n) :
    before r β n (r*n) = size r β n := by
  rw [before,limit_count h.r_pos,budget_full h le_rfl,size]
  field_simp
  ring

theorem adjust (h : Rate r β) (hn : 0 < n) (ht : 0 < t) (ht' : t ≤ r*n) :
    |(groups r t:ℝ) - JH.δ n*(groups r t:ℝ)^2/n + before r β n t - β*t| ≤ r := by
  have hr := h.r_pos
  have hi := groups_le hr ht'
  have hm := groups_pos hr ht
  obtain ⟨hl,hu⟩ := groups_bounds hr ht
  have ht₁ := groups_le_self hr ht
  have hcount := om hr hu
  rw [limit_count hr] at hcount
  let m := (r-1)*groups r t - other r t
  have e : budget r β n ((r-1)*groups r t) = before r β n t +
      ∑ i ∈ Finset.range m, weight r β n (other r t+i) := by
    unfold before budget
    rw [← Finset.sum_range_add,Nat.add_sub_of_le hcount]
  have hb : (∑ i ∈ Finset.range m, weight r β n (other r t+i)) ≤ (m:ℝ) := by
    simpa using (Finset.sum_le_sum (s:=Finset.range m) (fun i _ =>
      (weight_good h hn (other r t+i)).2))
  have hp : 0 ≤ (∑ i ∈ Finset.range m, weight r β n (other r t+i)) :=
    Finset.sum_nonneg (fun _ _ => (weight_good h hn _).1.le)
  have he : m + t = r*groups r t := by
    unfold m other
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have he' : (m:ℝ) + t = r*(groups r t:ℝ) := by exact_mod_cast he
  have hm' : (m:ℝ) ≤ r := by
    rw [Nat.mul_sub,Nat.mul_one] at hl
    exact_mod_cast (show m ≤ r by omega)
  rw [budget_full h hi] at e
  rw [abs_le]
  constructor <;> linarith only [e,hb,hp,hm',congrArg (β*·) he',
    mul_nonneg h.pos.le (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) m) h.lt.le]

end Planar.JP
