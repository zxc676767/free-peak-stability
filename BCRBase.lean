import BCRParts
noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCR
open Dimension NP YH ICZ BCL
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β : ℝ}
  {l : ι → Dual (n+1)} {h g m a : ι → ℝ}


def upper (n : ℕ) (s c : ℝ) (a : ι → ℝ) :=
  fun i => price n s (-c) - a i

def lower (n : ℕ) (s c : ℝ) (h a : ι → ℝ) :=
  fun i => a i - (-negPrice n s c (h i))

def residual (l : ι → Dual (n+1)) (h g : ι → ℝ) (b : ℝ) (x : Space (n+1)) :=
  fun i => g i-l i x-b*h i

theorem distances (ha : Certificate s l h m c a) :
    (∀ i, 0≤upper (n+1) s c a i) ∧ (∀ i, 0≤lower (n+1) s c h a i) :=
  ⟨fun i => sub_nonneg.mpr (ha.1 i).2,fun i => sub_nonneg.mpr (ha.1 i).1⟩

theorem pairing (ha : Certificate s l h m c a) (g : ι → ℝ) (b : ℝ) (x : Space (n+1)) :
    ∑ i, m i*a i*g i = ∑ i, m i*a i*residual l h g b x i := by
  simp only [residual,mul_sub,Finset.sum_sub_distrib]
  have he : ∑ i, m i*a i*(b*h i) = b*(∑ i, m i*a i*h i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [ha.2.1,he,ha.2.2,mul_zero,sub_zero,sub_zero]

theorem scalar (m u a P N : ℝ) :
    m*charge P N u - m*a*u = m*(P-a)*max u 0 + m*(a-(-N))*max (-u) 0 := by
  unfold charge
  rcases le_total u 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  ring

theorem identity (ha : Certificate s l h m c a) (g : ι → ℝ) (b : ℝ) (x : Space (n+1)) :
    bill s l h g m c b x - (∑ i, m i*a i*g i) =
      part m (upper (n+1) s c a) (residual l h g b x) +
      part m (lower (n+1) s c h a) (-residual l h g b x) := by
  rw [bill_cost,cost,pairing ha g b x,part,part,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,Pi.neg_apply,shift,residual,sub_add_eq_sub_sub,upper,lower]
  exact scalar _ _ _ _ _

end Planar.BCR
