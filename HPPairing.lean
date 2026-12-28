import HPSplit

noncomputable section
open Set
open scoped Real Classical
namespace Planar.HP.Chain

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {θ m a b w : ι → ℝ}
omit [LinearOrder ι] in
theorem ClosedChain.translation (hm : ClosedChain θ m) (z : Plane) :
    ∑ i, m i * normal (θ i) z = 0 := by
  have hx := congrArg Prod.fst (show ∑ i, edge θ m i = 0 from hm)
  have hy := congrArg Prod.snd (show ∑ i, edge θ m i = 0 from hm)
  simp [Prod.fst_sum,Prod.snd_sum,edge] at hx hy
  simp only [normal,LinearMap.coe_mk,AddHom.coe_mk,mul_add,← mul_assoc,
    Finset.sum_add_distrib,← Finset.sum_mul]
  rw [hy,hx]
  ring

theorem ClosedChain.pair (hm : ClosedChain θ m) (a w : ι → ℝ) :
    ∑ i, m i * support θ a w i =
    ∑ i, ∑ j, if j < i then m i * normal (θ i) (edge θ a j) else 0 := by
  simp only [support,point,map_sub,mul_sub,Finset.sum_sub_distrib,hm.translation,sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [vertex,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

omit [Fintype ι] [LinearOrder ι] in
theorem wedge (θ m a : ι → ℝ) (i j : ι) :
    m i * normal (θ i) (edge θ a j) = -(a j * normal (θ j) (edge θ m i)) := by
  simp [normal,edge]
  ring

theorem ClosedChain.symm (hm : ClosedChain θ m) (ha : ClosedChain θ a) (w : ι → ℝ) :
    ∑ i, m i * support θ a w i = ∑ i, a i * support θ m w i := by
  rw [hm.pair,ha.pair,Finset.sum_comm (f := fun i j =>
    if j < i then a i * normal (θ i) (edge θ m j) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  have h : ∑ j, m i * normal (θ i) (edge θ a j) = 0 := by
    rw [← Finset.mul_sum,← map_sum,show ∑ j, edge θ a j = 0 from ha,map_zero,mul_zero]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with u|u|u
  · simp [u,not_lt.mpr u.le,wedge θ m a i j]
  · subst j
    simp [edge_normal,turn]
  · simp [u,not_lt.mpr u.le]
end Planar.HP.Chain
