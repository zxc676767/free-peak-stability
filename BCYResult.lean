import BCYPrice

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCY
open BCT BCL YH ICZ
variable {n : ℕ} {s c d : ℝ}
variable {ι : Type*} [Fintype ι] {m : ι → ℝ}

/-- At least one nonzero residual on a face of positive mass suffices
for strict midpoint concavity of the aggregate game. -/
theorem game_mid (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (k y : ι → ℝ) (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (hne : c≠d)
    (hy : ∃ i, 0<m i ∧ y i≠0) :
    game n s k m c y + game n s k m d y < 2*game n s k m ((c+d)/2) y := by
  let f := fun t i => m i * charge (price (n+1) s (-t)) (negPrice (n+1) s t (k i)) (y i)
  have hlt (i) (hi : 0<m i) (hy' : y i≠0) :
      f c i + f d i < 2*f ((c+d)/2) i := by
    unfold f
    rw [←mul_add,mul_left_comm 2]
    exact mul_lt_mul_of_pos_left (charge_mid hn hs hc hd hne (k i) hy') hi
  obtain ⟨j,hj,hyj⟩ := hy
  change (∑ i, f c i)+(∑ i, f d i) < 2*(∑ i, f ((c+d)/2) i)
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_lt_sum ?_ ⟨j,Finset.mem_univ _,hlt j hj hyj⟩
  intro i _
  rcases (hm i).eq_or_lt with hi|hi
  · simp [f,←hi]
  by_cases hy' : y i=0
  · simp [f,charge,hy']
  exact (hlt i hi hy').le

/-- At positive value there is exactly one maximizing test parameter
whenever the maximum is attained. -/
theorem unique (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (k y : ι → ℝ) (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1)
    (hp : 0<game n s k m c y) (he : game n s k m c y = game n s k m d y)
    (hmax : ∀ t∈Ioo (-1:ℝ) 1, game n s k m t y ≤ game n s k m c y) : c=d := by
  have hy : ∃ i, 0<m i ∧ y i≠0 := by
    unfold game cost at hp
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
    refine ⟨i,(hm i).lt_of_ne (left_ne_zero_of_mul hi).symm,?_⟩
    intro hy
    simp [charge,hy] at hi
  by_contra hne
  linarith only [he,hmax _ (mid_mem hc hd),game_mid hn hs hm k y hc hd hne hy]

end Planar.BCY
