import HPMinkowski

noncomputable section
open Set
open scoped Real Classical
namespace Planar.HP.Chain

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {θ m a b w : ι → ℝ}
variable {d : ℝ}

omit [Fintype ι] [LinearOrder ι] in
theorem edge_rest (θ m a : ι → ℝ) (d : ℝ) (i : ι) :
    edge θ (fun k => d*m k - a k) i = d • edge θ m i - edge θ a i := by
  simp only [edge,sub_smul,mul_smul]

omit [LinearOrder ι] in
theorem ClosedChain.rest (hm : ClosedChain θ m) (ha : ClosedChain θ a) (d : ℝ) :
    ClosedChain θ (fun k => d*m k - a k) := by
  unfold ClosedChain at *
  simp only [edge_rest, Finset.sum_sub_distrib,← Finset.smul_sum,hm,ha,smul_zero,sub_zero]

theorem support_rest (θ m a w : ι → ℝ) (d : ℝ) (i : ι) :
    support θ (fun k => d*m k - a k) w i = d*support θ m w i - support θ a w i := by
  have hv (j : ι) : vertex θ (fun k => d*m k-a k) j =
      d • vertex θ m j - vertex θ a j := by
    simp only [vertex, Finset.smul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp [edge_rest]
  have hr (j : ι) : w j • (d • vertex θ m j - vertex θ a j) =
      d • (w j • vertex θ m j) - w j • vertex θ a j := by
    rw [smul_sub,smul_comm (w j)]
  simp only [support,point,hv,hr,Finset.sum_sub_distrib,← Finset.smul_sum,map_sub,map_smul,
    smul_eq_mul]
  ring

theorem Angles.summand (ht : Angles θ) (hm : ClosedChain θ m) (ha : ClosedChain θ a)
    (ha0 : ∀ i, 0 ≤ a i) (had : ∀ i, a i ≤ d*m i)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (i : ι) :
    0 ≤ support θ a w i ∧ support θ a w i ≤ d*support θ m w i := by
  have h := ht.nonneg (fun i => sub_nonneg.mpr (had i)) (hm.rest ha d) hw hw1 i
  rw [support_rest] at h
  exact ⟨ht.nonneg ha0 ha hw hw1 i,sub_nonneg.mp h⟩
end Planar.HP.Chain
