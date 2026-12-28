import HPPairing

noncomputable section
open Set
open scoped Real Classical
namespace Planar.HP.Chain

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {θ m a b w : ι → ℝ}
variable {f g h : ℝ}

/-- No mixed-area or Minkowski existence hypothesis. Both chains are built from
the specified nonnegative lengths, with the same weights for the origins. -/
theorem Angles.polygon_area (ht : Angles θ)
    (hm : ClosedChain θ m) (ha : ClosedChain θ a)
    (hm0 : ∀ i, 0 < m i) (ha0 : ∀ i, 0 ≤ a i) (had : ∀ i, a i ≤ (f+g)*m i)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hu : ∑ i, m i * support θ m w i = 2)
    (hf : ∑ i, a i * support θ m w i = 2*f)
    (hs : ∀ i, 0 < support θ m w i → a i ≤ (f+h)*m i) :
    2*(f^2-g*h) ≤ ∑ i, a i * support θ a w i ∧
    ((∑ i, a i * support θ a w i) = 2*(f^2-g*h) ↔
      ∀ i, support θ a w i = (f+g)*support θ m w i ∨ a i = (f+h)*m i) := by
  let u (i : ι) := ((f+g)*support θ m w i - support θ a w i) * ((f+h)*m i - a i)
  have hn (i : ι) : 0 ≤ u i := by
    obtain ⟨h0,h1⟩ := ht.summand hm ha ha0 had hw hw1 i
    have hv := ht.nonneg (fun j => (hm0 j).le) hm hw hw1 i
    rcases hv.eq_or_lt with hz|hz
    · rw [←hz,mul_zero] at h1
      simp [u,←hz,h1.antisymm h0]
    exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (hs i hz))
  have hid (i : ι) : u i =
      (f+g)*(f+h)*(m i * support θ m w i) - (f+g)*(a i * support θ m w i)
        - (f+h)*(m i * support θ a w i) + a i * support θ a w i := by
    unfold u
    ring
  have hv : (∑ i, u i) = (∑ i, a i * support θ a w i) - 2*(f^2-g*h) := by
    simp_rw [hid]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,hu,hm.symm ha w,hf]
    ring
  constructor
  · exact sub_nonneg.mp (hv ▸ (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)) :
        0 ≤ (∑ i, a i * support θ a w i) - 2*(f^2-g*h))
  rw [← sub_eq_zero,← hv,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)]
  simp only [Finset.mem_univ,forall_true_left,u,mul_eq_zero,sub_eq_zero]
  exact forall_congr' fun _ => or_congr eq_comm eq_comm
end Planar.HP.Chain
