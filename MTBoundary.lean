import MVExtra
import MKKnots

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


theorem System.dual_int (h : System I n w η k) (hr : Adm I R) (c : Fin (k+1) → ℝ) :
    IntegrableOn (fun t => (1+t)*|combo η c t * R t ^ (n-1) * w t|) I := by
  have hS : Adm I (fun t => 1+t) := by
    refine ⟨fun t ht => (add_pos one_pos (h.dom.pos _ ht)).le,
      fun _ _ _ _ e => add_le_add le_rfl e,h.dom.convex,?_⟩
    intro x _ y _ u v _ _ e
    simp only [smul_eq_mul]
    linarith
  have hh := integrable_finset_sum Finset.univ (fun i _ =>
    (Var.first_int h hr hS i).integrable.const_mul (c i))
  apply hh.abs.congr
  filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
  change |∑ i, c i * (η i t * w t * (1+t) * R t ^ (n-1))| = _
  conv_rhs => lhs; rw [← abs_of_pos (add_pos one_pos (h.dom.pos _ ht))]
  rw [← abs_mul,combo,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem regularity (h : System I n w η k) (hr : Adm I R) (hm : mom I n w (η 0) R = 1) :
    (J I n w η k R ∈ interior (J I n w η k '' {S | Adm I S}) ∧
      ∃ S, Adm I S ∧ StrictConcaveOn ℝ I S ∧ J I n w η k S = J I n w η k R) ∨
    ∃ j b, Spline I R j b ∧ j ≤ k := by
  rcases variation h hr hm with hv|⟨c,hc,hd1,hd2⟩
  · exact Or.inl hv
  right
  apply count_knots h.dom hr (hr.pos h hm) _ (h.dual_int hr c) _ hd1 hd2
  · apply ContinuousOn.mul _ h.wc
    apply ContinuousOn.mul _ ((hr.cont h.dom).pow _)
    unfold combo
    apply continuousOn_finset_sum
    intro i _
    exact continuousOn_const.mul (h.cont _ (Nat.le_of_lt_succ i.isLt))
  · intro A hA
    apply h.cheb k le_rfl c hc A
    intro t ht
    obtain ⟨hi,he⟩ := hA t ht
    exact ⟨hi,(mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (h.wp _ hi).ne')).resolve_right
      (pow_pos (hr.pos h hm _ hi) _).ne'⟩

end Planar.MT
