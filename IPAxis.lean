import IPBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IP
open Ref YH ICZ IDE
variable {n : ℕ} {s c d r h u v t b e P Q Z : ℝ}

variable {l L m w z : ℝ}

variable {f : ℝ → (Fin n → ℝ) → ℝ}

/-- H, m, D, z are the weight of one axis face, total weight of both cuts,
drop in the trace, and weight of the marked cut. -/
structure Packet (n : ℕ) (s h m d z : ℝ) (f : ℝ → (Fin n → ℝ) → ℝ) : Prop where
  pos : 0<h
  mass : 0<m
  drop : 0<d
  mark : z∈Icc (0:ℝ) m
  origin : f 0 0=score n s 0 ((m-z)*d) (z*d)
  split : ∀ b x, ∃ P Q Z u v, 0≤P ∧ 0≤Q ∧ 0≤Z ∧
    h*(∑ i, (|b+x i|+|b-x i|)) ≤ P+Q+Z ∧
    0≤u ∧ 0≤v ∧ (m-z)*(d-spread b x)≤u ∧ z*(d-spread b x)≤v ∧
    score n s P (Q+u) (Z+v) ≤ f b x

theorem axes (hn : 1<n) (b : ℝ) (x : Fin n → ℝ) :
    spread b x ≤ ∑ i, (|b+x i|+|b-x i|) := by
  have hb : |b|≤∑ _ : Fin n, |b| := by
    exact Finset.single_le_sum (f:=fun _ : Fin n => |b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ ⟨0,by omega⟩)
  refine (add_le_add hb le_rfl).trans ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have ha := abs_add_le (b+x i) (b-x i)
  have hx := abs_add_le (b+x i) (-(b-x i))
  rw [abs_neg (b-x i),show b+x i+-(b-x i)=2*x i by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
  rw [show b+x i+(b-x i)=2*b by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
  linarith only [ha,hx]

theorem diagonal (hL : 1≤L) (b : ℝ) (x : Fin n → ℝ) :
    |b+(∑ i, x i)/L|≤spread b x ∧ |b-(∑ i, x i)/L|≤spread b x := by
  have hu := Finset.abs_sum_le_sum_abs x Finset.univ
  have ht : |(∑ i, x i)/L| ≤ ∑ i, |x i| := by
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le hL)]
    exact (div_le_self (abs_nonneg _) hL).trans hu
  refine ⟨(abs_add_le _ _).trans (add_le_add le_rfl ht),?_⟩
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_neg _).trans_le ht))
end Planar.IP