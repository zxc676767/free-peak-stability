import FPBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical RealInnerProductSpace
namespace Planar.LO
open Dimension
variable {n : ℕ} {A B : Set (Space n)} {f g : Space n → ℝ}
  {x y z p q : Space n} {a b t : ℝ}


def penalty (f : Space n → ℝ) (p x : Space n) := f x + ⟪x,x⟫/2 - 2*⟪x,p⟫

def Supports (A : Set (Space n)) (f : Space n → ℝ) (x y : Space n) : Prop :=
  x∈A ∧ ∀ z∈A, f x + ⟪z-x,y⟫ ≤ f z

theorem test_step (h : IsMinOn (penalty f p) A x) (hf : ConvexOn ℝ A f)
    (hx : x∈A) (hz : z∈A) (ht : 0<t) (hs : t ≤ 1) :
    f x + ⟪z-x,(2:ℝ) • p-x⟫ ≤ f z+t*⟪z-x,z-x⟫/2 := by
  have hm := h (show (1-t) • x+t • z∈A from
    hf.1 hx hz (sub_nonneg.mpr hs) ht.le (by ring))
  change penalty f p x ≤ penalty f p ((1-t) • x+t • z) at hm
  have hc := hf.2 hx hz (sub_nonneg.mpr hs) ht.le (by ring)
  refine (mul_le_mul_left ht).mp ?_
  simp only [penalty,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,smul_eq_mul] at hm hc ⊢
  rw [real_inner_comm z x] at hm
  rw [real_inner_comm z x]
  linarith only [hm,hc]

theorem support (h : IsMinOn (penalty f p) A x) (hf : ConvexOn ℝ A f)
    (hx : x∈A) : Supports A f x ((2:ℝ) • p-x) := by
  refine ⟨hx,?_⟩
  intro z hz
  have ht : Tendsto (fun t : ℝ => f z+t*⟪z-x,z-x⟫/2) (𝓝[>] 0) (𝓝 (f z)) := by
    simpa using (show Continuous (fun t : ℝ => f z+t*⟪z-x,z-x⟫/2) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with t ht' he
  exact test_step h hf hx hz ht' (le_of_lt he)

theorem exists_point (ha : IsCompact A) (ne : A.Nonempty)
    (hf : ConvexOn ℝ A f) (hc : Continuous f) (p : Space n) :
    ∃ x, Supports A f x ((2:ℝ) • p-x) := by
  obtain ⟨x,hx,he⟩ := ha.exists_isMinOn ne (f:=penalty f p) (by unfold penalty;fun_prop)
  exact ⟨x,support he hf hx⟩

end Planar.LO
