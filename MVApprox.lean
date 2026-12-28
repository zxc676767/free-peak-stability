import MVPolynomial

/-! The chart converges in the weighted uniform norm controlling
profiles of linear growth, also on an infinite interval. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.MT.Var
variable {I : Set ℝ} {R : ℝ → ℝ} {n : ℕ}
variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ι → ℝ → ℝ} {l : ι → E →L[ℝ] ℝ}

theorem path_close (hd : Dom I) (hs : ∀ j, LinearGrowth I (d j))
    (l : ι → E →L[ℝ] ℝ) (R : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    {x | (∑ j, l j x) < 1 ∧ ∀ t ∈ I, |path R d l x t - R t| < ε * (1+t)} ∈ 𝓝 (0 : E) := by
  choose C _ hC using fun j => (hs j).bound
  have hu : Continuous (fun x => ∑ j, l j x) := continuous_finset_sum _ (fun j _ => (l j).continuous)
  have hv : Continuous (fun x => ∑ j, |l j x| * C j) := continuous_finset_sum _
    (fun j _ => (l j).continuous.abs.mul continuous_const)
  have h1 : {x | (∑ j, l j x) < 1} ∈ 𝓝 (0 : E) :=
    (isOpen_lt hu continuous_const).mem_nhds (by simp)
  have h2 : {x | (∑ j, |l j x| * C j) < ε} ∈ 𝓝 (0 : E) :=
    (isOpen_lt hv continuous_const).mem_nhds (by simpa using hε)
  filter_upwards [h1,h2] with x hx he
  refine ⟨hx,?_⟩
  intro t ht
  rw [path,add_sub_cancel_left]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right
    (show (∑ j, |l j x| * C j) < ε from he) (add_pos one_pos (hd.pos _ ht)))
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC j t ht) (abs_nonneg _)

end Planar.MT.Var
