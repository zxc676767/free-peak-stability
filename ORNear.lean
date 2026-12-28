import ORUnit
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

theorem unit_near (hk : PR.Solid K) (hu : ∀ j, PR.Solid (U j))
    (h : Near K U) (h₁ : volume.real K=1) : Near K (fun j => unitBody (U j)) := by
  obtain ⟨M,hM⟩ := hk.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  let e := fun j : ℕ => hausdorffDist K (U j)+1/((j:ℝ)+1)
  let a := fun j => multiplier (U j)
  have ha : Tendsto a atTop (𝓝 1) := multi_lim hk hu h h₁
  have he : Tendsto e atTop (𝓝 0) := by
    unfold Near at h
    simpa only [e,zero_add] using h.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := (((ha.const_sub 1).abs).mul_const |M|).add (ha.mul he)
  rw [sub_self,abs_zero,zero_mul,mul_zero,zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => hausdorffDist_nonneg) (fun j => ?_)
  have hj : hausdorffDist K (U j)<e j := lt_add_of_pos_right _ (by positivity)
  have ht := hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty (hu j).nonempty
    hk.compact.isBounded (hu j).compact.isBounded
  have hp : 0<a j := multi_pos (hu j)
  have he' := hausdorffDist_nonneg.trans hj.le
  have hl (x y : Space n) (hx : x∈K) (hd : dist x y<e j) :
      dist x (a j • y)≤ |1-a j| * |M|+a j*e j := by
    rw [dist_eq_norm,show x-a j • y = (1-a j) • x + a j • (x-y) by
      rw [sub_smul,one_smul,smul_sub];abel]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg hp.le,←dist_eq_norm]
    exact add_le_add (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_abs_self _)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hd.le hp.le)
  refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · intro x hx
    obtain ⟨y,hy,hd⟩ := exists_dist_lt_of_hausdorffDist_lt hx hj ht
    exact ⟨_,Set.smul_mem_smul_set hy,hl x y hx hd⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx,hd⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hj ht
  exact ⟨x,hx,by rw [dist_comm];exact hl x y hx hd⟩

end Planar.OR
