import MCWeak

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


variable {K S : Set (Space n)} {U : ℕ → Set (Space n)}

/-- Compact subsets strictly inside a Hausdorff limit eventually lie in
the approximating convex bodies. No common inball is required. -/
theorem interior_capture (hk : IsCompact K) (hne : K.Nonempty)
    (hu : ∀ j, PR.Solid (U j))
    (hd : Tendsto (fun j => hausdorffDist K (U j)) atTop (𝓝 0))
    (hs : IsCompact S) (hi : S ⊆ interior K) :
    ∀ᶠ j in atTop, S ⊆ U j := by
  obtain ⟨r,hr,hs'⟩ := hs.exists_cthickening_subset_open isOpen_interior hi
  filter_upwards [hd.eventually (gt_mem_nhds (half_pos hr))] with j hj
  have hf := hausdorffEdist_ne_top_of_nonempty_of_bounded hne (hu j).nonempty
    hk.isBounded (hu j).compact.isBounded
  intro x hx
  by_contra h
  obtain ⟨g,b,hx',hy'⟩ := geometric_hahn_banach_point_closed (hu j).convex
    (hu j).compact.isClosed h
  have hh (v : Space n) (hv : ‖v‖ = 1) : g v ≤ ‖g‖/2 := by
    have hz : x-r • v ∈ K := by
      refine interior_subset (hs' (mem_cthickening_of_dist_le _ _ _ _ hx ?_))
      rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,hv,
        mul_one,Real.norm_of_nonneg hr.le]
    obtain ⟨y,hy,hyx⟩ := exists_dist_lt_of_hausdorffDist_lt hz hj hf
    have hp := (g.le_opNorm (x-r • v-y)).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm];exact hyx.le : ‖x-r • v-y‖ ≤ r/2) (norm_nonneg _))
    rw [Real.norm_eq_abs,map_sub,map_sub,map_smul,smul_eq_mul] at hp
    apply le_of_mul_le_mul_left _ hr
    linarith only [(abs_le.mp hp).1,hx',hy' y hy]
  have hg : ‖g‖ ≤ ‖g‖/2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
    intro v hv
    have hlo := hh (-v) (by rw [norm_neg,hv])
    rw [map_neg] at hlo
    rw [Real.norm_eq_abs]
    exact abs_le'.mpr ⟨hh v hv,hlo⟩
  have gz : g = 0 := norm_eq_zero.mp (by linarith only [hg,norm_nonneg g])
  obtain ⟨y,hy⟩ := (hu j).nonempty
  have hz := hx'.trans (hy' y hy)
  simp [gz] at hz

end Planar.LV

