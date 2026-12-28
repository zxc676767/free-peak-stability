import HGHaar
import HGNearest

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

/-- If W contains a Minkowski interpolation of U with V, then overshoot is
controlled with exponent n. The nearest-point map toward V never reaches V
from outside in a strictly positive remaining fraction of the journey. -/
theorem transfer (hV : V.Nonempty) (hv : Convex ℝ V) (hc : IsCompact V)
    (hW : IsCompact W) (hu : 0<u) (hu' : u≤1)
    (hm : ∀ x∈U, ∀ y∈V, u • x + (1-u) • y ∈ W) :
    volume.real (U \ W) ≤ (u⁻¹)^n * volume.real (W \ V) := by
  obtain ⟨p,hp⟩ := foot_exists hV hc hv
  exact volume_real_preimage (hp.anti hu hu') (hp.outside hu hm)
    (measure_ne_top_of_subset diff_subset hW.measure_lt_top.ne)

theorem delta_volume (hU : IsCompact U) (hV : IsCompact V) :
    delta U V ≤ |volume.real U-volume.real V| + 2*volume.real (U \ V) := by
  have h₁ := measureReal_inter_add_diff hV.measurableSet (μ:=volume) hU.measure_lt_top.ne
  have h₂ := measureReal_inter_add_diff hU.measurableSet (μ:=volume) hV.measure_lt_top.ne
  rw [inter_comm] at h₂
  rw [delta]
  linarith only [h₁,h₂,neg_le_abs (volume.real U-volume.real V)]

theorem delta_middle (hU : IsCompact U) (hV : IsCompact V) (hsub : V ∩ W ⊆ U) :
    delta U V ≤ |volume.real U-volume.real V| + 2*delta W V := by
  rw [delta_symm,abs_sub_comm]
  apply (delta_volume hV hU).trans
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _
  have hi : V \ U ⊆ V \ W := fun _ hx => ⟨hx.1,fun h => hx.2 (hsub ⟨hx.1,h⟩)⟩
  exact (measureReal_mono hi (μ:=volume)
    (measure_ne_top_of_subset diff_subset hV.measure_lt_top.ne)).trans
      (le_add_of_nonneg_left measureReal_nonneg)

theorem delta_outer (hU : IsCompact U) (hV : IsCompact V) (hW : IsCompact W)
    (hW' : W.Nonempty) (hw : Convex ℝ W)
    (hu : 0<u) (hu' : u≤1)
    (hm : ∀ x∈U, ∀ y∈W, u • x + (1-u) • y ∈ V) :
    delta U V ≤ |volume.real U-volume.real V| + 2*((u⁻¹)^n*delta W V) := by
  apply (delta_volume hU hV).trans
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _
  exact (transfer hW' hw hW hV hu hu' hm).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left measureReal_nonneg) (by positivity))

theorem delta_inner (hU : IsCompact U) (hV : IsCompact V) (hW : IsCompact W)
    (hV' : V.Nonempty) (hv : Convex ℝ V)
    (hu : 0<u) (hu' : u≤1)
    (hm : ∀ x∈U, ∀ y∈V, u • x + (1-u) • y ∈ W) :
    delta U V ≤ |volume.real U-volume.real V| + 2*(((u⁻¹)^n+1)*delta W V) := by
  apply (delta_volume hU hV).trans
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _
  have hs : (U \ W) ∪ (W \ V) ⊆ U ∪ W := union_subset_union diff_subset diff_subset
  have hi : U \ V ⊆ (U \ W) ∪ (W \ V) := by
    intro x hx
    by_cases h : x ∈ W
    · exact Or.inr ⟨h,hx.2⟩
    exact Or.inl ⟨hx.1,h⟩
  rw [add_mul,one_mul]
  apply (measureReal_mono hi (μ:=volume)
    (measure_ne_top_of_subset hs (hU.union hW).measure_lt_top.ne)).trans
  apply (measureReal_union_le _ _).trans
  have hj : volume.real (W \ V) ≤ delta W V := le_add_of_nonneg_right measureReal_nonneg
  exact add_le_add ((transfer hV' hv hV hW hu hu' hm).trans
    (mul_le_mul_of_nonneg_left hj (by positivity))) hj

end Planar.HG
