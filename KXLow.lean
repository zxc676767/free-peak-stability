import KXZone
import KQKernel

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {α δ h r : ℝ} {i : Face} {x : E} {j : Fin 3}

theorem outer_scale (i : Face) (r : ℝ) (x : E) :
    outer i (r • x) = r*outer i x := by
  simpa using outer_lin i x x r 0

theorem radius_le_iff {y : ℝ} : radius x ≤ y ↔ ∀ j, outer (true,j) x ≤ y := by
  rw [radius,max_le_iff,max_le_iff]
  constructor
  · intro h j
    fin_cases j
    · exact h.1
    · exact h.2.1
    exact h.2.2
  exact fun h => ⟨h 0,h 1,h 2⟩

theorem radius_start (hx : x ∈ region (false,j) α δ) : α < radius x := by
  have hi := in_slab hx
  simp only [region,Bool.false_eq_true,if_false,mem_diff] at hx
  by_contra! he
  apply hx.2
  refine ⟨hi.1,hi.2.1,?_⟩
  rintro ⟨s,k⟩ hk
  cases s
  · exact hi.2.2 _ hk
  exact radius_le_iff.mp he k

theorem radius_bound (hd : 0<δ) (hx : x ∈ region (false,j) α δ)
    (hh : h ∈ Icc (-δ) δ) (hr : 0<r) :
    (α-6*δ)*r ≤ radius (r • chart (false,j) x h) ∧ radius (r • chart (false,j) x h) ≤ r := by
  constructor
  · by_contra! he
    apply (not_le.mpr (radius_start hx))
    rw [radius_le_iff]
    intro k
    have hb := radius_le_iff.mp he.le k
    rw [outer_scale,mul_comm (α-6*δ)] at hb
    have hc := le_of_mul_le_mul_left hb hr
    linarith only [hc,(abs_le.mp (chart_displacement hx hh (true,k))).1]
  rw [radius_le_iff]
  intro k
  rw [outer_scale]
  apply mul_le_of_le_one_right hr.le
  have hu := chart_margin hx hh (show (true,k) ≠ (false,j) by simp)
  change outer _ _ ≤ 1-6*δ at hu
  linarith only [hu,hd]

theorem low_zone (hd : 0<δ) (hx : x∈region (false,j) α δ) (hh : h∈Icc (-δ) δ)
    (hr : r∈Ioc (0:ℝ) 1) :
    r • chart (false,j) x h ∈ annulus (zone (false,j)) radius (α-6*δ) r := by
  refine ⟨?_,radius_bound hd hx hh hr.1⟩
  intro k hk
  rw [slack,slack,outer_scale,outer_scale,graph_eq]
  have hz : base (false,j) = 0 := rfl
  rw [hz]
  have hb := mul_le_mul_of_nonneg_left (chart_margin hx hh hk) hr.1.le
  have hc := mul_le_of_le_one_left (base_nonneg k) hr.2
  linarith only [hb,hc,mul_le_mul_of_nonneg_left hh.2 hr.1.le,mul_pos hr.1 hd]

end Planar.JW.Patch
