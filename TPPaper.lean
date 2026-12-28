import TPProjection
import BLPaperD

/-! Independent formulation using the paper's infimum over base bodies.
It agrees with the logarithmic convention and characterizes zero distance. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TD
open Ref CX BP ND Dimension BL
variable {n : ℕ} {s m t r a b u v : ℝ} {f g : Space n → ℝ}
variable {K : Set (Space n)} {z x y : Space n}

def paper (s : ℝ) (f : Space n → ℝ) :=
  sInf {v : ℝ | ∃ (z : Space n) (K : Set (Space n)), PR.Solid K ∧ 0 ∈ K ∧
    M f * moment n (T s) 0 * volume.real K = 1 ∧
    v = (∫ x, |f x - gauge s (M f) K z x|) / 2}

theorem paper_eq (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    paper s f = dist s f := by
  unfold dist paper
  congr 1
  ext v
  constructor
  · rintro ⟨z,K,hK,h0,hv,rfl⟩
    rw [mul_right_comm] at hv
    obtain ⟨hg,hm,he⟩ := gauge_law hn hs h.M_eq.1 hK h0 hv z
    exact ⟨_,hg,hm,he,rfl⟩
  rintro ⟨g,hg,hm,he,rfl⟩
  obtain ⟨z,K,hK,h0,hv,rfl⟩ := (gauges hn hs h.M_eq.1).mp ⟨hg,hm,he⟩
  rw [mul_right_comm] at hv
  exact ⟨z,K,hK,h0,hv,rfl⟩

theorem paper_projection (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    paper s f = 1/2 * ∫ y in Ioi (0:ℝ),
      |p (sampling f) (information f) y - p (Center.cube n) (Center.W n s) y| :=
  (paper_eq h hn hs).trans (projection h hn hs)

theorem paper_log (f : Space n → ℝ) : paper 0 f = BL.Dpaper f := by
  simp only [paper,BL.Dpaper,linear_moment,gauge_zero]

theorem log_distance (h : Law 0 f) (hn : 0 < n) : dist 0 f = BL.distance f := by
  rw [← paper_eq h hn (by simp),paper_log,distance_eq hn h]

theorem zero_iff (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    dist s f = 0 ↔ mean f = Center.mu n s := by
  constructor
  · intro hz
    obtain ⟨z,K,_,_,_,_,hg,hm,he,hv⟩ := attained h hn hs
    have eq {g : Space n → ℝ} (hg : Law s g) (ht : tv f g = 0) : f =ᵐ[volume] g := by
      have hp (x) : 0 ≤ |f x-g x| := abs_nonneg _
      rw [tv,div_eq_zero_iff] at ht
      filter_upwards [(integral_eq_zero_iff_of_nonneg hp (h.integrable.sub hg.integrable).abs).mp
        (ht.resolve_right (by norm_num))] with x hx
      exact sub_eq_zero.mp (abs_eq_zero.mp hx)
    apply (h.mean_levels hn hs).mpr
    intro y hy
    rw [← (hg.mean_levels hn hs).mp he y hy,hm]
    congr 1
    apply measureReal_congr
    filter_upwards [eq hg (hv.trans hz)] with x hx
    change (M f * Real.exp (-y) ≤ f x) =
      (M (gauge s (M f) K z) * Real.exp (-y) ≤ gauge s (M f) K z x)
    rw [hm,hx]
  intro he
  rw [projection h hn hs]
  have hp : (∫ y in Ioi (0:ℝ),
      |p (sampling f) (information f) y - p (Center.cube n) (Center.W n s) y|) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp [same_lift h hn hs he hy]
  rw [hp,mul_zero]

end Planar.TD
