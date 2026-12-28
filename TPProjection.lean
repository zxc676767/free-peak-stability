import TPCrossing
import TPTouch
import TPDistance

/-! Exact projection in every positive dimension. Any mode and any
positive crossed level give an attaining comparison gauge. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TD
open Ref CX BP ND Dimension BL
variable {n : ℕ} {s m t r a b u v : ℝ} {f g : Space n → ℝ}
variable {K : Set (Space n)} {z x y : Space n}

theorem crossed (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hz : f z = M f) (hr : 0 < r)
    (he : M f * volume.real (level f r) = normC n s * (T s r)^n) :
    let K := base s f z r
    let g := gauge s (M f) K z
    Law s g ∧ M g = M f ∧ mean g = Center.mu n s ∧ tv f g = value s f := by
  have hk := base_solid h hr z
  have h0 := base_zero h hz hr
  obtain ⟨hg,hg',hm⟩ := gauge_law hn hs h.M_eq.1 hk h0 (base_vol hs hr z he) z
  refine ⟨hg,hg',hm,value_exact h hn hs hg hg' hm ?_⟩
  intro t ht
  have hl : level (gauge s (M f) (base s f z r) z) t =
      shell (base s f z r) z (T s t) := by
    rw [level,hg']
    exact Set.ext fun _ => level_gauge h.M_eq.1 hk h0 ht
  rw [hl,shell_base]
  exact (le_total r t).imp (scale_out h hz hr) (scale_in h hz ht)

theorem projection (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    dist s f = 1/2 * ∫ y in Ioi (0:ℝ),
      |p (sampling f) (information f) y - p (Center.cube n) (Center.W n s) y| := by
  obtain ⟨z,hz⟩ := h.attained
  obtain ⟨r,hr,he⟩ := crossing h hn hs
  obtain ⟨hg,hg',hm,hv⟩ := crossed h hn hs hz hr he
  refine IsLeast.csInf_eq ⟨⟨_,hg,hg',hm,hv.symm⟩,?_⟩
  rintro _ ⟨g,hg,hg',hm,rfl⟩
  exact value_lower h hn hs hg hg' hm

theorem attained (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ∃ z K, f z = M f ∧ PR.Solid K ∧ 0 ∈ K ∧
      M f * volume.real K * moment n (T s) 0 = 1 ∧
      Law s (gauge s (M f) K z) ∧ M (gauge s (M f) K z) = M f ∧
      mean (gauge s (M f) K z) = Center.mu n s ∧
      tv f (gauge s (M f) K z) = dist s f := by
  obtain ⟨z,hz⟩ := h.attained
  obtain ⟨r,hr,he⟩ := crossing h hn hs
  exact ⟨z,base s f z r,hz,base_solid h hr z,base_zero h hz hr,base_vol hs hr z he,
    by rw [projection h hn hs]; exact crossed h hn hs hz hr he⟩

end Planar.TD
