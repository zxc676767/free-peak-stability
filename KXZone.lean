import KMSweep

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {α δ h r : ℝ} {i : Face} {x : E} {j : Fin 3}

def zone (i : Face) : Set E := {x | ∀ j, j ≠ i → slack i x < slack j x}

def radius (x : E) := max (outer (true,0) x) (max (outer (true,1) x) (outer (true,2) x))

theorem zone_meas (i : Face) : MeasurableSet (zone i) := by
  simp only [zone,setOf_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_lt (slack_cont i).measurable (slack_cont j).measurable

theorem radius_meas : Measurable radius :=
  (outer_cont _).measurable.max ((outer_cont _).measurable.max (outer_cont _).measurable)

theorem zone_disjoint : Pairwise (fun i j => Disjoint (zone i) (zone j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun x hi hj => (not_le.mpr (hi j hij.symm)) (hj i hij).le

theorem in_slab (hx : x ∈ region i α δ) : x ∈ slab i (1-12*δ) δ := by
  unfold region at hx
  split at hx
  · exact hx
  exact hx.1

theorem start (hx : x ∈ region i α δ) : slack i x ∈ Icc (-δ) δ := by
  obtain ⟨h₁,h₂,_⟩ := in_slab hx
  rw [slack]
  constructor <;> linarith

theorem chart_displacement (hx : x ∈ region i α δ) (hh : h ∈ Icc (-δ) δ) (k : Face) :
    |outer k (chart i x h) - outer k x| ≤ 6*δ := by
  have hs := start hx
  have hd : |slack i x-h| ≤ 2*δ := by
    rw [abs_le]
    constructor <;> linarith only [hs.1,hs.2,hh.1,hh.2]
  rw [chart,outer_add,add_sub_cancel_left,abs_mul]
  exact (mul_le_mul hd (outer_le i k) (abs_nonneg _) ((abs_nonneg _).trans hd)).trans_eq
    (by ring)

theorem chart_margin (hx : x ∈ region i α δ) (hh : h ∈ Icc (-δ) δ) {k : Face} (hk : k ≠ i) :
    outer k (chart i x h) ≤ base k-6*δ := by
  have hb : outer k x ≤ base k - 12*δ := by
    have hq := (in_slab hx).2.2 k hk
    simpa [base,ite_sub] using hq
  linarith only [hb,(abs_le.mp (chart_displacement hx hh k)).2]

theorem strip_at (hd : 0<δ) (hd' : δ≤1) (hx : x ∈ region i α δ) :
    Strip i (chart i x) δ δ := by
  refine ⟨hd,hd',le_rfl,fun h _ => graph_eq i x h,?_,?_⟩
  · intro h hh k hk
    linarith only [hd,chart_margin hx hh hk]
  unfold chart
  fun_prop

theorem top_zone (hd : 0<δ) (hx : x ∈ region (true,j) α δ) (hh : h ∈ Icc (-δ) δ) :
    chart (true,j) x h ∈ zone (true,j) := by
  intro k hk
  rw [slack,graph_eq,slack]
  linarith only [hd,chart_margin hx hh hk,hh.2]

end Planar.JW.Patch
