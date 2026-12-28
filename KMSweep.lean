import KMDomain

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

variable {η ρ α δ : ℝ} {z : E} {i j : Face}
local instance : IsFiniteMeasure unit := by unfold unit; infer_instance
local instance : SFinite pos := by unfold pos; infer_instance

def vec (i : Face) : E := EuclideanSpace.single i.2 (if i.1 then 1 else -1)
def slack (i : Face) (x : E) := base i - outer i x
def chart (i : Face) (x : E) (h : ℝ) := x+(slack i x-h) • vec i

theorem outer_cont (i : Face) : Continuous (outer i) := by
  rcases i with ⟨s,j⟩
  unfold outer
  cases s <;> fin_cases j <;> norm_num <;> fun_prop

theorem outer_vec (i : Face) : outer i (vec i) = 1 := by
  rcases i with ⟨s,j⟩
  cases s <;> fin_cases j <;> norm_num [outer,vec,EuclideanSpace.single_apply]
  decide

set_option maxHeartbeats 1000000 in
theorem outer_le (i j : Face) : |outer j (vec i)| ≤ 3 := by
  rcases i with ⟨s,l⟩
  rcases j with ⟨t,m⟩
  cases s <;> cases t <;> fin_cases l <;> fin_cases m <;>
    norm_num [outer,vec,EuclideanSpace.single_apply,a,b,k,abs_le] <;>
    split_ifs <;> norm_num1
  all_goals decide

theorem outer_add (i j : Face) (x : E) (s : ℝ) :
    outer j (x+s • vec i) = outer j x+s*outer j (vec i) := by
  simpa using outer_lin j x (vec i) 1 s

theorem slack_add (i : Face) (x : E) (s : ℝ) :
    slack i (x+s • vec i) = slack i x-s := by
  rw [slack,outer_add,outer_vec,slack];ring

theorem graph_eq (i : Face) (x : E) (h : ℝ) : outer i (chart i x h) = base i-h := by
  rw [chart,outer_add,outer_vec,slack];ring

theorem slack_cont (i : Face) : Continuous (slack i) :=
  continuous_const.sub (outer_cont i)

theorem slab_meas (i : Face) (T δ : ℝ) : MeasurableSet (slab i T δ) := by
  simp only [slab,setOf_and,setOf_forall]
  refine (measurableSet_lt measurable_const (outer_cont i).measurable).inter
    ((measurableSet_le (outer_cont i).measurable measurable_const).inter ?_)
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_le (outer_cont j).measurable measurable_const

theorem region_meas (i : Face) (α δ : ℝ) : MeasurableSet (region i α δ) := by
  unfold region; split
  · exact slab_meas ..
  exact (slab_meas ..).diff (slab_meas ..)
end Planar.JW.Patch
