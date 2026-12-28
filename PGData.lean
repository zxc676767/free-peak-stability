import PDResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PG
open Dimension NP KG KL.Plane OA OC LP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b w : Ω → ℝ} {e : E ≃L[ℝ] Space 2} {R : ℝ} {U : Dual 2 → ℝ}

structure Axis (μ : Measure Ω) where
  a : Ω → ℝ
  b : Ω → ℝ
  ma : Measurable a
  mb : Measurable b
  ia : Integrable a μ
  ib : Integrable b μ

theorem pos_int (ha : Integrable a μ) : Integrable (fun ω => max (a ω) 0) μ := by
  exact ha.sup (integrable_zero Ω ℝ μ)

def chain (ma : Measurable a) (mb : Measurable b) (ia : Integrable a μ) (ib : Integrable b μ) :
    LP.Chain μ where
  τ ω := -a ω / b ω
  m ω := max (b ω) 0
  c := 0
  meas := ma.neg.div mb
  nn := Eventually.of_forall fun _ => le_max_right _ _
  mass := pos_int ib
  moment := by
    refine (ia.neg.indicator (measurableSet_lt measurable_const mb) (s:={ω | 0<b ω})).congr ?_
    filter_upwards with ω
    by_cases h : 0<b ω
    · simp [h,max_eq_left h.le,div_mul_cancel₀ _ h.ne']
    simp [h,max_eq_right (le_of_not_gt h)]

def data (d : Axis μ) : LP.Data μ where
  U := chain d.ma d.mb d.ia d.ib
  D := chain d.ma d.mb.neg d.ia d.ib.neg
  l ω := if d.b ω=0 then max (-d.a ω) 0 else 0
  r ω := if d.b ω=0 then max (d.a ω) 0 else 0
  il := (pos_int d.ia.neg).indicator (measurableSet_eq_fun d.mb measurable_const)
    (s:={ω | d.b ω=0})
  ir := (pos_int d.ia).indicator (measurableSet_eq_fun d.mb measurable_const)
    (s:={ω | d.b ω=0})
  nl := Eventually.of_forall fun ω => by split <;> simp
  nr := Eventually.of_forall fun ω => by split <;> simp
end Planar.PG
