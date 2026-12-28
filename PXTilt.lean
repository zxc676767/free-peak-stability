import PXCarrier

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ}
  {w : Ω → ℝ} {U V K : Set (Space 2)} {C : Set KG.E} {ω : Ω}
  {x : Space 2} {z : KG.E} {k : ℝ}

open Curve
variable {S : KG.Profile A}

theorem tilt_weight (h : Parallel S d p g) (hd : 0<d) (hR : 0<p+g) :
    Weight LP.base (tilt S d) (p+g) := by
  have hl := left_mem_Icc.mpr (zero_le_one' ℝ)
  have hr := right_mem_Icc.mpr (zero_le_one' ℝ)
  refine ⟨?_,Eventually.of_forall fun ω => ?_⟩
  · have hm : Measurable (tilt S d) := by
      unfold tilt
      exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        measurable_const (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
          measurable_const measurable_const)
    exact hm.aestronglyMeasurable
  unfold tilt
  split
  · exact ⟨(div_pos hd (h.pos _ hl)).le,(div_le_iff₀ (h.pos _ hl)).mpr (h.thick _ hl)⟩
  split
  · exact ⟨(div_pos hd (h.pos _ hr)).le,(div_le_iff₀ (h.pos _ hr)).mpr (h.thick _ hr)⟩
  exact ⟨le_rfl,hR.le⟩

theorem tilt_apply (h : Parallel S d p g) (ω : Index) :
    tilt S d ω * (carrier S).l ω = wall 2 d ω ∧
    tilt S d ω * (carrier S).r ω = wall 3 d ω ∧
    tilt S d ω * (carrier S).U.m ω = 0 ∧ tilt S d ω * (carrier S).D.m ω = 0 := by
  have hl := (h.pos 0 (left_mem_Icc.mpr zero_le_one)).ne'
  have hr := (h.pos 1 (right_mem_Icc.mpr zero_le_one)).ne'
  rw [(carrier_ends S).1,(carrier_ends S).2]
  rcases ω with ⟨i,u⟩
  fin_cases i <;> simp +decide [tilt,carrier,surfaceData,graph,wall,tag,bit,Set.indicator,
    ← mul_assoc,hl,hr]

theorem tilt_balanced (h : Parallel S d p g) : (carrier S).balanced (tilt S d) := by
  have ha (ω : Index) := (tilt_apply h ω).2.2.1
  have hb (ω : Index) := (tilt_apply h ω).2.2.2
  have hu (ω : Index) : tilt S d ω * ((carrier S).U.τ ω * (carrier S).U.m ω) = 0 := by
    rw [mul_left_comm,ha,mul_zero]
  have hv (ω : Index) : tilt S d ω * ((carrier S).D.τ ω * (carrier S).D.m ω) = 0 := by
    rw [mul_left_comm,hb,mul_zero]
  simp only [Data.balanced,hu,hv,ha,hb,(tilt_apply h _).1,(tilt_apply h _).2.1,
    integral_zero,add_zero,wall_eval,and_self]

theorem tilt_obs (h : Parallel S d p g) (D : Set KG.E) (ω : Index) :
    tilt S d ω * (carrier S).obs D ω = wall 3 d ω * LP.right D - wall 2 d ω * LP.left D := by
  obtain ⟨hl,hr,ha,hb⟩ := tilt_apply h ω
  simp only [Data.obs,Chain.density,mul_add,mul_sub]
  rw [← mul_assoc,hr,← mul_assoc,hl,mul_left_comm (tilt _ _ ω) (roof _ _ _),ha,
    mul_left_comm (tilt _ _ ω) (roof _ _ _),hb,mul_zero,mul_zero,add_zero,add_zero]

theorem tilt_test {S : KG.Profile (e ⁻¹' X)} (h : Parallel S d p g) (hd : 0<d)
    (he : MeasurePreserving e volume volume) (he' : e (0,d)=b-a)
    (hp : LH.Body (segment ℝ a b)) : (carrier S).test e (tilt S d) (segment ℝ a b) := by
  intro T hT
  rw [← move_mixed T (segment ℝ a b) a,← LH.pull hT (move_body hp _) he,
    vertical_pre hd he',vertical_general hd.le (hT.pre e)]
  simp_rw [tilt_obs h]
  rw [integral_sub ((wall_int _ _).mul_const _) ((wall_int _ _).mul_const _),
    integral_mul_const,integral_mul_const,wall_eval,wall_eval]

end Planar.PX
