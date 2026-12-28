import LPChain

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

namespace Curve
variable (P : KL.Face A up) (Q : KL.Face A down)

def wall (i : Fin 4) (a : ℝ) := tag i (fun x => a * unit 0 1 x)

theorem wall_int (i : Fin 4) (a : ℝ) : Integrable (wall i a) base :=
  tag_int _ ((unit_int 0 1).const_mul _)

theorem wall_nn (i : Fin 4) {a : ℝ} (ha : 0 ≤ a) (ω : Index) : 0 ≤ wall i a ω :=
  mul_nonneg (bit_nn _ _) (mul_nonneg ha (unit_nn _ _ _))

theorem wall_eval (i : Fin 4) (a : ℝ) : (∫ ω, wall i a ω ∂base) = a := by
  unfold wall
  rw [tag_eval,integral_const_mul,unit_eval zero_le_one,sub_zero,mul_one]

theorem endpoints : P.l = Q.l ∧ P.r = Q.r :=
  ⟨(range_eq P).1.symm.trans (range_eq Q).1,(range_eq P).2.symm.trans (range_eq Q).2⟩

theorem height {x : ℝ} (hx : x∈Icc P.l P.r) : 0 ≤ P.F x + Q.F x := by
  obtain ⟨w,hw,he,hf⟩ := P.att _ hx
  have hq := Q.bound w hw
  rw [he] at hq
  change -up w ≤ _ at hq
  rw [hf] at hq
  linarith only [hq]

def surfaceData : Data base where
  U := graph P 0
  D := graph Q 1
  l := wall 2 (P.F P.l + Q.F Q.l)
  r := wall 3 (P.F P.r + Q.F Q.r)
  il := wall_int _ _
  ir := wall_int _ _
  nl := Eventually.of_forall (wall_nn _ (by
    rw [← (endpoints P Q).1]; exact height P Q (left_mem_Icc.mpr P.lr)))
  nr := Eventually.of_forall (wall_nn _ (by
    rw [← (endpoints P Q).2]; exact height P Q (right_mem_Icc.mpr P.lr)))

theorem moments (P : KL.Face A Y) (i : Fin 4) :
    (∫ ω, (graph P i).τ ω * (graph P i).m ω ∂base) = P.F P.r - P.F P.l := by
  rw [← tip P i,Chain.tip]
  change _ = (P.F P.l + _) - P.F P.l
  ring

theorem balanced : (surfaceData P Q).balanced (fun _ => 1) := by
  simp only [Data.balanced,surfaceData,one_mul,wall_eval,moments]
  constructor
  · change (graph P 0).width = (graph Q 1).width
    rw [width,width,(endpoints P Q).1,(endpoints P Q).2]
  ring
end Curve

end Planar.LP
