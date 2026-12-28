import BAVSegment
import BAVVolume
import BAVMark

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAV
open Dimension ND NP NJ Ref
variable {m n : ℕ} {s ε η τ y : ℝ} {K P : Set (Space n)} {p : Space n}

open Polynomial

def motionPoly (n : ℕ) (ε η : ℝ) : Polynomial ℝ :=
  C (2^n) - C (2/(n.factorial:ℝ))*(C ε+C (η-ε)*X)^n

theorem path_eq (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1)
    (hle : ε≤η) : OQ.path (cut n ε) (cut n η)=motionPoly n ε η := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Icc_infinite (zero_lt_one : (0:ℝ)<1)).mono ?_)
  intro t ht
  change (OQ.path (cut n ε) (cut n η)).eval t=(motionPoly n ε η).eval t
  have hp : ε+t*(η-ε)∈Ioo (0:ℝ) 1 := by
    refine ⟨add_pos_of_pos_of_nonneg hε.1 (mul_nonneg ht.1 (sub_nonneg.mpr hle)),?_⟩
    linarith only [hη.2,mul_le_of_le_one_left (sub_nonneg.mpr hle) ht.2]
  rw [OQ.value (cut_solid hn hε) (cut_solid hn hη) ht,segment_eq hn hε hη hle ht,
    cut_volume hn hp,motionPoly]
  simp only [eval_sub,eval_C,eval_mul,eval_pow,eval_add,eval_X,mul_comm (η-ε) t]
  ring

theorem coefficients (m : ℕ) (ε η : ℝ) :
    let P := motionPoly (m+2) ε η
    P.derivative.eval 0 =
      -2/((m+2).factorial:ℝ)*((m+2:ℕ):ℝ)*ε^(m+1)*(η-ε) ∧
    P.derivative.derivative.eval 0 =
      -2/((m+2).factorial:ℝ)*((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*ε^m*(η-ε)^2 := by
  dsimp only [motionPoly]
  simp only [map_sub,derivative_C,derivative_C_mul,derivative_pow_succ,derivative_mul,map_add,
    derivative_X,zero_mul,zero_add,add_zero,mul_one,zero_sub,map_neg,eval_neg,eval_mul,eval_zero,eval_sub,
    eval_C,eval_pow,eval_add,eval_X,mul_zero,Nat.cast_add,Nat.cast_one]
  constructor <;> ring

def energy (m : ℕ) (ε η : ℝ) :=
  let D := ((m+2).factorial:ℝ)*volume.real (cut (m+2) ε)
  (2*ε^(m+1)*(η-ε)/D)^2 + 2*ε^m*(η-ε)^2/D

theorem energy_pos (m : ℕ) (hε : ε∈Ioo (0:ℝ) 1) (hle : ε<η) :
    0<energy m ε η := by
  have hv := (cut_solid (show 1<m+2 by omega) hε).pos
  have hp := sub_pos.mpr hle
  have h₁ := hε.1
  unfold energy
  positivity

theorem energy_eq (m : ℕ) (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (hle : ε≤η) :
    OQ.Q (cut (m+2) ε) (cut (m+2) ε) (cut (m+2) η)=energy m ε η := by
  have hn : 1<m+2 := by omega
  have hk := cut_solid hn hε
  have hb := cut_solid hn hη
  have h := OU.radial_energy hk hb zero_lt_one
  rw [one_smul,ON.curvature,ON.logSlope,OQ.start hk hb,path_eq hn hε hη hle,
    (coefficients m ε η).1,(coefficients m ε η).2] at h
  rw [h]
  have hv := hk.pos
  unfold energy
  dsimp only
  field_simp
  ring

end Planar.BAV