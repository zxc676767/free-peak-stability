import ORRecovery
import QCResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZT
open Ref
open Dimension NP NJ OQ OR
variable {m : ℕ} {Y : Set (Space (m+2))}
  {d : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

/-- Every recovery trace is witnessed by two interior body sequences.
    Their separation stays proportional to the recovery parameter. -/
theorem recovery_motion (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0)) :
    QC.Motion Y (fun j => ON.segment (R j).A (R j).B (3/4))
      (fun j => ON.segment (R j).A (R j).B (1/4)) (fun j => d j/2) F := by
  have ha (j) := (R j).G.H.left
  have hb (j) := (R j).G.H.right
  have hu : (3/4:ℝ)∈Ioo 0 1 := by constructor <;> norm_num
  have hv : (1/4:ℝ)∈Ioo 0 1 := by constructor <;> norm_num
  have hu' := Ioo_subset_Icc_self hu
  have hv' := Ioo_subset_Icc_self hv
  let S := fun t j => ON.segment (R j).A (R j).B t
  have hl (t : ℝ) (ht : t∈Ioo 0 1) :
      Tendsto (fun j => error 2 (S t j) (S (1/4) j) (S (3/4) j) 0 (d j/2) F)
        atTop (𝓝 0) := by
    refine (hr.trace (fun _ => t) (fun _ => ht)).congr' (Eventually.of_forall fun j => ?_)
    apply integral_congr_ae
    filter_upwards with ω
    unfold S OQ.loss
    rw [OQ.support (ha j) (hb j) hu',OQ.support (ha j) (hb j) hv']
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring_nf
  refine ⟨by omega,hk,hz,fun j => stable (ha j) (hb j) hu',
    fun j => stable (ha j) (hb j) hv',
    hr.nearA.interval hr.nearB hk ha hb (fun _ => hu'),
    hr.nearA.interval hr.nearB hk ha hb (fun _ => hv'),
    fun j => half_pos (hd j),?_,hf,hl _ hu,hl _ hv⟩
  simpa only [zero_div] using hd'.div_const 2

end Planar.ZT
