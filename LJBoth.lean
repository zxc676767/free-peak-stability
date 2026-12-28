import LJPair
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.LJ
open Dimension
variable {n : ℕ} {t : ℝ}
variable {S : Base n} {F G W H D : Space n → ℝ}
variable {J K U V : Space n → ℝ} {δ : ℝ}

variable (h : Pair S F J G K U V)
include h

theorem Pair.nonneg : 1 ≤ ∫ x in S.carrier, U x+V x := by
  apply sub_nonneg.mp
  rw [← h.integral_loss.2]
  exact setIntegral_nonneg S.cp.measurableSet (h.top.control h.bot h.cup h.clo).defect

theorem Pair.both (hδ : 0 < δ) (hs : δ ≤ 1/16)
    (hv : (∫ x in S.carrier, U x+V x) ≤ 1+δ) :
    let z := mean S (fun y => F y-G y)
    (∫ x in S.carrier, |F x-G x-z| + |J x-K x+z|) ≤ 2000*2^n * Real.sqrt δ := by
  intro z
  have hu := h.one hδ hs hv
  have hr := h.rev.one hδ hs (by simp_rw [add_comm (V _)]; exact hv)
  rw [h.center] at hr
  simp_rw [sub_neg_eq_add] at hr
  have hi : IntegrableOn (fun _ : Space n => z) S.carrier :=
    integrableOn_const.mpr (Or.inr S.cp.measure_lt_top)
  have hf : IntegrableOn (fun x => |F x-G x-z|) S.carrier := ((h.f.sub h.g).sub hi).abs
  have hj : IntegrableOn (fun x => |J x-K x+z|) S.carrier := ((h.j.sub h.k).add hi).abs
  rw [integral_add hf hj]
  exact (add_le_add hu hr).trans (by
    linarith only [show 0 ≤ (2:ℝ)^n * Real.sqrt δ by positivity])

theorem Pair.small (hs : (∫ x in S.carrier, U x+V x)-1 ≤ 1/16) :
    let z := mean S (fun y => F y-G y)
    (∫ x in S.carrier, |F x-G x-z| + |J x-K x+z|) ≤
      2000*2^n * Real.sqrt ((∫ x in S.carrier, U x+V x)-1) := by
  rcases (sub_nonneg.mpr h.nonneg).eq_or_lt with he|he
  · rw [← he]
    have ht : Tendsto (fun δ : ℝ => 2000*2^n*Real.sqrt δ) (𝓝[>] 0)
        (𝓝 (2000*2^n*Real.sqrt 0)) :=
      (Real.continuous_sqrt.continuousWithinAt.tendsto.const_mul _)
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num))] with δ hp he'
    have hδ : 0 < δ := hp
    exact h.both hδ (le_of_lt he') (by linarith only [he,hδ])
  exact h.both he hs (by linarith)

end Planar.LJ
