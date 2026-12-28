import OPMove
import OQObserve

noncomputable section
open Set Filter
open scoped Topology
namespace Planar.BEJ
open Dimension NP OP

/-- Translation rigidity for two approximating sequences with the same
Hausdorff limit. Coordinate support differences recover the translation. -/
theorem shift {n : ℕ} {K : Set (Space n)} {A : ℕ → Set (Space n)} {w : ℕ → Space n}
    (hk : PR.Solid K) (ha : ∀ j, PR.Solid (A j)) (hA : OQ.Near K A)
    (hB : OQ.Near K (fun j => OP.move (A j) (w j) 0)) :
    Tendsto w atTop (𝓝 0) := by
  have hv (p : Dual n) : Tendsto (fun j => p (w j)) atTop (𝓝 0) := by
    have hu := hA.support_limit hk ha (tendsto_const_nhds (x:=p))
    have ht := hB.support_limit hk (fun j => move_solid (ha j) (w j) 0)
      (tendsto_const_nhds (x:=p))
    have hd := hu.sub ht
    rw [sub_self] at hd
    refine hd.congr fun j => ?_
    rw [move,center_sup (center_body (ha j) (w j)),center_sup (ha j),map_zero,
      sub_zero,sub_sub_cancel]
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have he : Tendsto (fun j => e (w j)) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => hv ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply,map_zero] using
    (e.symm.continuous.tendsto 0).comp he

end Planar.BEJ
