import LHOrder

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}

open Metric
abbrev disk : Set (Space 2) := closedBall 0 1

theorem disk_body : Body disk :=
  ⟨isCompact_closedBall _ _,convex_closedBall _ _,⟨0,mem_closedBall_self zero_le_one⟩⟩

theorem diagonal (hA : Body A) : mixed A A=volume.real A := by
  have he := increment hA hA zero_le_one
  rw [one_smul,show A+A=(2:ℝ) • A by
    rw [show (2:ℝ)=1+1 by norm_num,hA.convex.add_smul zero_le_one zero_le_one,one_smul],
    show volume.real ((2:ℝ) • A)=2^2*volume.real A by
      simpa [BL.shell] using BL.shell_vol A (0:Space 2) (by norm_num : (0:ℝ)≤2)] at he
  linarith only [he]

theorem upper_dist (ha : Body A) (hb : Body B) (hp : Body P) :
    mixed A P ≤ mixed B P+hausdorffDist A B*mixed disk P := by
  have ht : Tendsto (fun t : ℝ => mixed B P+t*mixed disk P)
      (𝓝[>] (hausdorffDist A B)) (𝓝 (mixed B P+hausdorffDist A B*mixed disk P)) :=
    (show Continuous (fun t : ℝ => mixed B P+t*mixed disk P) by fun_prop).continuousWithinAt.tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hu : hausdorffDist A B<t := ht'
  have hv := hausdorffDist_nonneg.trans_lt hu
  have hf := hausdorffEdist_ne_top_of_nonempty_of_bounded ha.nonempty
    hb.nonempty ha.compact.isBounded hb.compact.isBounded
  have hs : A⊆B+t • disk := by
    intro x hx
    obtain ⟨y,hy,he⟩ := exists_dist_lt_of_hausdorffDist_lt hx hu hf
    refine ⟨y,hy,x-y,⟨t⁻¹ • (x-y),?_,smul_inv_smul₀ hv.ne' _⟩,add_sub_cancel _ _⟩
    rw [disk,mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr hv).le,← dist_eq_norm,inv_mul_le_iff₀ hv,mul_one]
    exact he.le
  have hl := mono ha (hb.add (disk_body.smul t)) hp hs
  rw [add hb (disk_body.smul t) hp,smul disk_body hp hv.le] at hl
  exact hl

theorem mixed_lipschitz (ha : Body A) (hb : Body B) (hp : Body P) :
    |mixed A P-mixed B P| ≤ hausdorffDist A B*mixed disk P := by
  have h₁ := upper_dist ha hb hp
  have h₂ := upper_dist hb ha hp
  rw [hausdorffDist_comm] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end Planar.LH
