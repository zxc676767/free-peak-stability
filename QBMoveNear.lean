import OQMoving
import OPBlend
import BLShell
import MDInterior

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QB
open Dimension NP NJ BL OQ
variable {n : ℕ} {K A : Set (Space n)} {H : ℕ → Set (Space n)} {Z : ℕ → Space n}
  {d k : ℕ → ℝ} {x z : Space n} {β r : ℝ}

theorem shell_body (hA : PR.Solid A) (hr : 0<r) (z : Space n) :
    PR.Solid (shell A z r) := by
  simpa only [NJ.center_eq,neg_neg,shell,show r • A=(fun x => r • x) '' A from rfl,image_image]
    using OP.center_body (OQ.solid_scaled hA hr) (-z)

theorem shell_near (hk : PR.Solid K) (hh : Near K H) (hv : ∀ j, PR.Solid (H j))
    (hk' : ∀ j, 0<k j) (hκ : Tendsto k atTop (𝓝 1)) (hZ : Tendsto Z atTop (𝓝 0)) :
    Near K (fun j => shell (H j) (Z j) (k j)) := by
  obtain ⟨M,hM⟩ := hk.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  let e := fun j : ℕ => hausdorffDist K (H j)+1/((j:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := by
    unfold Near at hh
    simpa only [e,zero_add] using hh.add tendsto_one_div_add_atTop_nhds_zero_nat
  have ht₀ := ((((hκ.const_sub 1).abs).mul_const |M|).add (hκ.mul he)).add hZ.norm
  rw [sub_self,abs_zero,zero_mul,mul_zero,zero_add,norm_zero,add_zero] at ht₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht₀
    (fun _ => hausdorffDist_nonneg) (fun j => ?_)
  have hj : hausdorffDist K (H j)<e j := lt_add_of_pos_right _ (by positivity)
  have ht := hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty (hv j).nonempty
    hk.compact.isBounded (hv j).compact.isBounded
  have hp : 0<k j := hk' j
  have he' := hausdorffDist_nonneg.trans hj.le
  have hl (x y : Space n) (hx : x∈K) (hd : dist x y<e j) :
      dist x (Z j+k j • y)≤ |1-k j| * |M|+k j*e j+‖Z j‖ := by
    refine (dist_triangle x (k j • y) _).trans (add_le_add ?_ ?_)
    case refine_2 => rw [dist_comm,dist_eq_norm,add_sub_cancel_right]
    rw [dist_eq_norm,show x-k j • y = (1-k j) • x + k j • (x-y) by
      rw [sub_smul,one_smul,smul_sub];abel]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg hp.le,←dist_eq_norm]
    exact add_le_add (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_abs_self _)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hd.le hp.le)
  refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · intro x hx
    obtain ⟨y,hy,hd⟩ := exists_dist_lt_of_hausdorffDist_lt hx hj ht
    exact ⟨_,⟨y,hy,rfl⟩,hl x y hx hd⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx,hd⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hj ht
  exact ⟨x,hx,by rw [dist_comm];exact hl x y hx hd⟩


theorem scale_identity (h : 0<r) (u : ℝ) : 1+r*((u-1)/r) = u := by
  rw [mul_div_cancel₀ _ h.ne']
  ring

theorem shell_geometry (hk : PR.Solid K) (hz : 0∈interior K)
    (hh : Near K H) (hv : ∀ j, PR.Solid (H j))
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0)) (hκ : ∀ j, 0<k j)
    (ha : Tendsto (fun j => (k j-1)/d j) atTop (𝓝 β))
    (hb : Tendsto (fun j => (d j)⁻¹ • Z j) atTop (𝓝 x)) :
    Near K (fun j => shell (H j) (Z j) (k j)) ∧
    (∀ j, PR.Solid (shell (H j) (Z j) (k j))) ∧
    (∀ᶠ j in atTop, 0∈interior (H j) ∧ 0∈interior (shell (H j) (Z j) (k j))) := by
  have h₁ : Tendsto k atTop (𝓝 1) := by
    have h := (hd'.mul ha).const_add 1
    rw [zero_mul,add_zero] at h
    exact h.congr' (Eventually.of_forall fun j => scale_identity (hd j) _)
  have h₂ : Tendsto Z atTop (𝓝 0) := by
    have h := hd'.smul hb
    rw [zero_smul] at h
    exact h.congr' (Eventually.of_forall fun j => smul_inv_smul₀ (hd j).ne' _)
  have hs := shell_near hk hh hv hκ h₁ h₂
  have hu := fun j => shell_body (hv j) (hκ j) (Z j)
  refine ⟨hs,hu,?_⟩
  have hi := singleton_subset_iff.mpr hz
  filter_upwards [MD.inside hk.compact hk.nonempty hv hh isCompact_singleton hi,
    MD.inside hk.compact hk.nonempty hu hs isCompact_singleton hi] with j hj hj'
  exact ⟨hj (mem_singleton _),hj' (mem_singleton _)⟩

end Planar.QB
