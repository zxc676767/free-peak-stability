import BEYBase
import BDWBudget
import ORNear
import LUNear
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEL
open Dimension ND NP NJ OP OQ Ref
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
    {s r t y ε : ℝ} {f : Space (m+2) → ℝ}
    {U W : ℕ → Set (Space (m+2))} {Z : ℕ → Space (m+2)}
    {F : ℕ → Space (m+2) → ℝ} {D : ℕ → ℝ}

theorem compare (hk : PR.Solid K) (hx : PR.Solid X) (hz : 0∈Y) (hy : Y⊆closedBall 0 ε)
    (z p : Space (m+2)) (t : ℝ) (hr : hausdorffDist K X<r) :
    hausdorffDist (t • NJ.center K p) (t • NJ.center X z+Y) ≤
      ‖t‖*(dist z p+r)+ε := by
  have h₁ := hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty hx.nonempty
    hk.compact.isBounded hx.compact.isBounded
  have hp : 0<r := hausdorffDist_nonneg.trans_lt hr
  have hε : 0≤ε := by simpa using mem_closedBall.mp (hy hz)
  have hl (a b w : Space (m+2)) (hd : dist a b<r) (hw : w∈Y) :
      dist (t • (-p+a)) (t • (-z+b)+w) ≤ ‖t‖*(dist z p+r)+ε := by
    refine (dist_triangle _ (t • (-z+b)) _).trans ?_
    rw [dist_self_add_right,dist_eq_norm,←smul_sub,norm_smul,add_sub_add_comm]
    have h := norm_add_le (-p- -z) (a-b)
    rw [show -p- -z=z-p by abel,←dist_eq_norm,←dist_eq_norm] at h
    rw [show -p- -z=z-p by abel]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl hd.le))
      (norm_nonneg _)) (by simpa using mem_closedBall.mp (hy hw))
  rw [center_eq,center_eq]
  refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    obtain ⟨b,hb,hd⟩ := exists_dist_lt_of_hausdorffDist_lt ha hr h₁
    exact ⟨_,⟨_,⟨_,⟨b,hb,rfl⟩,rfl⟩,0,hz,rfl⟩,hl a b 0 hd hz⟩
  rintro _ ⟨_,⟨_,⟨b,hb,rfl⟩,rfl⟩,w,hw,rfl⟩
  obtain ⟨a,ha,hd⟩ := exists_dist_lt_of_hausdorffDist_lt' hb hr h₁
  exact ⟨_,⟨_,⟨a,ha,rfl⟩,rfl⟩,by rw [dist_comm];exact hl a b w hd hw⟩

theorem near (hk : PR.Solid K) (hu : ∀ j, PR.Solid (U j)) (ha : Near K U)
    (hz : Tendsto Z atTop (𝓝 p)) (h₀ : ∀ j, 0∈W j)
    (hw : ∀ j, W j⊆closedBall 0 (D j)) (hd : Tendsto D atTop (𝓝 0)) (t : ℝ) :
    Near (t • NJ.center K p) (fun j => t • NJ.center (U j) (Z j)+W j) := by
  unfold Near at ha ⊢
  have he := (hz.dist (tendsto_const_nhds (x:=p))).add (ha.add tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := (he.const_mul ‖t‖).add hd
  rw [dist_self,zero_add,zero_add,mul_zero,zero_add] at hl
  exact squeeze_zero (fun _ => hausdorffDist_nonneg) (fun j => compare hk (hu j) (h₀ j)
    (hw j) (Z j) p t (lt_add_of_pos_right _ (by positivity))) hl

end Planar.BEL
