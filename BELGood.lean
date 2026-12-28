import LUNear
import OQNear
import OPBlend
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEL
open Dimension ND Ref
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
    {s r t y ε : ℝ} {f : Space (m+2) → ℝ}
    {U W : ℕ → Set (Space (m+2))} {Z : ℕ → Space (m+2)}
    {F : ℕ → Space (m+2) → ℝ} {D : ℕ → ℝ}

open JS LT LK JGTV LU
variable {u v : ℝ} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
    {o : ℕ → Space (m+2)}

theorem good (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : JS.Roots (m+2) s u v)
    (hk : PR.Solid K) (hf : Tendsto F atTop (JS.near (m+2) s))
    (ha : OQ.Near K (fun j => LU.normalized (F j) u (e j) (o j)))
    (hb : OQ.Near K (fun j => LU.normalized (F j) v (e j) (o j)))
    (he : ∀ j, MeasurePreserving (e j) volume volume) :
    ∃ R D : ℝ, 0<R ∧ 0<D ∧ ∀ᶠ j in atTop, LU.good u v R D s (F j) (e j) (o j) := by
  have hn : 0<m+2 := by omega
  obtain ⟨L,hL⟩ := hk.compact.isBounded.subset_closedBall 0
  let R := |L|+1
  have hR : 0<R := by unfold R; positivity
  have hsub (A) (hA : PR.Solid A) (hd : hausdorffDist K A<1) : A⊆closedBall 0 R := by
    intro x hx
    have hh := hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty hA.nonempty
      hk.compact.isBounded hA.compact.isBounded
    obtain ⟨y,hy,hy'⟩ := exists_dist_lt_of_hausdorffDist_lt' hx hd hh
    refine mem_closedBall.mpr ((dist_triangle x y 0).trans ?_)
    rw [dist_comm x y,add_comm]
    exact add_le_add ((mem_closedBall.mp (hL hy)).trans (le_abs_self _)) hy'.le
  obtain ⟨D,hD,hbm⟩ := near_bm hn hs h
  have ht := (error_limit (m+2) s).const_mul D
  rw [mul_zero] at ht
  refine ⟨R,D,hR,hD,?_⟩
  unfold OQ.Near at ha hb
  filter_upwards [hf.eventually (near_data _ s),hf.eventually (near_cross hn hs h),
    hf.eventually hbm,hf.eventually (ht.eventually_lt_const zero_lt_one),
    ha.eventually_lt_const zero_lt_one,hb.eventually_lt_const zero_lt_one]
    with j hF hg hq hx hU hV
  have hl (t) (hp : 0<t) (hv : volume.real (H s u v (F j) 0 t)=1) :
      PR.Solid (unitLevel (F j) t) ∧ volume.real (unitLevel (F j) t)=1 := by
    rw [← body_eq hn hF.1 hp hg.1 hg.2.1 hv]
    exact ⟨HG.body_solid hF.1 (scale_pos hF.1 hg.1) hg.2.1 0 (MT.T_mem _ hp),hv⟩
  obtain ⟨h₁,h₂⟩ := H_unit hF.1 hn h.lo h.hi hg.1 0
  have hv := h.lo.trans h.hi
  have hm := hq 0 (1/2) (by norm_num)
  rw [body_eq hn hF.1 h.lo hg.1 hg.2.1 h₁,body_eq hn hF.1 hv hg.1 hg.2.1 h₂] at hm
  obtain ⟨h₃,va⟩ := hl u h.lo h₁
  obtain ⟨h₄,vb⟩ := hl v hv h₂
  change D * V.errorV s (F j) < 1 at hx
  have hlt := hm.2.trans (show 1+D*V.errorV s (F j) ≤ 2 by linarith only [hx])
  have hA : PR.Solid (LU.normalized (F j) u (e j) (o j)) := solid_aff (he j) _ h₃
  have hB : PR.Solid (LU.normalized (F j) v (e j) (o j)) := solid_aff (he j) _ h₄
  refine ⟨he j,hA,hB,(volume_aff (he j) _ _).trans va,(volume_aff (he j) _ _).trans vb,?_,?_⟩
  · rintro _ ⟨_,⟨x,hu,rfl⟩,_,⟨y,hv,rfl⟩,rfl⟩
    exact convex_closedBall _ _ (hsub _ hA hU hu) (hsub _ hB hV hv)
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1-1/2) (by norm_num)
  simp only [LU.normalized,mix_aff,volume_aff (he j),Real.sq_sqrt hF.2.le]
  exact ⟨hlt,hF.2,by linarith only [hm.2]⟩

end Planar.BEL
