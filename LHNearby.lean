import LHAngle

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}

/-- Comparison against any summand of a nearby body K. This is a finite
mixed-area substitute for passing to a curvature trace. -/
theorem nearby (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (hr : 1<r) :
    ∃ C>0, ∀ᶠ f in near 2 s, ∀ z P K R, Body P → Body K → 0≤R →
      Summand K P R →
      deviation (H s u v f z u) (H s u v f z v) P ≤
        r*Real.sqrt (V.errorV s f)*span s u v f*length (H s u v f z v) P +
        (r*Real.sqrt (V.errorV s f)*span s u v f+Real.sqrt (2*(C*V.errorV s f)))*R*length (H s u v f z v) K+
        14*(C*V.errorV s f)*R*mixed (H s u v f z v) K := by
  have hr' := zero_lt_one.trans hr
  obtain ⟨a,b,ha,hu,hv,hw⟩ := LA.star_bound hs h (show 1<r^2 by nlinarith)
  obtain ⟨C,hC,hg⟩ := prepare hs h ha b
  refine ⟨C,hC,?_⟩
  filter_upwards [near_data 2 s,near_cross (by decide) hs h,hw,hg] with f hf hk he hg'
  intro z P K R hP hK hR hsum
  obtain ⟨x,y,hxy,hd⟩ := he z
  obtain ⟨hx,hy,h₁,h₂⟩ := hxy.bounds h hu hv
  have hx' := ha.trans_le hx.1
  have hS (m) (hm : 0<m) : PR.Solid (H s u v f z m) :=
    HG.body_solid hf.1 (scale_pos hf.1 hk.1) hk.2.1 z (MT.T_mem s hm)
  obtain ⟨l,hl,hl',hl''⟩ := bridge hf.1 hk.1 hk.2.1 z hx' h₁ (h.hi.le.trans h₂)
  obtain ⟨t,ht,ht',ht''⟩ := bridge hf.1 hk.1 hk.2.1 z hx' (h₁.trans h.hi.le) h₂
  obtain ⟨hm,hn⟩ := hg' z
  have hb := (H_unit hf.1 (by decide) h.lo h.hi hk.1 z).2
  have hp := hf.2
  have hs' : 0<span s u v f := sub_pos.mpr (LA.w_strict hk.2.1 h.lo h.hi)
  have hh := endpoint hxy (LA.w_strict hk.2.1 hx' (h₁.trans_lt (h.hi.trans_le h₂))) hl' ht'
  have hu' := (H_unit hf.1 (by decide) h.lo h.hi hk.1 z).1
  refine angle (hS _ h.lo) (hS _ (h.lo.trans h.hi)) (hS _ hx')
    (hS _ (ha.trans_le hy.1)) hP hK hu' hb hsum hR (mul_nonneg hC.le hp.le)
    (show 0≤r*Real.sqrt (V.errorV s f)*span s u v f by positivity)
    hm (hn x hx) (hn y hy) hl ht hl'' ht'' ?_ ?_
  · exact hh.imp (fun p => ⟨congrArg (H s u v f z) p.1,p.2⟩)
      (fun p => ⟨congrArg (H s u v f z) p.1,p.2⟩)
  refine (mul_le_mul_of_nonneg_left hd.le (sq_nonneg (l-t))).trans_eq ?_
  have hsp : span s u v f = (l-t)*
      (LA.w s (offsetF s u v f) x-LA.w s (offsetF s u v f) y) := by
    unfold span
    linarith only [hl',ht']
  rw [mul_pow (r*Real.sqrt _),mul_pow r,Real.sq_sqrt hp.le,hsp]
  ring


end Planar.LH
