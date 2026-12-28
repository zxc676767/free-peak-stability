import LHResidual
import LHUniform

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}

def span (s u v : ℝ) (f : Space 2 → ℝ) :=
  LA.w s (offsetF s u v f) u - LA.w s (offsetF s u v f) v

def deviation (A B P : Set (Space 2)) := |mixed A P-mixed B P|

def length (B P : Set (Space 2)) := Real.sqrt ((mixed B P)^2-volume.real P)

/-- The estimate acts simultaneously on every compact convex summand test,
after the density and the shift have been chosen. No directional regularity
or positive area of the test body is assumed. -/
theorem uniform (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (hr : 1<r) :
    ∃ C>0, ∀ᶠ f in near 2 s, ∀ z P R, Body P → 0≤R →
      Summand (H s u v f z v) P R →
      deviation (H s u v f z u) (H s u v f z v) P ≤
        r*Real.sqrt (V.errorV s f)*span s u v f*length (H s u v f z v) P +
        C*V.errorV s f*R := by
  have hr' := zero_lt_one.trans hr
  obtain ⟨a,b,ha,hu,hv,hw⟩ := LA.star_bound hs h (show 1<r^2 by nlinarith)
  obtain ⟨C,hC,hg⟩ := prepare hs h ha b
  refine ⟨8*C,by positivity,?_⟩
  filter_upwards [near_data 2 s,near_cross (by decide) hs h,hw,hg] with f hf hk he hg'
  intro z P R hP hR hsum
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
  rw [mul_assoc 8 C (V.errorV s f)]
  refine transfer (hS _ h.lo) (hS _ (h.lo.trans h.hi)) (hS _ hx')
    (hS _ (ha.trans_le hy.1)) hP hb hsum hR (mul_nonneg hC.le hp.le)
    (show 0≤r*Real.sqrt (V.errorV s f)*span s u v f by positivity)
    hm (hn x hx) (hn y hy) hl ht hl'' ht'' ?_
  refine (mul_le_mul_of_nonneg_left hd.le (sq_nonneg (l-t))).trans_eq ?_
  have hsp : span s u v f = (l-t)*
      (LA.w s (offsetF s u v f) x-LA.w s (offsetF s u v f) y) := by
    unfold span
    linarith only [hl',ht']
  rw [mul_pow (r*Real.sqrt _),mul_pow r,Real.sq_sqrt hp.le,hsp]
  ring

end Planar.LH
