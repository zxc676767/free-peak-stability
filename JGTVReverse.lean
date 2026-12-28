import JGTVPair
import JGTVProp

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

/-- Converse direction: no candidate gauge can beat the two-level
shape discrepancy beyond dimension-dependent factors and a linear
error in the varentropy deficit. -/
theorem near_reverse (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : JS.Roots n s u v) :
    ∃ C > 0, ∀ᶠ f in JS.near n s, ∀ g, Law s g → mean g = Center.mu n s →
      ∃ z, discrepancy s u v f z ≤ C * (V.errorV s f + tv f g) := by
  obtain ⟨A,hA,hest⟩ := JS.compact hn hs (lt_min one_pos h.lo)
    (min_le_right 1 u) h.hi (le_max_right 4 v)
  obtain ⟨_,_,hbound⟩ := JS.near_bound hn hs h
  let P := 2*A/floorV n s
  let Q := 2/(floorV n s * Real.exp (-4))
  let R := 4*(response n s u + response n s v)
  have hv := h.lo.trans h.hi
  have hfl := floorV_pos hs
  have hp : 0<P := by unfold P;positivity
  have hq : 0<Q := by unfold Q;positivity
  have hr : 0<R := mul_pos (by norm_num)
    (add_pos (response_pos s h.lo n) (response_pos s hv n))
  refine ⟨2*P+R*(4*Q+2*P),by positivity,?_⟩
  filter_upwards [JS.near_data n s, JS.near_cross hn hs h, hbound,
    (JS.slope_limit hn hs h).eventually (eventually_gt_nhds (half_lt_self (JS.target_pos hs))),
    (JS.offset_limit hn hs h).eventually (eventually_lt_nhds zero_lt_one)]
      with f hf hx he hk hc
  have herr (y : ℝ) (hy : y ∈ Icc (1:ℝ) 4) :
      |JS.secant s u v f y ^ n-JS.profile s f y ^ n| ≤ 2*A*V.errorV s f := by
    have h₁ : y ∈ Icc (min 1 u) (max 4 v) :=
      ⟨(min_le_left _ _).trans hy.1,hy.2.trans (le_max_left _ _)⟩
    exact (hest hx.2.2 y h₁).trans ((mul_le_mul_of_nonneg_left he.1 hA.le).trans_eq (by ring))
  intro g hg hm
  obtain ⟨z,a,ha,b,hb,hd,hj⟩ := paired hf.1 hg hn hs hm hk.le hx.2.1 herr
  refine ⟨z,(propagate hf.1 hn h.lo h.hi hx.1 hx.2.1 hc.le z ha hb hd hj).trans ?_⟩
  have ht := FP.tv_nonneg f g
  have he' := hf.2
  rw [show 2*A*V.errorV s f/floorV n s=P*V.errorV s f by unfold P;ring,
    show 2*tv f g/(floorV n s*Real.exp (-4))=Q*tv f g by unfold Q;ring]
  change 2*(P*V.errorV s f)+R*(4*(Q*tv f g)+2*(P*V.errorV s f)) ≤ _
  linarith only [(by positivity : 0≤P*tv f g),(by positivity : 0≤R*P*tv f g),
    (by positivity : 0≤R*Q*V.errorV s f)]

end Planar.JGTV
