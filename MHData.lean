import LXSurface
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane LB
variable {K P J Q D A B : Set (Space 2)}
  {s u v e t R a c M b : ℝ} {U W : ℝ → ℝ}
  {h : Set (Space 2) → ℝ}
attribute [local instance] LB.unit_prob

structure SmallPart (K P : Set (Space 2)) : Prop where
  body : Body P
  split : ∃ J, ∃ R : ℝ, Body J ∧ 0≤R ∧ R≤4 ∧ P+J=R • K

structure LocalEstimate (K : Set (Space 2)) (h : Set (Space 2) → ℝ) (e : ℝ) : Prop where
  solid : PR.Solid K
  unit : volume.real K=1
  sum : ∀ P Q, Body P → Body Q → h (P+Q)=h P+h Q
  scale : ∀ P, Body P → ∀ t : ℝ, 0≤t → h (t • P)=t*h P
  bound : ∀ P R, Body P → 0≤R → Summand K P R → |h P|≤length K P+e*R

theorem LocalEstimate.zero (hh : LocalEstimate K h e) : |h K|≤2*e := by
  have hk := body hh.solid
  have hs : Summand K K 2 := ⟨K,hk,fun _ _ => (two_mul _).symm⟩
  have he : length K K = 0 := by simp [length,diagonal hk,hh.unit]
  simpa only [he,zero_add,mul_comm e] using hh.bound K 2 hk (by norm_num) hs

theorem Test.small (ht : Test K P J U W c) (hs : 0<1+2*s) (hu : QData s U W) :
    SmallPart K P := by
  letI := ν_prob hs
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hu
  have he : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg ht.inside.2,by linarith only [ht.inside.1]⟩
  refine ⟨ht.left,J,_,ht.right,
    (add_pos (HP.quantile_pos hf ht.inside) (HP.quantile_pos hl he)).le,?_,ht.split⟩
  linarith only [(hf.bounds c (Ioo_subset_Icc_self ht.inside)).2,
    (hl.bounds (-c) (Ioo_subset_Icc_self he)).2]

theorem SmallPart.short (hp : SmallPart K P) (hk : PR.Solid K) (hv : volume.real K=1) :
    length K P ≤ 4 := by
  obtain ⟨J,r,hj,hr,hr',he⟩ := hp.split
  have hu := (length_le hk hp.body).trans
    ((summand_of_eq (LH.body hk) hp.body hj hr he).bound hk)
  rw [diag hk,hv,mul_one] at hu
  exact hu.trans hr'

theorem LocalEstimate.four (hh : LocalEstimate K h e) (he : 0<e) (hp : SmallPart K P) :
    h P ≤ length K P+e*4 := by
  obtain ⟨J,r,hj,hr,hr',hs⟩ := hp.split
  exact (le_abs_self _).trans ((hh.bound P r hp.body hr
    (summand_of_eq (body hh.solid) hp.body hj hr hs)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr' he.le)))

theorem LocalEstimate.plus (hh : LocalEstimate K h e) (he : 0<e) (hp : SmallPart K P)
    (hq : SmallPart K Q) (ht : 0<t) :
    h P+t*h Q ≤ length K (P+t • Q)+e*(4+t*4) := by
  obtain ⟨J,r,hj,hr,hr',hs⟩ := hp.split
  obtain ⟨D,q,hd,hq',hq'',hu⟩ := hq.split
  have hs' : Summand K (P+t • Q) (r+t*q) := by
    refine ⟨J+t • D,hj.add (hd.smul _),?_⟩
    intro B hb
    rw [m_add (body hb) hp.body (hq.body.smul _),m_scale (body hb) hq.body ht.le,
      m_add (body hb) hj (hd.smul _),m_scale (body hb) hd ht.le]
    have hx₁ := m_add (body hb) hp.body hj
    have hx₂ := m_add (body hb) hq.body hd
    rw [hs,m_scale (body hb) (body hh.solid) hr] at hx₁
    rw [hu,m_scale (body hb) (body hh.solid) hq'] at hx₂
    linarith only [hx₁,congrArg (fun x => t*x) hx₂]
  have hh' := hh.bound _ _ (hp.body.add (hq.body.smul _)) (by positivity) hs'
  rw [hh.sum _ _ hp.body (hq.body.smul _),hh.scale _ hq.body _ ht.le] at hh'
  exact ((le_abs_self _).trans hh').trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hr' (mul_le_mul_of_nonneg_left hq'' ht.le)) he.le))

end Planar.LX
