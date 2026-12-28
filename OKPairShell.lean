import OKPairArea


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {X Y Z R D H P Q A B L : ℝ}
variable {w : ℝ}

theorem seg_solid (hu : 0<u) (hg : 0≤γ) (hb : b≤0) (hd : 0≤d) (he : 0≤e)
    (hw : 0<1+γ*(b-e)) : Solid (segment u 1 γ b d e) := by
  rw [seg_repr]
  apply shifted_dist
  exact (tr_solid hu hg hw (show b-e≤d+(u-1)*e by linarith only [hb,hd,mul_nonneg hu.le he])).1

theorem seg_shell (u b d e : ℝ) (hp : 0<t+γ*(a+w)) :
    shell (segment u 1 γ b d e) (-NK.vec (γ*w)) (t+γ*(a+w)) =
    segment u t γ (a+b*(t+γ*(a+w))) (a+u*w+d*(t+γ*(a+w))) (-w+e*(t+γ*(a+w))) := by
  ext x
  constructor
  · rintro ⟨x,⟨⟨h₁,h₂⟩,h₃,h₄⟩,rfl⟩
    simp only [segment,mem_setOf_eq,PiLp.add_apply,PiLp.neg_apply,NK.vec0,NK.vec1,
      PiLp.smul_apply,smul_eq_mul,neg_zero,zero_add]
    exact ⟨⟨by linarith only [mul_le_mul_of_nonneg_left h₁ hp.le],
      by linarith only [mul_le_mul_of_nonneg_left h₂ hp.le]⟩,mul_nonneg hp.le h₃,
      by linarith only [mul_le_mul_of_nonneg_left h₄ hp.le]⟩
  rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  refine ⟨(t+γ*(a+w))⁻¹ • (NK.vec (γ*w)+x),?_,by
    dsimp only;rw [smul_inv_smul₀ hp.ne',neg_add_cancel_left]⟩
  simp only [segment,mem_setOf_eq,mem_Icc,PiLp.add_apply,NK.vec0,NK.vec1,PiLp.smul_apply,
    smul_eq_mul,zero_add]
  refine ⟨⟨?_,?_⟩,mul_nonneg (inv_pos.mpr hp).le h₃,?_⟩
  · rw [le_inv_mul_iff₀ hp];linarith only [h₁]
  · rw [inv_mul_le_iff₀ hp];linarith only [h₂]
  rw [mul_left_comm (u-1),← sub_le_iff_le_add,← mul_sub,inv_mul_le_iff₀ hp]
  linarith only [h₄]

def pk (b d e : ℝ) := 1+|b|+|d|+|e|
def PC (u b d e : ℝ) := (u+2)*pk b d e + 4*(|(u-1)/2|+1)*(pk b d e)^2
def pq (u γ a w b d e t : ℝ) := γ*t*(1-lin u (a+b*t) (a+u*w+d*t)+(-w+e*t))
def pcost (u a w b d e t : ℝ) := u*|a+b*t| + |1-(a+u*w+d*t)| + |-w+e*t|

theorem seg_slope (ha : |a|≤1) (hp : w∈Icc (0:ℝ) 1) (hγ : γ∈Icc (0:ℝ) 1)
    (ht : 0≤t) (hb : |b|+1≤k) :
    |a+b*(t+γ*w)|≤k*(t+1) ∧ |a+b*(t+γ*w)-(a+b*t)| ≤ γ*k := by
  have ha' := hp.1
  have hγ' := hγ.1
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤t+γ*w)]
    have hga := mul_le_one₀ hγ.2 ha' hp.2
    linarith only [mul_le_mul_of_nonneg_left hga (abs_nonneg b),ha,
      mul_le_mul_of_nonneg_right hb (show 0≤t+1 by positivity),ht]
  rw [show a+b*(t+γ*w)-(a+b*t)=γ*(b*w) by ring,abs_mul,abs_mul,
    abs_of_nonneg hγ',abs_of_nonneg ha']
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) hp.2).trans
    (by linarith only [hb])) hγ'

theorem seg_bound (hu : 1≤u) (hγ : γ∈Icc (0:ℝ) 1) (ht : 0<t)
    (ha : 0≤a) (hw : 0≤w) (hz : a+u*w≤1)
    (hb : b≤0) (hd : 0≤d) (he : 0≤e) (hl : 0<1+γ*(b-e)) (hr₀ : 0≤a+b*γ*(a+w)) :
    bal (pq u γ a w b d e t) (LB.slice u γ t)
      (shell (segment u 1 γ b d e) (-NK.vec (γ*w)) (t+γ*(a+w))) ≤
      γ*t/2*pcost u a w b d e t + γ^2*PC u b d e*(t+1)^2 := by
  have hg := hγ.1
  have hu' := zero_lt_one.trans_le hu
  have hp : 0<t+γ*(a+w) := by positivity
  have hx : a+w∈Icc (0:ℝ) 1 := ⟨by positivity,by linarith only [hz,mul_le_mul_of_nonneg_right hu hw]⟩
  have hy : 0≤a+u*w := by positivity
  have h₁ : |b|+1≤pk b d e := by unfold pk;linarith only [abs_nonneg d,abs_nonneg e]
  have h₂ : |d|+1≤pk b d e := by unfold pk;linarith only [abs_nonneg b,abs_nonneg e]
  have h₃ : |e|+1≤pk b d e := by unfold pk;linarith only [abs_nonneg b,abs_nonneg d]
  have hk : 1≤pk b d e := by linarith only [h₁,abs_nonneg b]
  have hk' : 1≤pk b d e*(t+1) := one_le_mul_of_one_le_of_one_le hk (by linarith only [ht])
  obtain ⟨hB,hB'⟩ := seg_slope (a:=a) (by rw [abs_of_nonneg ha];linarith only [hx.2,hw]) hx hγ ht.le h₁
  obtain ⟨hD,hD'⟩ := seg_slope (a:=a+u*w) (by rwa [abs_of_nonneg hy]) hx hγ ht.le h₂
  obtain ⟨hE,hE'⟩ := seg_slope (a:=-w) (by rw [abs_neg,abs_of_nonneg hw];linarith only [hx.2,ha]) hx hγ ht.le h₃
  have hr : 0≤t+γ*(a+b*(t+γ*(a+w))) := by
    have hh' : 0<1+γ*b := by linarith only [hl,mul_nonneg hg he]
    linarith only [mul_pos ht hh',mul_nonneg hg hr₀]
  have hl' : 0≤t+γ*(a+b*(t+γ*(a+w))-(-w+e*(t+γ*(a+w)))) := by linarith only [mul_pos hp hl]
  have hd' := mul_nonneg hd hp.le
  have hb' := mul_nonpos_of_nonpos_of_nonneg hb hp.le
  have he' := mul_nonneg (mul_nonneg hu'.le he) hp.le
  have hx' : a+b*(t+γ*(a+w))≤a+u*w+d*(t+γ*(a+w)) := by linarith only [hd',hb',mul_nonneg hu'.le hw]
  have hy' : a+b*(t+γ*(a+w))≤a+u*w+d*(t+γ*(a+w))+u*(-w+e*(t+γ*(a+w))) := by
    linarith only [hd',hb',he']
  have hA := bal_bound hu' hg ht.le hr hx' hk' hB hD hB' hD'
  have hC := seg_cost hu' hg ht.le hr hl' hy' hx' hE hD hE'
  rw [seg_shell _ _ _ _ hp,← tr_zero,pq,mul_add (γ*t)]
  refine (bal_triangle (T:=tr u t γ (a+b*(t+γ*(a+w))) (a+u*w+d*(t+γ*(a+w))))
    (LB.compact ..) (LB.compact ..) (seg_comp ..) _ _).trans ((add_le_add hA hC).trans ?_)
  have ht' : t≤(t+1)^2 := by nlinarith only [sq_nonneg t,ht]
  have h₃ : 0≤γ^2*(u+2)*pk b d e := by have := hk.trans' zero_le_one;positivity
  unfold PC pcost
  linarith only [mul_le_mul_of_nonneg_left ht' h₃]

end Planar.OK
