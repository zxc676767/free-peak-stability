import XSBase
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XS
open Dimension ND Ref BP BL PR LB
variable {s u γ m a b d r t y c p D η τ C : ℝ} {f g : E → ℝ} {x z : E}
  {A : Set KG.E} {S : KG.Profile A} {K X : Set E} {U V₁ : ℝ → ℝ}

open HG
variable {l h k R B I J : ℝ}

theorem vol (hV : volume.real X=V₀ u) (ht : 0<t) :
    volume.real (shell X 0 t)=V₀ u*t^2 := by rw [shell_vol _ _ ht.le,hV,mul_comm]

theorem root_error (hX : Solid X) (hV : volume.real X=V₀ u) (hu : 0<u) (hK : Solid K) (hl : 0<l) (ht : l≤t) (hr : 0<r)
    (he : delta (shell X 0 t) (shell K z r) ≤ d) :
    |t-scale u K*r| ≤ d/(V₀ u*l) := by
  have hp := vol_pos hu
  have hs : scale u K ^ 2 = volume.real K / V₀ u :=
    Real.sq_sqrt (div_pos hK.pos hp).le
  have hv := (volume_delta (shell_compact hX 0 t) (shell_compact hK z r)).trans he
  rw [vol hV (hl.trans_le ht),shell_vol K z hr.le] at hv
  have h : l ≤ t+scale u K*r := ht.trans (le_add_of_nonneg_right
    (mul_nonneg (Real.sqrt_nonneg _) hr.le))
  rw [le_div_iff₀ (mul_pos hp hl),mul_comm (V₀ u),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg _)) hp.le).trans
  rw [← abs_of_pos (hl.trans_le h),← abs_mul,← abs_of_pos hp,← abs_mul,
    mul_comm (t-scale u K*r),← sq_sub_sq,mul_pow,hs]
  rw [show (t^2-volume.real K/V₀ u*r^2)*V₀ u=V₀ u*t^2-r^2*volume.real K by field_simp;ring]
  exact hv

structure PairRead (X : Set E) (s u d p D : ℝ) (K : Set E) (z : E) (I B : ℝ) : Prop where
  lo : T s 1 ≤ I
  hi : B ≤ T s 4
  apart : sep s ≤ B-I
  pos : 0<p*(d+I)
  first : delta (shell X 0 I) (shell K z (p*(d+I))) ≤ D
  second : delta (shell X 0 B) (shell K z (p*(d+B))) ≤ D

theorem PairRead.solve_fit (h : PairRead X s u d p D K z I B) (hX : Solid X) (hV : volume.real X=V₀ u) (hu : 0<u) (hp : 0<p)
    (hK : PR.Solid K) (hr : 2*radius_err s u D/sep s ≤ 1/2)
    (hr' : shiftC s u*D≤1) :
    |d| ≤ shiftC s u*D ∧ gapC s ≤ 1-p*(d+I)/(p*(d+B)) := by
  have hl := T_pos s one_pos
  have hab : I ≤ B := by linarith only [h.apart,sep_pos s]
  have ht := h.pos.trans_le (mul_le_mul_of_nonneg_left (add_le_add le_rfl hab) hp.le)
  have ha := root_error hX hV hu hK hl h.lo h.pos h.first
  have hb := root_error hX hV hu hK hl (h.lo.trans hab) ht h.second
  rw [← mul_assoc] at ha hb
  have he := solve (sep_pos s) (hl.trans_le h.lo) h.apart h.hi ha hb hr
    (by convert hr' using 1; unfold shiftC;ring)
  rw [mul_div_mul_left _ _ hp.ne']
  refine ⟨he.1.trans_eq ?_,he.2⟩
  unfold shiftC
  ring

theorem adjust_slice (hX : Solid X) (hz : 0∈X) (_hu : 0<u) (ha : 0<I) (hb : 0<B) (hr : 0<r) (w : E) :
    delta (shell X 0 I) (shell (shell X 0 I) w 1) ≤
      2*delta (shell X 0 I) (shell (shell X 0 B) w r) := by
  have he : shell (shell X 0 B) w r = shell (shell X 0 I) w (r*B/I) := by
    
    simp only [shell,image_image,zero_add,smul_smul,div_mul_cancel₀ _ ha.ne']
  rw [he]
  have hz₁ : (0:E) ∈ shell X 0 I := ⟨0,hz,by simp⟩
  exact correction (shell_solid hX ha) (hz₁) w (by positivity)

theorem PairRead.center (h : PairRead X s u d p D K z I B) (hX : Solid X) (hz : 0∈X) (hu : 0<u) (hp : 0<p) (hK : Solid K) :
    delta (shell X 0 I) (shell (shell X 0 I)
      ((1-p*(d+I)/(p*(d+B))) • z) 1) ≤ 4*D := by
  have hab : I ≤ B := by linarith only [h.apart,sep_pos s]
  have ht := mul_le_mul_of_nonneg_left (add_le_add (le_refl d) hab) hp.le
  have hc := contraction (shell_compact hX 0 I) (shell_compact hX 0 B) hK z h.pos ht
  have hs : (1-p*(d+I)/(p*(d+B))) • z =
      z - (p*(d+I)/(p*(d+B))) • z := by rw [sub_smul,one_smul]
  rw [hs]
  have ha := (T_pos s one_pos).trans_le h.lo
  refine (adjust_slice hX hz hu ha (ha.trans_le hab) (div_pos h.pos (h.pos.trans_le ht)) _).trans ?_
  linarith only [hc,h.first,h.second]



theorem PairRead.vertex (hV : volume.real X=V₀ u) (h : PairRead X s u d p D K z I B) (hX : Solid X) (hz : 0∈X) (hu : 0<u) (hp : 0<p) (hK : Solid K)
    (hs : D≤Vmin u s/8) (hR : 0<R)
    (hb : shell X 0 (T s 4) ⊆ Metric.closedBall (0:E) R)
    (ht : gapC s ≤ 1-p*(d+I)/(p*(d+B))) :
    ‖z‖ ≤ vertexC s u R*D := by
  have ha := (T_pos s one_pos).trans_le h.lo
  have hi : shell X 0 I ⊆ shell X 0 (T s 4) := by
    have hA : I ≤ T s 4 := by linarith only [h.hi,h.apart,sep_pos s]
    rintro _ ⟨q,hq,rfl⟩
    have hd := T_pos s (by norm_num : (0:ℝ)<4)
    have he : 0≤I/T s 4 := div_nonneg ha.le hd.le
    have hf : I/T s 4 ≤ 1 := (div_le_one hd).mpr hA
    refine ⟨_,hX.convex hq hz he (sub_nonneg.mpr hf) (by ring),?_⟩
    simp only [smul_zero,add_zero,smul_smul,mul_div_cancel₀ _ hd.ne']
  have hm : Vmin u s ≤ volume.real (shell X 0 I) := by
    rw [vol hV ha]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (T_pos s one_pos).le h.lo 2)
      (vol_pos hu).le
  have hc := h.center hX hz hu hp hK
  have hh := translation (shell_solid hX ha) hR (hi.trans hb) (hc.trans (by linarith only [hm,hs]))
  have ht' := (gap_pos s).le.trans ht
  rw [norm_smul,Real.norm_of_nonneg ht'] at hh
  have hw := mul_le_mul (mul_le_mul_of_nonneg_right ht (norm_nonneg z)) hm (Vmin_pos hu s).le
    (mul_nonneg ht' (norm_nonneg z))
  rw [vertexC,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (gap_pos s) (Vmin_pos hu s))]
  linarith only [hw,hh,mul_le_mul_of_nonneg_left hc hR.le]


end Planar.XS
