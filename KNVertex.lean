import KNGood
import KNTranslate

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KN
open Dimension ND Ref BP BL HG
variable {x y z w : JW.E} {s t p u v c d r A B C D R τ : ℝ}
  {f g : JW.E → ℝ} {K L : Set JW.E}

theorem bound_body : ∃ R>0, ∀ t∈Ioo (1:ℝ) 2, JW.slice 0 t ⊆ Metric.closedBall (0:JW.E) R := by
  obtain ⟨R,hR⟩ := (body_compact 0 2).isBounded.subset_closedBall 0
  refine ⟨max 1 R,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro t ht
  have hp := zero_lt_one.trans ht.1
  have hi : JW.slice 0 t ⊆ JW.slice 0 2 := by
    rw [body_shell hp,body_shell (by norm_num : (0:ℝ)<2)]
    exact shell_mono (body_solid one_pos) (JW.zero_mem le_rfl zero_le_one) hp ht.2.le
  exact hi.trans (hR.trans (Metric.closedBall_subset_closedBall (le_max_right _ _)))

theorem adjust_slice (hu : 0<u) (hv : 0<v) (hr : 0<r) (w : JW.E) :
    delta (JW.slice 0 u) (shell (JW.slice 0 u) w 1) ≤
      2*delta (JW.slice 0 u) (shell (JW.slice 0 v) w r) := by
  have he : shell (JW.slice 0 v) w r = shell (JW.slice 0 u) w (r*v/u) := by
    rw [body_shell hv,body_shell hu]
    simp only [shell,image_image,zero_add,smul_smul,div_mul_cancel₀ _ hu.ne']
  rw [he]
  exact correction (body_solid hu) (JW.zero_mem le_rfl hu.le) w (by positivity)

theorem Two.center (h : Two C c g K z u v) (hK : PR.Solid K) :
    delta (JW.slice 0 u) (shell (JW.slice 0 u)
      ((1-(shift c g+u)/(shift c g+v)) • z) 1) ≤ 4*(budget C*c) := by
  have ht : shift c g+u≤shift c g+v := by linarith only [h.lo.2,h.hi.1]
  have hc := contraction (body_compact 0 u) (body_compact 0 v) hK z h.pos ht
  have hs : (1-(shift c g+u)/(shift c g+v)) • z =
      z - ((shift c g+u)/(shift c g+v)) • z := by rw [sub_smul,one_smul]
  rw [hs]
  refine (adjust_slice (zero_lt_one.trans h.lo.1) (show 0<v by linarith only [h.hi.1])
    (div_pos h.pos (h.pos.trans_le ht)) _).trans ?_
  linarith only [hc,h.first,h.second]

theorem Two.vertex (h : Two C c g K z u v) (hK : PR.Solid K)
    (hs : budget C*c≤V₀/32) (hR : 0<R)
    (hb : JW.slice 0 u ⊆ Metric.closedBall (0:JW.E) R)
    (ht : 1/8≤1-(shift c g+u)/(shift c g+v)) :
    ‖z‖ ≤ (128*R*budget C/V₀)*c := by
  have hp := zero_lt_one.trans h.lo.1
  have hm : V₀ ≤ volume.real (JW.slice 0 u) := by
    rw [body_vol hp]
    exact le_mul_of_one_le_right Vpos.le (one_le_pow₀ h.lo.1.le)
  have hc := h.center hK
  have hh := translation (body_solid hp) hR hb (hc.trans (by linarith only [hm,hs,Vpos]))
  rw [norm_smul,Real.norm_of_nonneg (le_trans (by norm_num) ht)] at hh
  have hi := mul_le_mul (mul_le_mul_of_nonneg_right ht (norm_nonneg z)) hm Vpos.le
    (mul_nonneg (le_trans (by norm_num) ht) (norm_nonneg z))
  rw [div_mul_eq_mul_div,le_div_iff₀ Vpos]
  linarith only [hi,hh,mul_le_mul_of_nonneg_left hc hR.le]

end Planar.KN
