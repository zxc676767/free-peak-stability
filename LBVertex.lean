import LBTwo

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

open scoped Pointwise
open HG
variable {x : E} {C A U R p : ℝ} {K L : Set E}

theorem adjust_slice (hu : 0<u) (ha : 0<A) (hb : 0<B) (hr : 0<r) (w : E) :
    delta (slice u 0 A) (shell (slice u 0 A) w 1) ≤
      2*delta (slice u 0 A) (shell (slice u 0 B) w r) := by
  have he : shell (slice u 0 B) w r = shell (slice u 0 A) w (r*B/A) := by
    rw [body_shell u hb,body_shell u ha]
    simp only [shell,image_image,zero_add,smul_smul,div_mul_cancel₀ _ ha.ne']
  rw [he]
  exact correction (body_solid hu ha) (zero_mem u le_rfl ha.le) w (by positivity)

theorem Two.center (h : Two s u d p D K z A B) (hu : 0<u) (hp : 0<p) (hK : Solid K) :
    delta (slice u 0 A) (shell (slice u 0 A)
      ((1-p*(d+A)/(p*(d+B))) • z) 1) ≤ 4*D := by
  have hab : A ≤ B := by linarith only [h.apart,sep_pos s]
  have ht := mul_le_mul_of_nonneg_left (add_le_add (le_refl d) hab) hp.le
  have hc := contraction (compact u 0 A) (compact u 0 B) hK z h.pos ht
  have hs : (1-p*(d+A)/(p*(d+B))) • z =
      z - (p*(d+A)/(p*(d+B))) • z := by rw [sub_smul,one_smul]
  rw [hs]
  have ha := (T_pos s one_pos).trans_le h.lo
  refine (adjust_slice hu ha (ha.trans_le hab) (div_pos h.pos (h.pos.trans_le ht)) _).trans ?_
  linarith only [hc,h.first,h.second]

def vertexC (s u R : ℝ) := 16*R/(gapC s*Vmin u s)

theorem Two.vertex (h : Two s u d p D K z A B) (hu : 0<u) (hp : 0<p) (hK : Solid K)
    (hs : D≤Vmin u s/8) (hR : 0<R)
    (hb : slice u 0 (T s 4) ⊆ Metric.closedBall (0:E) R)
    (ht : gapC s ≤ 1-p*(d+A)/(p*(d+B))) :
    ‖z‖ ≤ vertexC s u R*D := by
  have ha := (T_pos s one_pos).trans_le h.lo
  have hi : slice u 0 A ⊆ slice u 0 (T s 4) := by
    rintro q ⟨h₁,h₂⟩
    have hA : A ≤ T s 4 := by linarith only [h.hi,h.apart,sep_pos s]
    exact ⟨⟨h₁.1,h₁.2.trans hA⟩,h₂.1,h₂.2.trans (by linarith only [hA])⟩
  have hm : Vmin u s ≤ volume.real (slice u 0 A) := by
    rw [body_vol hu ha]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (T_pos s one_pos).le h.lo 2)
      (vol_pos hu).le
  have hc := h.center hu hp hK
  have hh := translation (body_solid hu ha) hR (hi.trans hb) (hc.trans (by linarith only [hm,hs]))
  have ht' := (gap_pos s).le.trans ht
  rw [norm_smul,Real.norm_of_nonneg ht'] at hh
  have hw := mul_le_mul (mul_le_mul_of_nonneg_right ht (norm_nonneg z)) hm (Vmin_pos hu s).le
    (mul_nonneg ht' (norm_nonneg z))
  rw [vertexC,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (gap_pos s) (Vmin_pos hu s))]
  linarith only [hw,hh,mul_le_mul_of_nonneg_left hc hR.le]

end Planar.LB
