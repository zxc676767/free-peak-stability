import KLSharp
import JSMid
import JSBudget

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LA
open Dimension ND BP Ref CX JS JGTV
variable {s u v a b x y t l r c d e : ℝ} {z : Space 2} {f : Space 2 → ℝ}

def defect (A B : Set (Space 2)) :=
  2*KL.Plane.mixed A B-volume.real A-volume.real B

def w (s c x : ℝ) := (T s x+c)⁻¹

theorem w_strict (hc : 0≤c) (hx : 0<x) (hy : x<y) : w s c y < w s c x :=
  inv_strictAnti₀ (add_pos_of_pos_of_nonneg (T_pos s hx) hc)
    (add_lt_add_right (T_strict s hy) c)

theorem interpolate (hf : Law s f) (hk : 0<slopeF s u v f)
    (hc : 0≤offsetF s u v f) (z : Space 2)
    (hx : 0<x) (ht : x<t) (hy : t<y) :
    let B := H s u v f z
    let W := w s (offsetF s u v f)
    ∃ r ∈ Ioo (0:ℝ) 1, W t=r*W x+(1-r)*W y ∧
      r*volume.real (B x)+(1-r)*volume.real (B y)
        +r*(1-r)*defect (B x) (B y) ≤ volume.real (B t) := by
  intro B W
  let c := offsetF s u v f
  let a := (T s y-T s t)/(T s y-T s x)
  have h₁ := T_strict s ht
  have h₂ := T_strict s hy
  have h₃ := h₁.trans h₂
  have ha : 0<a := div_pos (sub_pos.mpr h₂) (sub_pos.mpr h₃)
  have hb : a<1 := (div_lt_one (sub_pos.mpr h₃)).mpr (by linarith)
  have he : a*T s x+(1-a)*T s y=T s t := by
    unfold a
    field_simp [(sub_pos.mpr h₃).ne']
    ring
  let r := a*(T s x+c)/(T s t+c)
  have hp (m) (hm : 0<m) : 0<T s m+c :=
    add_pos_of_pos_of_nonneg (T_pos s hm) hc
  have hr : 0<r := div_pos (mul_pos ha (hp _ hx)) (hp _ (hx.trans ht))
  have hq : 1-r=(1-a)*(T s y+c)/(T s t+c) := by
    rw [eq_div_iff (hp _ (hx.trans ht)).ne',sub_mul,div_mul_cancel₀ _ (hp _ (hx.trans ht)).ne']
    linarith only [he]
  have hr' : r<1 := sub_pos.mp (hq.symm ▸
    div_pos (mul_pos (sub_pos.mpr hb) (hp _ (hx.trans (ht.trans hy)))) (hp _ (hx.trans ht)))
  refine ⟨r,⟨hr,hr'⟩,?_,?_⟩
  · rw [hq]
    change (T s t+c)⁻¹=r*(T s x+c)⁻¹+_*(T s y+c)⁻¹
    unfold r
    field_simp [(hp _ hx).ne',(hp _ (hx.trans ht)).ne',(hp _ (hx.trans (ht.trans hy))).ne']
    ring
  have hS (m) (hm : 0<m) : PR.Solid (B m) :=
    HG.body_solid hf (scale_pos hf hk) hc z (MT.T_mem s hm)
  have hsub : r • B x + (1-r) • B y ⊆ B t := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
    exact HG.body_mix hf hc (JGTV.scale s u v f) z (MT.T_mem s hx)
      (MT.T_mem s (hx.trans (ht.trans hy))) (MT.T_mem s (hx.trans ht)) ha.le hb.le he p hp q hq
  refine le_trans ?_ (measureReal_mono hsub (hS t (hx.trans ht)).compact.measure_lt_top.ne)
  rw [KL.Plane.polynomial (hS _ hx) (hS _ (hx.trans (ht.trans hy))) hr.le
    (sub_nonneg.mpr hr'.le),defect]
  exact le_of_eq (by ring)

end Planar.LA
