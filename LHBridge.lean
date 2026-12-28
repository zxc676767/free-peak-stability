import LHOrder
import LALimit

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}

open LA

def residual (A X Y P : Set (Space 2)) (r : ℝ) :=
  mixed A P-r*mixed X P-(1-r)*mixed Y P

def Above (A X Y : Set (Space 2)) (r : ℝ) : Prop :=
  ∀ P, Body P → 0 ≤ residual A X Y P r

theorem bridge (hf : Law s f) (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f)
    (z : Space 2) (hx : 0<x) (ht : x≤t) (hy : t≤y) :
    let W := LA.w s (offsetF s u v f)
    let D := H s u v f z
    ∃ r ∈ Icc (0:ℝ) 1, W t=r*W x+(1-r)*W y ∧ Above (D t) (D x) (D y) r := by
  intro W D
  rcases ht.eq_or_lt with rfl|ht
  · exact ⟨1,right_mem_Icc.mpr zero_le_one,by ring,fun _ _ => by simp [residual]⟩
  rcases hy.eq_or_lt with rfl|hy
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,by ring,fun _ _ => by simp [residual]⟩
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
  refine ⟨r,⟨hr.le,hr'.le⟩,?_,?_⟩
  · rw [hq]
    change (T s t+c)⁻¹=r*(T s x+c)⁻¹+_*(T s y+c)⁻¹
    unfold r
    field_simp [(hp _ hx).ne',(hp _ (hx.trans ht)).ne',(hp _ (hx.trans (ht.trans hy))).ne']
    ring
  have hS (m) (hm : 0<m) : Body (D m) :=
    body (HG.body_solid hf (scale_pos hf hk) hc z (MT.T_mem s hm))
  have hsub : r • D x + (1-r) • D y ⊆ D t := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
    exact HG.body_mix hf hc (JGTV.scale s u v f) z (MT.T_mem s hx)
      (MT.T_mem s (hx.trans (ht.trans hy))) (MT.T_mem s (hx.trans ht)) ha.le hb.le he p hp q hq
  intro P hP
  have hX := hS _ hx
  have hY := hS _ (hx.trans (ht.trans hy))
  have h := mono ((hX.smul _).add (hY.smul _)) (hS _ (hx.trans ht)) hP hsub
  rw [add (hX.smul _) (hY.smul _) hP,smul hX hP hr.le,smul hY hP (sub_nonneg.mpr hr'.le)] at h
  rw [residual]
  linarith only [h]

end Planar.LH
