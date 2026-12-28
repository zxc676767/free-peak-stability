import LKTransfer

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LK
open Dimension ND BP Ref

open JS JGTV
variable {n : ℕ} {s u v a b t C D ε : ℝ} {f : Space n → ℝ}
  {Q : Set (Space n) → Set (Space n) → Prop}

/-- Normalize each level directly by its spatial volume. No secant or
choice of gauge enters this definition. -/
def unitLevel (f : Space n → ℝ) (t : ℝ) : Set (Space n) :=
  {x | (volume.real (level f t))^(1/(n:ℝ)) • x ∈ level f t}

def AtRoots (s : ℝ) (Q : Set (Space n) → Set (Space n) → Prop) (f : Space n → ℝ) : Prop :=
  ∃ u v, JS.Roots n s u v ∧ Q (unitLevel f u) (unitLevel f v)

theorem roots_unique (h : Roots n s u v) (h' : Roots n s a b) : u=a ∧ v=b := by
  have hs := h.sum.trans h'.sum.symm
  have hp := h.prod.trans h'.prod.symm
  have hh : (u-a)*(u-b)=0 := by
    linarith only [hp,congrArg (fun r => u*r) hs]
  rcases mul_eq_zero.mp hh with e|e
  · exact ⟨sub_eq_zero.mp e,by linarith only [hs,e]⟩
  exfalso
  linarith only [hs,e,h.hi,h'.hi]

theorem AtRoots.apply (hh : AtRoots s Q f) (h : Roots n s u v) :
    Q (unitLevel f u) (unitLevel f v) := by
  obtain ⟨a,b,h',ha⟩ := hh
  obtain ⟨rfl,rfl⟩ := roots_unique h h'
  exact ha

theorem body_eq (hn : 0<n) (hf : Law s f) (ht : 0<t) (hk : 0<slopeF s u v f)
    (hc : 0≤offsetF s u v f) (he : volume.real (H s u v f 0 t)=1) :
    H s u v f 0 t = unitLevel f t := by
  have hp := scale_pos hf hk
  have hr := mul_pos hp (add_pos_of_pos_of_nonneg (T_pos s ht) hc)
  have hs : BL.shell (H s u v f 0 t) 0 (scale s u v f*(T s t+offsetF s u v f)) =
      level f t := (HG.shell_body f hp hc 0 (MT.T_mem _ ht)).trans (K_T s f t)
  have hv := BL.shell_vol (H s u v f 0 t) 0 hr.le
  rw [hs,he,mul_one] at hv
  ext x
  rw [unitLevel,mem_setOf_eq,hv,one_div,Real.pow_rpow_inv_natCast hr.le hn.ne',
    H,HG.body,mem_setOf_eq,K_T,zero_add]

theorem AtRoots.secant (hh : AtRoots s Q f) (h : Roots n s u v)
    (hn : 0<n) (hf : Law s f) (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f) :
    Q (H s u v f 0 u) (H s u v f 0 v) := by
  obtain ⟨hu,hv⟩ := H_unit hf hn h.lo h.hi hk 0
  rw [body_eq hn hf h.lo hk hc hu,body_eq hn hf (h.lo.trans h.hi) hk hc hv]
  exact hh.apply h

end Planar.LK
