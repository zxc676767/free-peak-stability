import ODBridge
import ODSpatial
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

def factor (s u v : ℝ) (f : Space 2 → ℝ) (y : ℝ) :=
  JGTV.scale s u v f*(T s y+offsetF s u v f)

def weight (s u v c y : ℝ) := (1-frac s u v y)*(T s u+c)/(T s y+c)

theorem root (hf : Law s f₀) (h : Roots 2 s u v) (hk : 0<slopeF s u v f₀)
    (hc : 0≤offsetF s u v f₀) (o : Space 2) (hy : y=u ∨ y=v) :
    LU.normalized f₀ y e o=resized (level f₀ y) e o (factor s u v f₀ y) := by
  obtain ⟨h₁,h₂⟩ := H_unit hf (by decide) h.lo h.hi hk 0
  have h₀ : 0<y ∧ volume.real (H s u v f₀ 0 y)=1 := by
    rcases hy with rfl|rfl
    · exact ⟨h.lo,h₁⟩
    exact ⟨h.lo.trans h.hi,h₂⟩
  rw [LU.normalized,← LK.body_eq (by decide) hf h₀.1 hk hc h₀.2]
  simp only [H,HG.body,resized,factor,BP.K_T,zero_add]

def positioned (s u v : ℝ) (f : Space 2 → ℝ) (e : planeMap) (o b z : Space 2) (y : ℝ) :=
  let r := weight s u v (offsetF s u v f) y
  move (z+(2*r-1) • b) (resized (family s u v (level f u) (level f v) y)
    e o (factor s u v f y))

theorem exact_level (hf : Law s f₀) (h : Roots 2 s u v) (hk : 0<slopeF s u v f₀)
    (hc : 0≤offsetF s u v f₀) (o b z : Space 2) (hy : 0<y) :
    actual (LU.normalized f₀ u e o) (LU.normalized f₀ v e o) b z
      (weight s u v (offsetF s u v f₀) y)=positioned s u v f₀ e o b z y := by
  have ha (t) (ht : 0<t) := add_pos_of_pos_of_nonneg (T_pos s ht) hc
  have hp (t) (ht : 0<t) : 0<factor s u v f₀ t := mul_pos (scale_pos hf hk) (ha t ht)
  have hd := sub_pos.mpr (T_strict s h.hi)
  rw [root hf h hk hc o (Or.inl rfl),root hf h hk hc o (Or.inr rfl)]
  simp only [positioned,family,if_pos hy]
  apply bridge (PR.level_solid hf h.lo) (PR.level_solid hf (h.lo.trans h.hi))
    (PR.nested hf h.hi.le) (hp _ h.lo) (hp _ (h.lo.trans h.hi)) (hp _ hy)
  · unfold weight factor
    field_simp [(ha y hy).ne']
    ring
  unfold weight factor frac
  field_simp [(ha y hy).ne',hd.ne']
  ring

end Planar.OD
