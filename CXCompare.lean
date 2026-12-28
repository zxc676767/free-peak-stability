import CXCut
import CXSigned
import SLOrder
/-! From the two matched moments to centered tests on both probability spaces. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.CX
open Ref
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ}
variable {n : ℕ} {s c d : ℝ} {F : ℝ → ℝ}

def Strict (μ : Measure Ω) (X : Ω → ℝ) (ν : Measure Ω') (Y : Ω' → ℝ) :=
  ∀ φ : ℝ → ℝ, StrictConvexOn ℝ univ φ → Integrable (φ ∘ X) μ → Integrable (φ ∘ Y) ν →
    (∫ x, φ (X x) ∂μ) < ∫ y, φ (Y y) ∂ν

structure Calls (μ : Measure Ω) (X : Ω → ℝ) (ν : Measure Ω') (Y : Ω' → ℝ) (d : ℝ) : Prop where
  left : Integrable X μ
  right : Integrable Y ν
  equal : (∫ x, X x ∂μ) = ∫ y, Y y ∂ν
  le : ∀ u : ℝ, (∫ x, max (X x-u) 0 ∂μ) ≤ ∫ y, max (Y y-u) 0 ∂ν
  lt : 0 < d → ∃ u : ℝ, (∫ x, max (X x-u) 0 ∂μ) < ∫ y, max (Y y-u) 0 ∂ν

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Calls.change (h : Calls μ X ν Y d) {X' : Ω → ℝ} {Y' : Ω' → ℝ}
    (hx : X = X') (hy : Y = Y') : Calls μ X' ν Y' d := hx ▸ hy ▸ h

theorem Calls.center (h : Calls μ X ν Y d) (v : ℝ) :
    Calls μ (fun x => X x-v) ν (fun y => Y y-v) d := by
  refine ⟨h.left.sub (integrable_const _),h.right.sub (integrable_const _),?_,?_,?_⟩
  · rw [integral_sub h.left (integrable_const _),integral_sub h.right (integrable_const _),
        h.equal, integral_const,integral_const,measureReal_univ_eq_one,measureReal_univ_eq_one]
  · intro u
    simp_rw [sub_sub]
    exact h.le (v+u)
  · intro hd
    obtain ⟨u,hu⟩ := h.lt hd
    refine ⟨u-v,?_⟩
    simp_rw [sub_sub, add_sub_cancel]
    exact hu

theorem Calls.weak (h : Calls μ X ν Y d) : Center.ConvexOrder μ X ν Y :=
  SL.convexOrder h.left h.right h.equal h.le

theorem Calls.strict (h : Calls μ X ν Y d) (hd : 0 < d) : Strict μ X ν Y :=
  fun _ => SL.strict h.left h.right h.equal h.le (h.lt hd)

theorem Match.calls (h : Match μ X ν Y F n s c) (hi : Integrable X μ) (hj : Integrable Y ν)
    (hd : 0 ≤ d) (he : (∫ x,X x ∂μ)+d = ∫ y,Y y ∂ν) :
    Calls μ (fun x => X x+d) ν Y d ∧
    Calls (μ.prod noise) (Z (fun x => X x+d)) (ν.prod noise) (Z Y) d := by
  have ha : Integrable (fun x => X x+d) μ := hi.add (integrable_const _)
  have hm : Measurable (fun x => X x+d) := h.xm.add measurable_const
  have hg := (shifted_mean hi d).trans he
  have hf := h.costs hi hj hd he
  have ht := call_diff hm h.ym ha hj
  refine ⟨⟨ha,hj,hg,fun u => sub_nonneg.mp ?_,fun hp => ⟨d, sub_pos.mp ?_⟩⟩,
    ⟨Z_int ha,Z_int hj,?_,fun u => sub_nonneg.mp ?_,fun hp => ⟨d,sub_pos.mp ?_⟩⟩⟩
  · rw [← (ht u).1]; exact (hf.1 u).1
  · rw [← (ht d).1]; exact (hf.2 hp).1
  · rw [Z_mean ha,Z_mean hj,hg]
  · rw [← (ht u).2]; exact (hf.1 u).2
  · rw [← (ht d).2]; exact (hf.2 hp).2

theorem Match.center (h : Match μ X ν Y F n s c) (hi : Integrable X μ) (hj : Integrable Y ν) :
    let m := ∫ x, X x ∂μ
    let r := ∫ y, Y y ∂ν
    let d := r-m
    Calls μ (fun x => X x-m) ν (fun y => Y y-r) d ∧
      Calls (μ.prod noise) (fun z => Z X z-(m+1))
        (ν.prod noise) (fun z => Z Y z-(r+1)) d := by
  let m := ∫ x, X x ∂μ
  let r := ∫ y, Y y ∂ν
  obtain ⟨ha,hb⟩ := h.calls hi hj (sub_nonneg.mpr (h.mean hi hj)) (by ring)
  constructor
  · exact (ha.center r).change (by ext x; dsimp only [m,r]; ring) rfl
  · exact (hb.center (r+1)).change (by ext x; dsimp only [Z,m,r]; ring) rfl

end Planar.CX
