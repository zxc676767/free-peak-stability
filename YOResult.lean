import YOConvex
import YOScalar
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YO
open Dimension ND NP NJ OP OQ BL HG QC YH
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {s b c : ℝ} {x : Space n}

open YJ

theorem uniqueness (h : Motion K S H d F) (hs : 0<1+(n:ℝ)*s)
    {e : ℝ} {y : Space n} (h₁ : fitScore s K F b x = joint s K F)
    (h₂ : fitScore s K F e y = joint s K F) :
    b=e ∧ QC.cost K F b x=QC.cost K F e y := by
  obtain ⟨c,hc,hx,hy⟩ := common h hs h₁ h₂
  obtain ⟨hp,hq⟩ := equal_masses h.pos hs (P:=posMass K F b x) (Q:=negMass K F b x)
    (P':=posMass K F e y) (Q':=negMass K F e y)
    (plus_nn _ _) (minus_nn _ _) (plus_nn _ _) (minus_nn _ _) hc hx hy (h₁.trans h₂.symm)
  have ht := diff_mass h b x
  rw [hp,hq,diff_mass h] at ht
  have hn : 0<(n:ℝ) := Nat.cast_pos.mpr h.pos
  exact ⟨mul_left_cancel₀ (mul_pos h.body.pos hn).ne' (by linarith only [ht]),
    by rw [←sum_mass h,←sum_mass h,hp,hq]⟩

theorem all_minimizers (h : Motion K S H d F) (hs : 0<1+(n:ℝ)*s)
    (h₁ : fitScore s K F b x = joint s K F) (e : ℝ) (y : Space n) :
    fitScore s K F e y = joint s K F ↔ b=e ∧ QC.cost K F b x=QC.cost K F e y := by
  refine ⟨uniqueness h hs h₁,?_⟩
  rintro ⟨rfl,he⟩
  rw [←h₁]
  simp only [fitScore,(masses h _ _).1,(masses h _ _).2,he]

theorem intercept [Nontrivial (Space n)] (h : Motion K S H d F) (hs : 0<1+(n:ℝ)*s) :
    ∃! b, ∃ x, fitScore s K F b x = joint s K F := by
  obtain ⟨b,x,hx⟩ := attained h hs
  exact ⟨b,⟨x,hx⟩,fun _ ⟨_,hy⟩ => (uniqueness h hs hy hx).1⟩
end Planar.YO
