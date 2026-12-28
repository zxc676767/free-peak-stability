import BPBase
import BLCost

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ}

/-- Convex order and the exact condition for equality of each finite strictly convex test. -/
structure Sharp (μ : Measure Ω) (X : Ω → ℝ) (ν : Measure Ω') (Y : Ω' → ℝ)
    (P : Prop) : Prop where
  weak : Center.ConvexOrder μ X ν Y
  equal : ∀ φ : ℝ → ℝ, StrictConvexOn ℝ univ φ → Integrable (φ ∘ X) μ → Integrable (φ ∘ Y) ν →
    (((∫ x, φ (X x) ∂μ) = ∫ y, φ (Y y) ∂ν) ↔ P)

theorem sharp_of_calls {P : Prop} (hi : Integrable X μ) (hj : Integrable Y ν)
    (he : (∫ x,X x ∂μ) = ∫ y,Y y ∂ν)
    (hw : ∀ u : ℝ, 0 ≤ (∫ y,max (Y y-u) 0 ∂ν) - ∫ x,max (X x-u) 0 ∂μ)
    (hp : P → ∀ u : ℝ, (∫ y,max (Y y-u) 0 ∂ν) - (∫ x,max (X x-u) 0 ∂μ) = 0)
    (hl : ¬P → 0 < (∫ y,max (Y y-a) 0 ∂ν) - ∫ x,max (X x-a) 0 ∂μ) :
    Sharp μ X ν Y P := by
  have hc (u) := sub_nonneg.mp (hw u)
  have h := SL.convexOrder hi hj he hc
  refine ⟨h,fun φ hφ h1 h2 => ⟨fun hh => ?_,fun hh => ?_⟩⟩
  · by_contra hn
    exact (SL.strict hi hj he hc ⟨a,sub_pos.mp (hl hn)⟩ hφ h1 h2).ne hh
  · have hr := SL.convexOrder hj hi he.symm (fun u => (sub_eq_zero.mp (hp hh u)).le)
    exact le_antisymm (h φ hφ.convexOn h1 h2) (hr φ hφ.convexOn h2 h1)

/-- Removal of exponential noise, allowing any a.e. version of the signed density. -/
theorem remove_noise (hx : Measurable X) (hy : Measurable Y)
    (hi : Integrable X μ) (hj : Integrable Y ν) (he : (∫ x,X x ∂μ) = ∫ y,Y y ∂ν)
    (hd : D =ᵐ[volume] (fun t => p ν Y t - p μ X t)) (h : Pattern D a b) :
    Sharp μ X ν Y (D =ᵐ[volume] 0) ∧
      Sharp (μ.prod noise) (Z X) (ν.prod noise) (Z Y) (D =ᵐ[volume] 0) := by
  have hb := (balanced hx hy hi hj he).replace hd
  have h1 (u : ℝ) := (test_eq hd (cut u)).trans (call_diff hx hy hi hj u).1
  have h2 (u : ℝ) := (test_eq hd (fun t => max (t-u) 0)).trans (call_diff hx hy hi hj u).2
  constructor
  · apply sharp_of_calls (a:=a) hi hj he
    · intro u; rw [← h1]; exact hb.cut_nonneg h u
    · intro hz u; rw [← h1,test_eq hz (cut u)]; simp
    · intro hn; rw [← h1,cost_cut]; exact strict_cost hb h zero_le_one hn
  · apply sharp_of_calls (a:=a) (Z_int hi) (Z_int hj) (by rw [Z_mean hi,Z_mean hj,he])
    · intro u; rw [← h2]; exact hb.call_nonneg h u
    · intro hz u; rw [← h2,test_eq hz (fun t => max (t-u) 0)]; simp
    · intro hn; rw [← h2,cost_call]; exact strict_cost hb h le_rfl hn

end Planar.BL
