import MKAtoms
import MKCount

/-! Finite support of the curvature measure gives a spline of the prescribed index. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

theorem counted_expansion (hd : Dom I) (hr : ∀ t ∈ I, 0 < R t)
    (hg : ContinuousOn g I) (hi : IntegrableOn (fun t => (1+t)*|g t|) I)
    (hz : Zeros I g k) (hd1 : ∀ S, Adm I S → 0 ≤ ∫ t in I, g t*S t)
    {ν : Measure ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (ha' : 0 < α → (∫ t in I, g t) = 0) (hb' : 0 < β → (∫ t in I, g t*t) = 0)
    (hm : ∀ᵐ a ∂ν, a ∈ I ∧ H I g a = 0)
    (he : ∀ t ∈ I, Integrable (fun a => min t a) ν ∧
      R t = α + β*t + ∫ a, min t a ∂ν) : ∃ j b, Spline I R j b ∧ j ≤ k := by
  obtain ⟨A,hA⟩ := (kernel_finite hd hg hi hz hd1).exists_finset_coe
  have hs : ∀ᵐ a ∂ν, a ∈ A := by
    change ∀ᵐ a ∂ν, a ∈ (A : Set ℝ)
    rw [hA]
    exact hm
  let B := A.filter fun a => 0 < ν.real {a}
  have ht : InnerNodes I (H I g) B := by
    intro a ha
    have e : a ∈ (A : Set ℝ) := (Finset.mem_filter.mp ha).1
    rw [hA] at e
    exact e
  refine ⟨_,decide (0 < β),?_,kernel_count hd hg hi hz hd1 ha' hb' B ht⟩
  refine spline_of_expansion hd hr ha hb B (fun a => ν.real {a})
    (fun a h => ⟨(ht a h).1,(Finset.mem_filter.mp h).2⟩) ?_
  intro t h
  rw [(he t h).2,positive_atom_integral (he t h).1 A hs]

end Planar.MT

