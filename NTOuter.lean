import NSConverge
import NRApprox
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NT
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}


/-- A body described by finitely many closed affine halfspaces. -/
def poly (C : Set (Space n)) : Prop := NR.Planes (fun _ => C)

theorem poly_section {K : ℝ → Set (Space n)} (h : NR.Planes K) (t : ℝ) :
    poly (K t) := by
  obtain ⟨ι,I,D,a,b,_,he⟩ := h
  refine ⟨ι,I,D,fun i => a i+b i*t,fun _ => 0,fun _ => le_rfl,?_⟩
  intro x
  simpa only [zero_mul,add_zero] using he t

theorem const_flow (h : PR.Solid C) : Flow (fun _ => C) := by
  refine ⟨fun _ => h.compact,fun _ _ _ => le_rfl,?_,?_,h.nonempty,1,zero_lt_one,h.pos⟩
  · intro p
    by_cases hp : p∈C <;> simp [hp]
  exact fun hp hq ha hb he => h.convex hp hq ha hb he

/-- A nested outer polyhedral approximation preserving a boundary
origin as well as an interior one. -/
theorem outer (h : PR.Solid C) :
    ∃ U : ℕ → Set (Space n), (∀ j, PR.Solid (U j) ∧ C ⊆ U j ∧ poly (U j)) ∧
      Antitone U ∧ (⋂ j, U j) = C ∧
      Tendsto (fun j => volume.real (U j)) atTop (𝓝 (volume.real C)) := by
  have hr : NR.Represent (fun _ => C) (ht C) (fun _ => 0) := by
    intro t p
    simp only [zero_mul,add_zero]
    exact ⟨fun hp => le_ht h hp,fun hp => from_ht h hp⟩
  obtain ⟨G,hg,hm,he⟩ := NR.outer_approx (const_flow h) hr (fun _ => le_rfl)
  let U := fun j => G j 0
  have hu (j) : C ⊆ U j := by
    rw [← he 0]
    exact iInter_subset _ j
  have hk (j) : PR.Solid (U j) := by
    have hf := (hg j).1
    exact ⟨hf.compact _,hf.convex _,h.pos.trans_le
      (measureReal_mono (hu j) (hf.compact _).measure_lt_top.ne)⟩
  refine ⟨U,fun j => ⟨hk j,hu j,poly_section (hg j).2 _⟩,hm 0,he 0,?_⟩
  have hv := tendsto_measure_iInter_atTop (μ:=(volume : Measure (Space n)))
    (fun j => (hk j).compact.measurableSet.nullMeasurableSet)
    (show Antitone U from hm 0) ⟨0,(hk 0).compact.measure_lt_top.ne⟩
  rw [show (⋂ j, U j)=C from he 0] at hv
  exact (ENNReal.tendsto_toReal h.compact.measure_lt_top.ne).comp hv

end Planar.NT
