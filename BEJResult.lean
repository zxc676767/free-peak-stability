import BEJShape
import BDZPositive
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEJ
open Dimension ND NI NP NJ OP
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
  {s I E r ε : ℝ} {F : Dir (m+2) → ℝ}

/-- The ratio set requiring two polytopes, without adjoining zero. -/
def rates (m : ℕ) (s : ℝ) : Set ℝ :=
  {r | ∃ (X Y : Set (Space (m+2))) (z : Space (m+2)), Sample s X Y z r}

theorem subset (m : ℕ) (s : ℝ) : rates m s ⊆ BDP.rates m s := by
  rintro r ⟨X,Y,z,h⟩
  exact h.1.rate

theorem dense (m : ℕ) (s : ℝ) : BDP.rates m s ⊆ closure (rates m s) := by
  rintro r ⟨ι,inst,X,Y,z,l,w,b,hx,hz,hy,hf,he,hr⟩
  have h : BEY.Sample s X Y z r := ⟨ι,inst,l,w,b,hx,hz,hy,hf,he,hr⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨W,r',hs,_,_,hd⟩ := close h hε
  exact ⟨r',⟨X,W,z,hs⟩,by rw [dist_comm]; exact hd⟩

theorem closure_eq (m : ℕ) (s : ℝ) :
    closure (rates m s) = closure (BDP.rates m s) :=
  Subset.antisymm (closure_mono (subset m s)) (closure_minimal (dense m s) isClosed_closure)

theorem approach (hs : 0<1+((m+2:ℕ):ℝ)*s) (hr : r<BDP.C m s) :
    ∃ u ∈ rates m s, r<u := by
  have h : max 0 r < BDP.C m s := max_lt (BDZ.positive hs) hr
  obtain ⟨v,hv,hv'⟩ := BDP.approach (le_max_left _ _) h
  have hh := (le_max_right _ _).trans_lt hv'
  by_contra! hb
  exact not_le.mpr hh (show v∈Iic r from
    closure_minimal (show rates m s ⊆ Iic r from fun _ hu => hb _ hu)
      isClosed_Iic (dense m s hv))

theorem least (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    IsLUB (rates m s) (BDP.C m s) := by
  refine ⟨fun _ hr => BDP.rate_le hs (subset m s hr),fun r hb => ?_⟩
  by_contra! hh
  obtain ⟨u,hu,hr⟩ := approach hs hh
  exact not_le.mpr hr (hb hu)

/-- Restricting both the marked base and the test body to polytopes
retains the full constant with strictly positive quadratic energy. -/
theorem supremum (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    BDP.C m s = sSup (rates m s) := by
  obtain ⟨u,hu,_⟩ := approach hs (BDZ.positive hs)
  exact ((least hs).csSup_eq ⟨u,hu⟩).symm

end Planar.BEJ
