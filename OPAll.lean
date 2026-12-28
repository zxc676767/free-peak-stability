import OPTails
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension JS JGTV ND Ref
variable {n m : ℕ} {s u v y a t c E : ℝ}
  {f : Space n → ℝ}

open LU
variable {F : ℕ → Space (m+2) → ℝ} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {o w : ℕ → Space (m+2)} {z : Space (m+2)}
  {K : Set (Space (m+2))} {C : ℕ → Set (Space (m+2))}
  {g : NJ.Dir (m+2) → ℝ}

variable {x b d : ℝ}


theorem envelope_rate
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      C (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : OQ.Moving K 0 2 g E)
    (hy : 0<y) (hu : y≠u) (hv : y≠v) :
    Lower (fun j => rate s u v (F j) y) (amplitude m s u v*cap s u v y*E) := by
  rcases lt_or_gt_of_ne hu with h₁ | h₁
  · exact left_rate hs h hf he hal hE hy h₁
  rcases lt_or_gt_of_ne hv with h₂ | h₂
  · exact middle_rate hs h hf he hal hE ⟨h₁,h₂⟩
  exact right_rate hs h hf he hal hE h₂

/-- The middle term uses the mixed-volume estimate. On either exterior
interval the envelope is the continuation by the corresponding one-sided
tangent of the profile bound. -/
theorem all_bills
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      C (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : OQ.Moving K 0 2 g E)
    (hy : 0<y) :
    Lower (fun j => bills s u v (F j) y) (full m s u v y*E) := by
  have hn : 0<m+2 := by omega
  by_cases hu : y=u ∨ y=v
  · have h₀ : q u v y=0 := by rcases hu with rfl|rfl <;> simp [q]
    simp only [full,conversion,h₀,abs_zero,mul_zero,zero_mul]
    intro a ha
    filter_upwards [hf.eventually (near_data _ _)] with j hj
    exact ha.trans_le (bills_nn hj.2 _ _ _)
  obtain ⟨hu',hv'⟩ := not_or.mp hu
  have hl := (envelope_rate hs h hf he hal hE hy hu' hv').scale
    ((rate_limit hn hs h hy).comp hf) (conversion_pos hn hs hy hu' hv')
  rw [full,mul_assoc]
  refine hl.raise (Eventually.of_forall fun j => ?_)
  rw [rate_identity]
  exact le_rfl

end Planar.OP
