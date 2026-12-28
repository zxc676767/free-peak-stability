import BDZTransfer
import BDPResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDZ
variable {w L R I E : ℝ} {d a r e J : ℕ → ℝ}

open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR BAR BAG IGH
variable {m : ℕ} {s u v b : ℝ} {K : Set (Space (m+2))} {p : Space (m+2)}
    {F : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ}
    {A B H : ℕ → Set (Space (m+2))}

/-- Test data for the transfer. The scale D may go to zero arbitrarily
slowly. The comparison facets belong to the true marked bodies X. -/
def Tests (m : ℕ) (s I E : ℝ) : Prop :=
  ∃ (A X Y : ℕ → Set (Space (m+2))) (z : ℕ → Space (m+2))
      (D a e J t q : ℕ → ℝ),
    let w := ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)
    let d := fun j => Real.sqrt (OQ.Q (A j) (A j) (Y j))/D j
    Tendsto (fun j => volume.real (X j)) atTop (𝓝 1) ∧ Tendsto e atTop (𝓝 0) ∧
    (∀ᶠ j in atTop, 0<D j ∧ 0≤e j ∧ 0≤a j ∧ PR.Solid (X j) ∧ z j∈X j ∧ PR.Solid (Y j) ∧
      w*(d j)^2 ≤ a j + e j*(1+a j) ∧
      Real.sqrt (OQ.Q (X j) (X j) (Y j))/D j ≤ d j + e j ∧
      ∃ (ι : Type) (_ : Fintype ι) (l : ι → Dual (m+2)) (h b : ι → ℝ),
        BCW.Facets (NJ.center (X j) (z j)) l h b ∧
        a j ≤ BCQ.value (BCL.bill s l h (fun i => supVal (Y j) (l i)) b)/D j + e j) ∧
    Tendsto J atTop (𝓝 I) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 E) ∧
    ∀ᶠ k in atTop, ∃ u v : ℕ → ℝ, Tendsto u atTop (𝓝 (t k)) ∧
      Tendsto v atTop (𝓝 (q k)) ∧
      ∀ᶠ j in atTop, J j ≤ u j + (w*d j)*Real.sqrt (v j)

theorem price (hs : 0<1+((m+2:ℕ):ℝ)*s) (ht : Tests m s I E) :
    I ≤ 2*BDP.C m s*Real.sqrt E := by
  obtain ⟨A,X,Y,z,D,a,e,J,t,q,hV,he,hg,hj,ht,hq,h⟩ := ht
  have hn := (BDP.bounds hs).1
  let r := fun j => 2*volume.real (X j)*BDP.C m s
  have hr : Tendsto r atTop (𝓝 (2*BDP.C m s)) := by
    simpa only [mul_one] using (hV.const_mul 2).mul_const (BDP.C m s)
  have he' := he.add (hr.mul he)
  rw [mul_zero,zero_add] at he'
  refine transfer (a:=a) (by positivity) (by positivity) hr he' ?_ hj ht hq h
  filter_upwards [hg] with j h
  obtain ⟨hD,he₀,ha,hX,hz,hY,h₁,h₂,ι,inst,l,b,c,hf,h₃⟩ := h
  have hr₀ : 0≤r j := by unfold r; positivity
  have hue := mul_nonneg hr₀ he₀
  refine ⟨add_nonneg he₀ hue,h₃.trans ?_,h₁.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hue) (by positivity)))⟩
  have hl := div_le_div_of_nonneg_right (BDP.bound hs hX hz hY hf) hD.le
  rw [mul_div_assoc] at hl
  have hu := hl.trans (mul_le_mul_of_nonneg_left h₂ hr₀)
  exact (add_le_add hu le_rfl).trans_eq (by unfold r; ring)

end Planar.BDZ
