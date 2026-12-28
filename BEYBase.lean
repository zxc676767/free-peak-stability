import BDZModel
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEY
open Dimension ND NP NJ OP
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
  {s I E r : ℝ} {F : Dir (m+2) → ℝ}

/-- The transfer tests retain the limiting base and the limiting mark. -/
def Tests (s I E : ℝ) (K : Set (Space (m+2))) (p : Space (m+2)) : Prop :=
  ∃ (A X Y : ℕ → Set (Space (m+2))) (z : ℕ → Space (m+2))
      (D a e J t q : ℕ → ℝ),
    let w := ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)
    let d := fun j => Real.sqrt (OQ.Q (A j) (A j) (Y j))/D j
    OQ.Near K X ∧ Tendsto z atTop (𝓝 p) ∧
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

theorem forget (ht : Tests s I E K p) : BDZ.Tests m s I E := by
  obtain ⟨A,X,Y,z,D,a,e,J,t,q,_,_,h⟩ := ht
  exact ⟨A,X,Y,z,D,a,e,J,t,q,h⟩

/-- One genuine marked polytope with a nonzero-energy test. -/
def Sample (s : ℝ) (X Y : Set (Space (m+2))) (z : Space (m+2)) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (l : ι → Dual (m+2)) (h b : ι → ℝ),
    PR.Solid X ∧ z∈X ∧ PR.Solid Y ∧ BCW.Facets (NJ.center X z) l h b ∧ 0<OQ.Q X X Y ∧
    r = BCQ.value (BCL.bill s l h (fun i => supVal Y (l i)) b)/(2*volume.real X)/
      Real.sqrt (OQ.Q X X Y)

/-- The marked shape is a Hausdorff limit of genuine finite models
with ratios approaching the unrestricted polytope constant. -/
def Shape (s : ℝ) (K : Set (Space (m+2))) (p : Space (m+2)) : Prop :=
  ∃ (X Y : ℕ → Set (Space (m+2))) (z : ℕ → Space (m+2)) (r : ℕ → ℝ),
    OQ.Near K X ∧ Tendsto z atTop (𝓝 p) ∧ Tendsto r atTop (𝓝 (BDP.C m s)) ∧
    ∀ j, Sample s (X j) (Y j) (z j) (r j)

theorem Sample.rate (h : Sample s X Y z r) : r∈BDP.rates m s := by
  obtain ⟨ι,hι,l,w,b,hx,hz,hy,hf,he,rfl⟩ := h
  exact BDP.mem s hx hz hy hf he

end Planar.BEY
