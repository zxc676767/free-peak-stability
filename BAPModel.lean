import BAPProbe
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension Ref XT ICZ YH
variable {n : ℕ} {F : Set (Space n)} {e : NI.Chart n}
  {A K U W : Set (Space (n+1))} {a b c t d s z : ℝ}

open Metric
variable {P : Set (Space (n+1))} {p z₀ : Space (n+1)} {D R : ℕ → ℝ}
  {Z : ℕ → Space (n+1)} {u : ℝ}

variable {L : ℕ → Set (Space (n+1))}
  {r k B : ℕ → ℝ → ℝ} {M : ℝ}

/-- Local lower bound for all free-peak comparisons in a planar window.
The comparator sequence need not have a limiting first variation, even
in the window. Only its total signed window volume is used. -/
theorem minkowski_lower (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (he : Jacobian e z) (hz' : 0<z) (hf : IsCompact F) (hv : Convex ℝ F)
    (hz : 0∈F) (ha : 0<a)
    (hk : IsCompact K) (hk' : ∀ x∈K, (e x).1≤0)
    (hg : window e F a ⊆ interior (planarZone e K))
    (hp : IsCompact P) (hp₀ : p∈P) (hp' : ∀ x∈P, (e x).1≤(e p).1)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0)) (hZ : Tendsto Z atTop (𝓝 z₀))
    (hr : ∀ y>0, Tendsto (fun j => r j y) atTop (𝓝 (T s y)))
    (hw : ∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j)
    (hm : Tendsto (fun j => probe (window e F a) K (L j) (D j) 1) atTop (𝓝 M))
    (ht : ∀ y>0, Tendsto (fun j => k j y) atTop (𝓝 1))
    (hi : ∀ᶠ j in atTop, IntegrableOn (B j) (Ioi 0))
    (hB : ∀ᶠ j in atTop, ∀ y>0, 0≤B j y)
    (hdm : ∀ y>0, ∀ᶠ j in atTop, k j y*(w (n+1) s y*
      tested (window e F a) (pull K P (T s y) (D j) (r j y) (Z j)) (L j) c/D j) ≤ B j y) :
    ∀ l : ℝ, l < (-signedArea e F z p z₀)*priceStar (n+1) s c*FG.J (n+1) s 0 →
      ∀ᶠ j in atTop, l≤∫ y in Ioi 0, B j y := by
  have ho : ∀ x∈window e F a, x∈K ↔ (e x).1≤0 :=
    fun x hx => ⟨hk' x,interior_subset (hg hx)⟩
  obtain ⟨ha₁,ha₂,ha₃⟩ := window_props hf hv hz ha e
  refine contact_lower hn hs hc ha₁ ha₂ ha₃ (window_flat hv hz ha ho) hd hw hm
    (X:=fun j y => pull K P (T s y) (D j) (r j y) (Z j)) ?_ ?_ ht hi hB hdm
  · intro y hy
    filter_upwards [(hr y hy).eventually_const_lt (T_pos s hy)] with j hj
    exact pull_compact hk hp _ _ hj _
  intro y hy t ht'
  exact model_probe he hz' hf hv hz ha hk hk' hg hp hp₀ hp' hd hD hZ
    (T_pos s hy) (hr y hy) ht'

end Planar.BAP
