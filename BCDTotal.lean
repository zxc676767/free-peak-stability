import BBWSum
import BBWMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCD
open Dimension ND Ref HG BAP YH XT BBW
variable {n : ℕ} {s c b u a r R P y t d C : ℝ} {A K U W : Set (Space n)}
  {D : ℕ → ℝ} {L : ℕ → Set (Space n)} {X : ℕ → ℝ → Set (Space n)}
  {k B : ℕ → ℝ → ℝ} {ι : Type*} [Fintype ι]

set_option maxHeartbeats 700000 in
/-- A single subsequence suffices for every indicated contact window. -/
theorem total (m : ι → Prop) [DecidablePred m] (hn : 1<n) (hs : 0<1+(n:ℝ)*s) {V : ι → Set (Space n)} {f : ι → ℝ}
    (hc : c∈Ioo (-1:ℝ) 1) (ha : ∀ i, IsCompact (V i))
    (hd : ∀ j, 0<D j)
    (hw : ∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j)
    (hu : ∀ y>0, ∀ᶠ j in atTop, IsCompact (X j y))
    (hx : ∀ i, ∀ y>0, Tendsto (fun j => probe (V i) K (X j y) (D j) 1)
      atTop (𝓝 (f i*(T s y)⁻¹)))
    (ht : ∀ y>0, Tendsto (fun j => k j y) atTop (𝓝 1))
    (hi : ∀ᶠ j in atTop, IntegrableOn (B j) (Ioi 0))
    (hB : ∀ᶠ j in atTop, ∀ y>0, 0≤B j y)
    (hb : ∀ᶠ j in atTop, (∫ y in Ioi 0, B j y)≤C)
    (hdm : ∀ i, ∀ y>0, ∀ᶠ j in atTop,
      k j y*(w n s y*tested (V i) (X j y) (L j) c/D j) ≤ B j y)
    (hTotal : ∀ y>0, ∀ᶠ j in atTop, ∑ i, part n s c D L X k (V i) j y ≤ B j y)
    (ho : ∀ i, m i → Convex ℝ (V i)) (h0 : ∀ i, m i → 0∈V i)
    (hflat : ∀ i, m i → Flat (V i) K)
    (hx' : ∀ i, m i → ∀ y>0, ∀ t∈Ioc (0:ℝ) 1, Tendsto (fun j => probe (V i) K (X j y) (D j) t)
      atTop (𝓝 (f i*(T s y)⁻¹*t^(n-1)))) :
    (∑ i, if m i then BBX.contact n s c (f i) else BBX.ordinary n s c (f i))*FG.J n s 0 ≤ C := by
  obtain ⟨p,M,hp,hm⟩ := projection hc ha hd hw hu hx ht hi hB hb hdm
  have hh := hp.tendsto_atTop
  have H (i : ι) : Quote (part n s c (D ∘ p) (L ∘ p) (X ∘ p) (k ∘ p) (V i))
      ((if m i then BBX.contact n s c (f i) else BBX.ordinary n s c (f i))*FG.J n s 0) := by
    by_cases he : m i
    · rw [if_pos he]
      exact star hn hs hc (ha i) (ho i he) (h0 i he) (hflat i he) (fun j => hd (p j)) (hh.eventually hw)
        (hm i) (fun y hy => hh.eventually (hu y hy))
        (fun y hy t h => (hx' i he y hy t h).comp hh)
        (fun y hy => (ht y hy).comp hh)
    rw [if_neg he]
    exact quote hn hs hc (ha i) (fun j => hd (p j)) (hh.eventually hw)
      (hm i) (fun y hy => hh.eventually (hu y hy)) (fun y hy => (hx i y hy).comp hh)
      (fun y hy => (ht y hy).comp hh)
  rw [Finset.sum_mul]
  exact (Quote.sum H Finset.univ).fatou (B':=B ∘ p) (hh.eventually hi) (hh.eventually hB)
    (hh.eventually hb) (fun y hy => hh.eventually (hTotal y hy))

end Planar.BCD


