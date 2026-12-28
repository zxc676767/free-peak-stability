import BATLower
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBW
open Dimension ND Ref HG BAP YH XT
variable {n : ℕ} {s c b u a r R P y t d C : ℝ} {A K U W : Set (Space n)}
  {D : ℕ → ℝ} {L : ℕ → Set (Space n)} {X : ℕ → ℝ → Set (Space n)}
  {k B : ℕ → ℝ → ℝ} {ι : Type*} [Fintype ι]

theorem together (G : ι → ℕ → ℝ)
    (h : ∀ i, ∀ q : ℕ → ℕ, StrictMono q →
      ∃ (p : ℕ → ℕ) (M : ℝ), StrictMono p ∧ Tendsto (G i ∘ q ∘ p) atTop (𝓝 M)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ i, ∃ M : ℝ, Tendsto (G i ∘ p) atTop (𝓝 M) := by
  have hh (s : Finset ι) : ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ i∈s, ∃ M : ℝ, Tendsto (G i ∘ p) atTop (𝓝 M) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨q,hq,hq'⟩ := ih
      obtain ⟨p,M,hp,hm⟩ := h i q hq
      refine ⟨q ∘ p,hq.comp hp,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨M,hm⟩
      obtain ⟨t,ht⟩ := hq' j hj
      exact ⟨t,ht.comp hp.tendsto_atTop⟩
  simpa only [Finset.mem_univ,true_implies] using hh Finset.univ

theorem projection {V : ι → Set (Space n)} {f : ι → ℝ}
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
      k j y*(w n s y*tested (V i) (X j y) (L j) c/D j) ≤ B j y) :
    ∃ (p : ℕ → ℕ) (M : ι → ℝ), StrictMono p ∧
      ∀ i, Tendsto (fun j => probe (V i) K (L (p j)) (D (p j)) 1) atTop (𝓝 (M i)) := by
  let G := fun i j => probe (V i) K (L j) (D j) 1
  have hh (i) (q : ℕ → ℕ) (hq : StrictMono q) :
      ∃ (p : ℕ → ℕ) (M : ℝ), StrictMono p ∧ Tendsto (G i ∘ q ∘ p) atTop (𝓝 M) := by
    have h := hq.tendsto_atTop
    exact BAP.projection (L:=L ∘ q) (X:=X ∘ q) (D:=D ∘ q) (m:=k ∘ q) (B:=B ∘ q)
      (H:=fun y => f i*(T s y)⁻¹) (K:=K) hc (ha i) (fun j => hd (q j)) (h.eventually hw)
      (fun y hy => h.eventually (hu y hy)) (fun y hy => (hx i y hy).comp h)
      (fun y hy => (ht y hy).comp h) (h.eventually hi) (h.eventually hB) (h.eventually hb)
      (fun y hy => h.eventually (hdm i y hy))
  obtain ⟨p,hp,hm⟩ := together G hh
  choose M hM using hm
  exact ⟨p,M,hp,hM⟩

end Planar.BBW
