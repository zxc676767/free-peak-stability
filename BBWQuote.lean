import BBWOrd
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBW
open Dimension ND Ref HG BAP YH XT
variable {n : ℕ} {s c b u a r R P y t d C : ℝ} {A K U W : Set (Space n)}
  {D : ℕ → ℝ} {L : ℕ → Set (Space n)} {X : ℕ → ℝ → Set (Space n)}
  {k B : ℕ → ℝ → ℝ} {ι : Type*} [Fintype ι]

/-- An integrable limiting minorant, with a guaranteed integral. -/
def Quote (B : ℕ → ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ p≤(∫ y in Ioi 0, g y) ∧
    ∀ y>0, ∀ l : ℝ, l<g y → ∀ᶠ j in atTop, l≤B j y

def part (n : ℕ) (s c : ℝ) (D : ℕ → ℝ) (L : ℕ → Set (Space n))
    (X : ℕ → ℝ → Set (Space n)) (k : ℕ → ℝ → ℝ) (A : Set (Space n)) (j : ℕ) (y : ℝ) :=
  k j y*(w n s y*tested A (X j y) (L j) c/D j)

theorem Quote.weaken {l : ℝ} (h : Quote B P) (hp : l≤P) : Quote B l := by
  obtain ⟨g,hg,hh,hL⟩ := h
  exact ⟨g,hg,hp.trans hh,hL⟩

theorem quote (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (ha : IsCompact A) (hd : ∀ j, 0<D j)
    (hw : ∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j)
    (hp : Tendsto (fun j => probe A K (L j) (D j) 1) atTop (𝓝 P))
    (hu : ∀ y>0, ∀ᶠ j in atTop, IsCompact (X j y))
    (hx : ∀ y>0, Tendsto (fun j => probe A K (X j y) (D j) 1) atTop (𝓝 (R*(T s y)⁻¹)))
    (ht : ∀ y>0, Tendsto (fun j => k j y) atTop (𝓝 1)) :
    Quote (part n s c D L X k A) (BBX.ordinary n s c R*FG.J n s 0) := by
  obtain ⟨hi,he⟩ := plain_price (by omega) hs hc R P
  exact ⟨_,hi,he,fun y hy => plain_limit ha hd hw hp hy c (hu y hy) (hx y hy) (ht y hy)⟩

open ICZ in
theorem star (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (ha : IsCompact A) (hv : Convex ℝ A) (h₀ : 0∈A)
    (hk : Flat A K) (hd : ∀ j, 0<D j)
    (hw : ∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j)
    (hp : Tendsto (fun j => probe A K (L j) (D j) 1) atTop (𝓝 P))
    (hu : ∀ y>0, ∀ᶠ j in atTop, IsCompact (X j y))
    (hx : ∀ y>0, ∀ t∈Ioc (0:ℝ) 1, Tendsto (fun j => probe A K (X j y) (D j) t)
      atTop (𝓝 (R*(T s y)⁻¹*t^(n-1))))
    (ht : ∀ y>0, Tendsto (fun j => k j y) atTop (𝓝 1)) :
    Quote (part n s c D L X k A) (BBX.contact n s c R*FG.J n s 0) := by
  rcases le_total 0 R with h|h
  · have he : BBX.contact n s c R=BBX.ordinary n s c R := by
      simp [BBX.contact,BBX.ordinary,max_eq_right (neg_nonpos.mpr h)]
    rw [he]
    exact quote hn hs hc ha hd hw hp hu (fun y hy => by simpa using hx y hy 1 ⟨zero_lt_one,le_rfl⟩) ht
  have hb := bStar_pos hn hs hc
  have h₁ := (charge_int hs c hb).mul_const P
  have h₂ := (charge_int (smaller hs (Nat.sub_le n 1)) c hb).mul_const R
  let g := fun y => charge n s c (bStar n s c) y * P-charge (n-1) s c (bStar n s c) y * R
  refine ⟨g,h₁.sub h₂,?_,?_⟩
  · unfold g
    rw [integral_sub h₁ h₂,integral_mul_const,integral_mul_const,charge_zero hn hs hc,
      charge_price hn hs hc,BBX.contact,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    exact le_of_eq (by ring)
  intro y hy
  exact tested_limit hn ha hv h₀ hk hd hw hp hb hy c (hu y hy) (hx y hy) (ht y hy)
    (B:=part n s c D L X k A) (Eventually.of_forall fun _ => le_rfl)

end Planar.BBW
