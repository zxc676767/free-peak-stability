import BDDPoint
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDD
open Dimension ND Ref
variable {n : ℕ} {s a B V C d β r δ y : ℝ} {K : Set (Space n)} {z : Space n}
  {f : Space n → ℝ} {G : ℕ → Space n → ℝ} {W : ℕ → Set (Space n)}
  {p : ℕ → Space n} {D : ℕ → ℝ} {P Q : ℝ → ℝ}

/-- A signed shift is allowed, including zero. The common window around
the two peaks contributes at most a constant times d^(n-1) after division
by d, and the two one-sided costs pass to the limit separately. -/
theorem upper_max {k : ℕ} (hk : k≤n) (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j))
    (hW : ∀ᶠ j in atTop, PR.Solid (W j) ∧ 0∈W j ∧ volume.real (W j)≤V)
    (hd : ∀ j, 0<D j) (hd' : Tendsto D atTop (𝓝 0))
    (ha : 0<a) (hm : Tendsto (fun j => M (G j)) atTop (𝓝 a))
    (hp : ∀ y>0, Tendsto (fun j => pos s β (G j) (W j) (p j) (D j) y) atTop (𝓝 (P y)))
    (hq : ∀ y>0, Tendsto (fun j => neg s β (G j) (W j) (p j) (D j) y) atTop (𝓝 (Q y)))
    (hb : ∀ᶠ j in atTop, ∀ y>0,
      pos s β (G j) (W j) (p j) (D j) y ≤ C*Real.exp (-y)*(T s y+1)^k ∧
      neg s β (G j) (W j) (p j) (D j) y ≤ C*Real.exp (-y)*(T s y+1)^k)
    : ∀ c : ℝ, max (a*(∫ y in Ioi 0, P y)) (a*(∫ y in Ioi 0, Q y)) < c → ∀ᶠ j in atTop, FP.dist s (G j)/D j<c := by
  obtain ⟨hD,he⟩ := small hn hd' s β V
  let R := fun j => pos s β (G j) (W j) (p j) (D j)
  let S := fun j => neg s β (G j) (W j) (p j) (D j)
  have hi := ((hG.and hW).and hD).mono fun j hj =>
    point (by omega) hs hj.1.1 hj.1.2.1 hj.1.2.2.1 hj.1.2.2.2 (p j) (hd j) hj.2
  have hr := BBD.converge (R:=R) (smaller hs hk) (hi.mono fun _ hj => hj.1)
    (fun j => pos_nonneg _ _ _ _ _ (hd j)) hp (hb.mono fun _ hj y hy => (hj y hy).1) rfl
  have ht := BBD.converge (R:=S) (smaller hs hk) (hi.mono fun _ hj => hj.2.1)
    (fun j => neg_nonneg _ _ _ _ _ (hd j)) hq (hb.mono fun _ hj y hy => (hj y hy).2) rfl
  have hu := hm.mul ((hr.max ht).add he)
  rw [add_zero,mul_max_of_nonneg _ _ ha.le] at hu
  intro c hc
  filter_upwards [hi,hu.eventually_lt_const hc] with j hj hj'
  exact hj.2.2.trans_lt hj'

theorem upper (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j))
    (hW : ∀ᶠ j in atTop, PR.Solid (W j) ∧ 0∈W j ∧ volume.real (W j)≤V)
    (hd : ∀ j, 0<D j) (hd' : Tendsto D atTop (𝓝 0))
    (ha : 0<a) (hm : Tendsto (fun j => M (G j)) atTop (𝓝 a))
    (hp : ∀ y>0, Tendsto (fun j => pos s β (G j) (W j) (p j) (D j) y) atTop (𝓝 (P y)))
    (hq : ∀ y>0, Tendsto (fun j => neg s β (G j) (W j) (p j) (D j) y) atTop (𝓝 (Q y)))
    (hb : ∀ᶠ j in atTop, ∀ y>0,
      pos s β (G j) (W j) (p j) (D j) y ≤ C*Real.exp (-y)*(T s y+1)^n ∧
      neg s β (G j) (W j) (p j) (D j) y ≤ C*Real.exp (-y)*(T s y+1)^n)
    (hP : (∫ y in Ioi 0, P y)=B) (hQ : (∫ y in Ioi 0, Q y)=B) :
    ∀ c : ℝ, a*B<c → ∀ᶠ j in atTop, FP.dist s (G j)/D j<c := by
  intro c hc
  apply upper_max (le_refl n) hn hs hG hW hd hd' ha hm hp hq hb c
  rwa [hP,hQ,max_self]

theorem upper_pred (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j))
    (hW : ∀ᶠ j in atTop, PR.Solid (W j) ∧ 0∈W j ∧ volume.real (W j)≤V)
    (hd : ∀ j, 0<D j) (hd' : Tendsto D atTop (𝓝 0))
    (ha : 0<a) (hm : Tendsto (fun j => M (G j)) atTop (𝓝 a))
    (hp : ∀ y>0, Tendsto (fun j => pos s β (G j) (W j) (p j) (D j) y) atTop (𝓝 (P y)))
    (hq : ∀ y>0, Tendsto (fun j => neg s β (G j) (W j) (p j) (D j) y) atTop (𝓝 (Q y)))
    (hb : ∀ᶠ j in atTop, ∀ y>0,
      pos s β (G j) (W j) (p j) (D j) y ≤ C*Real.exp (-y)*(T s y+1)^(n-1) ∧
      neg s β (G j) (W j) (p j) (D j) y ≤ C*Real.exp (-y)*(T s y+1)^(n-1))
    (hP : (∫ y in Ioi 0, P y)=B) (hQ : (∫ y in Ioi 0, Q y)=B) :
    ∀ c : ℝ, a*B<c → ∀ᶠ j in atTop, FP.dist s (G j)/D j<c := by
  intro c hc
  apply upper_max (Nat.sub_le n 1) hn hs hG hW hd hd' ha hm hp hq hb c
  rwa [hP,hQ,max_self]

end Planar.BDD



