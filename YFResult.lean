import YFTest

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YF
open Ref YH YJ
variable {n : ℕ} {s c P Q C : ℝ} {B : ℕ → ℝ → ℝ} {h k : ℕ → ℝ}

variable {u v : ℝ}

theorem eventual_sub (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hi : ∀ᶠ j in atTop, IntegrableOn (B j) (Ioi 0))
    (hp : ∀ᶠ j in atTop, ∀ y>0, 0≤B j y)
    (hl : ∀ y>0, ∀ r : ℝ, r<test n s c P Q u v y → ∀ᶠ j in atTop, r≤B j y) :
    ∀ r : ℝ, r<YJ.gain n s c P Q * FG.J n s 0 →
      ∀ᶠ j in atTop, r≤∫ y in Ioi 0, B j y := by
  obtain ⟨hg,hm⟩ := test_mass hn hs hc P Q u v
  rw [←hm]
  exact XT.fatou hi (hp.mono fun _ hj => (ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
    hj y hy) hg ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => hl y hy)

theorem bound_sub (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hi : ∀ᶠ j in atTop, IntegrableOn (B j) (Ioi 0))
    (hp : ∀ᶠ j in atTop, ∀ y>0, 0≤B j y)
    (hu : ∀ᶠ j in atTop, (∫ y in Ioi 0, B j y) ≤ C)
    (hl : ∀ y>0, ∀ r : ℝ, r<test n s c P Q u v y → ∀ᶠ j in atTop, r≤B j y) :
    YJ.gain n s c P Q * FG.J n s 0 ≤ C := by
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  obtain ⟨_,h₁,h₂⟩ := ((eventual_sub hn hs hc hi hp hl r hr).and hu).exists
  exact h₁.trans h₂

theorem select (hb : ∃ D : ℝ, ∀ᶠ j in atTop, |h j|≤D ∧ |k j|≤D) :
    ∃ (p : ℕ → ℕ) (u v : ℝ), StrictMono p ∧
      Tendsto (h ∘ p) atTop (𝓝 u) ∧ Tendsto (k ∘ p) atTop (𝓝 v) := by
  obtain ⟨D,hD⟩ := hb
  let f := fun j => (h j,k j)
  have he : ∀ᶠ j in atTop, f j ∈ Icc (-D) D ×ˢ Icc (-D) D :=
    hD.mono fun _ hj => ⟨abs_le.mp hj.1,abs_le.mp hj.2⟩
  obtain ⟨⟨u,v⟩,_,p,hp,ht⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' he.frequently
  exact ⟨p,u,v,hp,((continuous_fst.tendsto _).comp ht),((continuous_snd.tendsto _).comp ht)⟩

/-- The signed minorant is allowed to depend on arbitrary limiting
projections. Its integral is independent of both projections. -/
theorem bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hi : ∀ᶠ j in atTop, IntegrableOn (B j) (Ioi 0))
    (hp : ∀ᶠ j in atTop, ∀ y>0, 0≤B j y)
    (hu : ∀ᶠ j in atTop, (∫ y in Ioi 0, B j y) ≤ C)
    (hb : ∃ D : ℝ, ∀ᶠ j in atTop, |h j|≤D ∧ |k j|≤D)
    (hl : ∀ (p : ℕ → ℕ), StrictMono p → ∀ u v : ℝ,
      Tendsto (h ∘ p) atTop (𝓝 u) → Tendsto (k ∘ p) atTop (𝓝 v) →
      ∀ y>0, ∀ r : ℝ, r<test n s c P Q u v y → ∀ᶠ j in atTop, r≤B (p j) y) :
    YJ.gain n s c P Q * FG.J n s 0 ≤ C := by
  obtain ⟨p,u,v,hp',h₁,h₂⟩ := select hb
  have ht := hp'.tendsto_atTop
  exact bound_sub (B:=B ∘ p) hn hs hc (ht.eventually hi) (ht.eventually hp)
    (ht.eventually hu) (hl p hp' u v h₁ h₂)

end Planar.YF
