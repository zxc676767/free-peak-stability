import BEUResult

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEU
open Dimension ND NP NJ OP BET
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p : Space (m+2)}
  {F : Dir (m+2) → ℝ} {G : ℕ → Dir (m+2) → ℝ}
  {E k : ℝ} {S A B : ℕ → Set (Space (m+2))}

/-- Only a pointwise estimate on the original base remains. It may have
an additive error that depends on the fixed cutoff. -/
theorem last (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (h : BDN.Marked K p 2 F E S A B)
    (M : ℝ) {J d : ℕ → ℝ} {w : ℝ} (hd : ∀ᶠ j in atTop, 0≤w*d j)
    (hb : ∀ᶠ k : ℕ in atTop, ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ C D U V W : Set (Space (m+2)),
        PR.Solid C → PR.Solid D → PR.Solid U → PR.Solid V → PR.Solid W →
        (∀ p, supVal U p-supVal V p =
          max (min (supVal (B j) p-supVal (A j) p) (k*supVal (S j) p)) (-(k*supVal (S j) p))) →
        (∀ p, supVal C p-supVal D p =
          max (supVal (B j) p-supVal (A j) p-k*supVal (S j) p) 0) →
        (∀ p, supVal U p-supVal W p =
          max (supVal (A j) p-supVal (B j) p-k*supVal (S j) p) 0) →
        0≤BBC.M (S j) D C → 0≤BBC.M (S j) W U →
        J j ≤ (M*(BBC.M (S j) D C + BBC.M (S j) W U)+r j) +
          (w*d j)*Real.sqrt (OQ.Q (S j) V U)) :
    ∃ t q : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 E) ∧
    ∀ᶠ k in atTop, ∃ u v : ℕ → ℝ, Tendsto u atTop (𝓝 (t k)) ∧
      Tendsto v atTop (𝓝 (q k)) ∧
      ∀ᶠ j in atTop, J j ≤ u j + (w*d j)*Real.sqrt (v j) := by
  obtain ⟨t,q,ht,hq,hcut⟩ := tests hk hi hf h M
  refine ⟨t,q,ht,hq,?_⟩
  filter_upwards [hcut,hb] with k hk' hb'
  obtain ⟨u,v,hu,hv,he⟩ := hk'
  obtain ⟨r,hr,hg⟩ := hb'
  have hsum := hu.add hr
  rw [add_zero] at hsum
  refine ⟨_,v,hsum,hv,?_⟩
  filter_upwards [hg,hd] with j hj hd'
  obtain ⟨C,D,U,V,W,hc,hD,hU,hV,hw,hf',hp,hn,h₁,h₂,hu',hv'⟩ := he j
  have hle := hj C D U V W hc hD hU hV hw hf' hp hn h₁ h₂
  rw [hu'] at hle
  exact hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv') hd'))

end Planar.BEU
