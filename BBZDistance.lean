import BBZCap
import BLRealize
import FPBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.BBZ
open Dimension ND
variable {n : ℕ} {s A : ℝ} {F : ℝ → Space n → ℝ}

/-- A lower bound uniform over comparison sequences passes through the free
peak infimum. The infimum need not be attained at any positive scale. -/
theorem distance (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (h : ∀ D : ℕ → ℝ, (∀ j, 0<D j) → Tendsto D atTop (𝓝 0) →
      ∀ (H : ℕ → Space n → ℝ) (C : ℝ),
      (∀ᶠ j in atTop, Law s (H j) ∧ BL.mean (H j)=Center.mu n s) →
      (∀ᶠ j in atTop, BL.tv (F (D j)) (H j) ≤ C*D j) → A≤C) :
    ∀ c : ℝ, c<A → ∀ᶠ d in 𝓝[>] (0:ℝ), c*d ≤ FP.dist s (F d) := by
  intro c hc
  by_contra hb
  obtain ⟨D,hD,hb'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hb).and_eventually eventually_mem_nhdsWithin)
  obtain ⟨g,hg,_,hm,_⟩ := (BL.endpoints hn hs zero_lt_one).2
  have hw (j : ℕ) : ∃ q, Law s q ∧ BL.mean q=Center.mu n s ∧
      BL.tv (F (D j)) q < c*D j := by
    by_contra! hq
    apply (hb' j).1
    unfold FP.dist
    refine le_csInf ⟨_,g,hg,hm,rfl⟩ ?_
    rintro _ ⟨q,h₁,h₂,rfl⟩
    exact hq q h₁ h₂
  choose H hH hM hTV using hw
  exact (not_le.mpr hc) (h D (fun j => (hb' j).2) (hD.mono_right nhdsWithin_le_nhds) H c
    (Eventually.of_forall fun j => ⟨hH j,hM j⟩) (Eventually.of_forall fun j => (hTV j).le))

end Planar.BBZ

