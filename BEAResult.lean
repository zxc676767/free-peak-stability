import BEATranslate
import BEIAlign
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEA
open Dimension NP NJ OP
variable {m : ℕ} {s c ε M τ : ℝ} {K A B X : Set (Space (m+2))} {p : Space (m+2)}
    {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {μ α w : ι → ℝ}

variable {k : ℕ} {f : Dir (m+2) → ℝ} {E : ℝ}
    {P U V Z : ℕ → Set (Space (m+2))} {t : ℕ → ℝ}

theorem marked (hs : 0<1+((m+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (h : BDN.Marked K p k f E P U V) (ht : 0≤τ) (hm : τ*cap m s c≤1/2) (j : ℕ) :
    ∃ X, 0∈interior X ∧ Built s c (P j) (U j) (V j) X p (OQ.shrink j) (cap m s c) τ :=
  build (h.stage j).body (h.coupled.center j) (h.stage j).poly hs hc
    (U j) (V j) p (OQ.shrink j) ht hm

theorem uniform (hs : 0<1+((m+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (h : BDN.Marked K p k f E P U V) (ht : 0≤τ) (hm : τ*cap m s c≤1/2) :
    ∃ Z : ℕ → Set (Space (m+2)), ∀ j, 0∈interior (Z j) ∧
      Built s c (P j) (U j) (V j) (Z j) p (OQ.shrink j) (cap m s c) τ :=
  Classical.axiomOfChoice (marked hs hc h ht hm)

theorem varying (hs : 0<1+((m+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (h : BDN.Marked K p k f E P U V) (ht : ∀ j, 0≤t j) (hm : ∀ j, t j*cap m s c≤1/2) :
    ∃ Z : ℕ → Set (Space (m+2)), ∀ j, 0∈interior (Z j) ∧
      Built s c (P j) (U j) (V j) (Z j) p (OQ.shrink j) (cap m s c) (t j) :=
  Classical.axiomOfChoice (fun j => marked hs hc h (ht j) (hm j) j)

/-- The convergence of both geometric quantities persists after arbitrary
translations, including those chosen separately for each test. -/
theorem limits (h : BDN.Marked K p k f E P U V) (hm : 0≤M)
    (ht : Tendsto t atTop (𝓝[≥] (0:ℝ)))
    (hz : ∀ᶠ j in atTop, Built s c (P j) (U j) (V j) (Z j) p (OQ.shrink j) M (t j)) :
    Tendsto (fun j => volume.real (Z j)) atTop (𝓝 1) ∧
    Tendsto (fun j => BEM.lin (P j) (Z j)/((m+2:ℕ):ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun j => BEM.lin (P j) (Z j)/((m+2:ℕ):ℝ)-volume.real (Z j)) atTop (𝓝 0) := by
  have he : Tendsto (fun j => t j*M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_nhdsWithin_iff.mp ht).1.mul_const M
  apply BEH.limits (N:=((m+2:ℕ):ℝ)) he
  filter_upwards [hz,(tendsto_nhdsWithin_iff.mp ht).2,
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with j hj hj' hj''
  exact hj.bounds (h.stage j).body (h.stage j).unit hj' hm (le_of_lt hj'')

/-- Realize the price certificates by a single convergent sequence.
Translations restore the prescribed limit and preserve all test inequalities. -/
theorem sequence (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (h : BDN.Marked K p k f E P U V) (ht : ∀ j, 0<t j)
    (hlim : Tendsto t atTop (𝓝 0)) (hm : ∀ j, t j*cap m s c≤1/2) :
    ∃ X : ℕ → Set (Space (m+2)), OQ.Near K X ∧ ∀ j, 0∈interior (X j) ∧
      Built s c (P j) (U j) (V j) (X j) p (OQ.shrink j) (cap m s c) (t j) := by
  obtain ⟨Z,hz⟩ := varying hs hc h (fun j => (ht j).le) hm
  have ht' : Tendsto t atTop (𝓝[≥] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall (fun j => (ht j).le)⟩
  obtain ⟨hw,hl,_⟩ := limits h (cap_pos m s c).le ht' (Eventually.of_forall fun j => (hz j).2)
  obtain ⟨x,hx⟩ := BEI.align hk h.coupled.body (fun j => (hz j).2.1)
    h.coupled.nearA (fun j => (h.stage j).unit) (fun j => interior_subset (hz j).1) hw hl
  let q := fun j => if 0∈interior (NJ.center (Z j) (x j)) then x j else 0
  have he : ∀ᶠ j in atTop, q j=x j := by
    filter_upwards [MD.inside hk.compact hk.nonempty
      (fun j => OP.center_body (hz j).2.1 (x j)) hx isCompact_singleton
      (singleton_subset_iff.mpr hi)] with j hj
    exact if_pos (hj (mem_singleton 0))
  refine ⟨fun j => NJ.center (Z j) (q j),?_,fun j => ⟨?_,(hz j).2.center (q j)⟩⟩
  · unfold OQ.Near at hx ⊢
    exact hx.congr' (he.mono (fun j hj => by simp only [hj]))
  change 0∈interior (NJ.center (Z j) (q j))
  unfold q
  split
  · assumption
  simpa [NJ.center] using (hz j).1

end Planar.BEA
