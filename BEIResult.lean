import BEIAlign
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEI
open Dimension NI ND NP NJ ON OQ
variable {m : ℕ} {K A X : Set (Space (m+2))} {M τ t R : ℝ}
  {U V : ℕ → Set (Space (m+2))}

variable {ι : ℕ → Type} [∀ j, Fintype (ι j)]
  {l : ∀ j, ι j → Dual (m+2)} {μ α w : ∀ j, ι j → ℝ} {T : ℕ → ℝ}

/-- Simultaneous discrete Minkowski solutions for moving facet systems.
The index types and the normal sets may vary with j. -/
theorem perturb (hk : PR.Solid K) (hi : 0∈interior K)
    (hu : ∀ j, PR.Solid (U j)) (ha : Near K U) (h₁ : ∀ j, volume.real (U j)=1)
    (hf : ∀ j, BCW.Facets (U j) (l j) (fun _ => 1) (μ j))
    (ham : ∀ j i, |α j i|≤M) (hb : ∀ j, ∑ i, μ j i*α j i=0)
    (hc : ∀ j x, ∑ i, μ j i*α j i*l j i x=0)
    (ht : ∀ j, 0≤T j) (hm : 0≤M) (hs : ∀ j, T j*M≤1/2)
    (hT : Tendsto T atTop (𝓝 0)) :
    ∃ (X : ℕ → Set (Space (m+2))) (w : ∀ j, ι j → ℝ),
      Near K X ∧ ∀ j, PR.Solid (X j) ∧ 0∈interior (X j) ∧
        BCW.Facets (X j) (l j) (w j) (fun i => (1-T j*α j i)*μ j i) ∧
        BEH.Bounds ((m+2:ℕ):ℝ) (T j*M) (volume.real (X j))
          (BEM.lin (U j) (X j)/((m+2:ℕ):ℝ)) := by
  choose V w hv hz hg hq using fun j =>
    BEH.perturb (hu j) (h₁ j) (hf j) (ham j) (hb j) (hc j) (ht j) hm (hs j)
  have he := hT.mul_const M
  rw [zero_mul] at he
  obtain ⟨hw,hl,_⟩ := BEH.limits he (Eventually.of_forall hq)
  obtain ⟨p,hp⟩ := align hk hu hv ha h₁ (fun j => interior_subset (hz j)) hw hl
  let q := fun j => if 0∈interior (center (V j) (p j)) then p j else 0
  have hq' : ∀ᶠ j in atTop, q j=p j := by
    filter_upwards [MD.inside hk.compact hk.nonempty
      (fun j => OP.center_body (hv j) (p j)) hp isCompact_singleton
      (singleton_subset_iff.mpr hi)] with j hj
    exact if_pos (hj (mem_singleton 0))
  refine ⟨fun j => center (V j) (q j),fun j => off (l j) (w j) (q j),?_,?_⟩
  · unfold Near at hp ⊢
    exact hp.congr' (hq'.mono (fun j hj => by simp only [hj]))
  intro j
  have hx := OP.center_body (hv j) (q j)
  have h₀ : 0∈interior (center (V j) (q j)) := by
    unfold q
    split
    · assumption
    simpa [NJ.center] using hz j
  have hf' : BCW.Facets (center (V j) (q j)) (l j) (off (l j) (w j) (q j))
      (fun i => (1-T j*α j i)*μ j i) := by
    rw [center_eq]
    exact BEG.translate (hg j) (q j)
  exact ⟨hx,h₀,hf',BEH.estimate (hu j) (h₁ j) (hf j) hx (interior_subset h₀) hf'
    (ham j) (hb j) (ht j) hm (hs j)⟩

end Planar.BEI
