import PCStrip
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NI NN
variable [Fintype ι] {P : ι → Dual (m+1)} {u₀ : Space (m+1)}

theorem uniform_face (hk : IsCompact (cell P h)) (hp : ∀ j, P j u₀<h j)
    (hi : ∀ i, Facet P h i) (hl : 0<l) (hr : 0<R) (he : 0<e) :
    ∃ c>0, ∀ᶠ τ in 𝓝[>] (0:ℝ),
      ∀ (A B : Set (Space (m+1))) (a b : ι → ℝ), IsCompact A → IsCompact B →
      (∀ i, Cap P h i A l R (a i)) → (∀ i, Cap P h i B l R (b i)) →
      (∃ i, τ*e≤|a i-b i|) → τ*c≤delta A B := by
  choose c hc hs using fun i => face_bound hk hp (hi i) hl hr he
  have ht : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i, d<c i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hc i))
  obtain ⟨d,hd,hd'⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0<d from self_mem_nhdsWithin).and ht).exists
  refine ⟨d,hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr hs] with τ hτ hτ' A B a b hA hB ha hb he'
  obtain ⟨i,hi'⟩ := he'
  refine (mul_le_mul_of_nonneg_left (hd' i).le (show 0<τ from hτ).le).trans ?_
  rcases le_total (b i) (a i) with hh|hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hi'
    exact hτ' i A B _ _ hA (ha i) (hb i).1 hi'
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hh)] at hi'
  rw [delta_symm]
  exact hτ' i B A _ _ hB (hb i) (ha i).1 hi'

end Planar.PC