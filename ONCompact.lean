import ONData

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

variable {m : ℕ} {U V : ℕ → Set (Space (m+2))} {δ : ℕ → ℝ}

def Samples (U V : ℕ → Set (Space (m+2))) (δ : ℕ → ℝ) :=
  ∀ t∈Icc (0:ℝ) 1, ∃ M : ℝ, ∀ j, |volume.real (segment (U j) (V j) t)-1|≤M*δ j^2

/-- The sequence need not have a common face lattice or even a common
number of vertices. The limiting formulas hold at moving evaluation
points, including approaches to the endpoints from within the segment. -/
theorem compact (G : ∀ j, Data (U j) (V j)) (hδ : ∀ j, 0<δ j)
    (h₀ : Tendsto δ atTop (𝓝 0)) (hs : Samples U V δ) :
    ∃ (φ : ℕ → ℕ) (Q : Polynomial ℝ), StrictMono φ ∧ Q.natDegree≤m+2 ∧
      Jet (fun j => rescale (δ (φ j)) (G (φ j)).P) Q ∧
      ∀ (f : ℕ → ℝ) (t : ℝ), Tendsto f atTop (𝓝 t) →
        (∀ᶠ j in atTop, f j∈Ioo (0:ℝ) 1) →
        Tendsto (fun j =>
          (volume.real (segment (U (φ j)) (V (φ j)) (f j))-1)/δ (φ j)^2)
            atTop (𝓝 (Q.eval t)) ∧
        Tendsto (fun j => (G (φ j)).first (δ (φ j)) (f j)/δ (φ j)) atTop
          (𝓝 (Q.derivative.eval t/((m+2:ℕ):ℝ))) ∧
        Tendsto (fun j => (G (φ j)).energy (δ (φ j)) (f j)) atTop
          (𝓝 (-Q.derivative.derivative.eval t/(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)))) := by
  have hl : Limited (fun j => rescale (δ j) (G j).P) (Icc (0:ℝ) 1) := by
    intro t ht
    obtain ⟨M,hM⟩ := hs t ht
    refine ⟨M,fun j => ?_⟩
    rw [rescale_eval,(G j).path _ ht,abs_div,abs_of_nonneg (sq_nonneg (δ j))]
    exact (div_le_iff₀ (sq_pos_of_pos (hδ j))).mpr (hM j)
  obtain ⟨φ,Q,hφ,hQ,hj⟩ := extract (Icc_infinite zero_lt_one) hl
    (fun j => rescale_degree (G j).deg (δ j))
  refine ⟨φ,Q,hφ,hQ,hj,?_⟩
  intro f t hf hu
  obtain ⟨_,hm,he⟩ := norm_limit (P:=fun j => (G (φ j)).P)
    (δ:=fun j => δ (φ j)) m (fun j => hδ _) (h₀.comp hφ.tendsto_atTop) hj hf
  refine ⟨(hj f t hf).1.congr' ?_,hm.congr' ?_,he.congr' ?_⟩
  · filter_upwards [hu] with j ht
    rw [Function.comp_apply,rescale_eval,(G (φ j)).path _ (Ioo_subset_Icc_self ht)]
  · filter_upwards [hu] with j ht
    rw [(G (φ j)).first_eq _ ht,div_div, sq]
  filter_upwards [hu] with j ht
  rw [(G (φ j)).energy_eq _ ht]

end Planar.ON
