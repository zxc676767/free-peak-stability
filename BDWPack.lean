import BDWSector
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}


omit [Fintype ι] in
theorem apart (hh : ∀ i,0≤h i) (ht : 0<t) (hd : 0<δ) :
    Pairwise (Disjoint on fun i => narrow l h b a δ i t) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  obtain ⟨_,hi,hbi,r,he,hr⟩ := sector hh ht hd hi
  obtain ⟨_,hj,hbj,s,hf,hs⟩ := sector hh ht hd hj
  have h₁ := hr j hij.symm
  have h₂ := hs i hij
  rw [hf,hj,zero_add] at h₁
  rw [he,hi,zero_add] at h₂
  rcases le_total r s with h|h
  · exact (not_lt.mpr (mul_le_mul_of_nonpos_right h (mul_neg_of_pos_of_neg ht hbi).le)) h₂
  exact (not_lt.mpr (mul_le_mul_of_nonpos_right h (mul_neg_of_pos_of_neg ht hbj).le)) h₁

theorem packing (hk : IsCompact K) (hf : Facets K l h m) (hz : 0∈K)
    (ht : 0<t) (hd : 0<δ) (hc : IsCompact (trial l h b t)) (a : ι → ℝ) :
    ∑ i,volume.real (narrow l h b a δ i t) ≤
      volume.real ((trial l h b t ∩ body l h a t) \ body l h b t) :=
  layer (hc.inter (compact hk hf a t)) (fun i => (narrow_compact hk hf b a δ i t).measurableSet)
    (fun _ _ hx => (sector (heights hf hz) ht hd hx).1) (apart (heights hf hz) ht hd)

end Planar.BDW
