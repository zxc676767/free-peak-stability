import NIBase

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable [Finite ι]

/-- A feasible face of a finite system determines all maximizing
functionals locally. Enlarging away from that face must stay feasible
for a short time, since all the other inequalities are strict. -/
theorem extrapolate (hx : x∈cell L h)
    (he : ∀ i, L i x=h i → L i y=h i) :
    ∃ t>(0:ℝ), x+t • (x-y) ∈ cell L h := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, L i (x+t • (x-y)) ≤ h i := by
    refine eventually_all.mpr fun i => ?_
    rcases (hx i).eq_or_lt with hi|hi
    · exact Eventually.of_forall fun t => by
        rw [map_add,map_smul,map_sub,hi,he i hi,sub_self,smul_zero,add_zero]
    have hc : Continuous (fun t : ℝ => L i (x+t • (x-y))) := by fun_prop
    have hu := (hc.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)
    exact (hu.tendsto.eventually_lt_const (show L i (x+(0:ℝ) • (x-y)) < h i by simpa using hi)).mono
      fun _ hu => hu.le
  exact (eventually_mem_nhdsWithin.and ht).exists

theorem by_faces {A : Set (Space n)} (hk : IsCompact (cell L h))
    (ha : IsCompact A) (ca : Convex ℝ A)
    (hv : ∀ x∈cell L h, ∃ y∈A, ∀ i, L i x=h i → L i y=h i) :
    cell L h ⊆ A := by
  intro x hx
  by_contra he
  obtain ⟨f,c,hf,hg⟩ := geometric_hahn_banach_point_closed ca ha.isClosed he
  obtain ⟨z,hz,hm⟩ := hk.exists_isMinOn ⟨x,hx⟩ f.continuous.continuousOn
  obtain ⟨y,hy,hh⟩ := hv z hz
  obtain ⟨t,ht,hs⟩ := extrapolate hz hh
  have h₁ : f z ≤ f (z+t • (z-y)) := hm hs
  have h₂ := (hm hx).trans_lt (hf.trans (hg y hy))
  rw [map_add,map_smul,map_sub,smul_eq_mul] at h₁
  exact (not_lt.mpr h₁) (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht (sub_neg.mpr h₂)))

end Planar.NI
