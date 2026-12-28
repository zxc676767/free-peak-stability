import BENHat
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEN
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

variable {f g : Dual (m+2) → ℝ} {p q : Dual (m+2)} {S : Finset (Dual (m+2))}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {l : ι → Dual (m+2)}
    {v : κ → Dual (m+2)} {b : ι → ℝ} {c : κ → ℝ}

theorem surface (hk : PR.Solid K) (hl : ∀ i,supVal K (l i)=1) (hv : ∀ i,supVal K (v i)=1)
    (he : ∀ A : Set (Space (m+2)), PR.Solid A →
      ∑ i,b i*supVal A (l i)=∑ i,c i*supVal A (v i)) (f : Dual (m+2) → ℝ) :
    ∑ i,b i*f (l i)=∑ i,c i*f (v i) := by
  let S := Finset.univ.image l ∪ Finset.univ.image v
  have hs : ∀ p∈S, supVal K p=1 := by
    simp only [S, Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact hl i
    · exact hv i
  obtain ⟨g,⟨A,B,ha,hb,hg⟩,hh⟩ := interpolate hk hs f
  have h₁ (i) : f (l i)=supVal B (l i)-supVal A (l i) :=
    (hh (l i) (by simp [S])).symm.trans (hg _)
  have h₂ (i) : f (v i)=supVal B (v i)-supVal A (v i) :=
    (hh (v i) (by simp [S])).symm.trans (hg _)
  simp_rw [h₁,h₂,mul_sub,Finset.sum_sub_distrib,he A ha,he B hb]

end Planar.BEN
