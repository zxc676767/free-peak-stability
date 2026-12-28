import BBFTube

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCF
open Dimension ND NP NJ BAP
variable {n : ℕ} {ι : Type*} {r t : ℝ}


def face (K : Set (Space (n+1))) (l : Dual (n+1)) (h : ℝ) :=
  {x ∈ K | l x=h}

def tangential (e : NI.Chart n) (A : Set (Space (n+1))) :=
  (fun x => (e x).2) '' A

/-- Open region where face `i` uniquely minimizes the slack normalized
at the common inner point. Other inequalities must be strict. -/
def zone (l : ι → Dual (n+1)) (h : ι → ℝ) (a : Space (n+1)) (i : ι) :=
  {x : Space (n+1) | ∀ j, j ≠ i →
    (h i-l i x)/(h i-l i a)<(h j-l j x)/(h j-l j a) ∧ l j x<h j}

theorem zone_open [Finite ι] (l : ι → Dual (n+1)) (h : ι → ℝ) (a : Space (n+1)) (i : ι) :
    IsOpen (zone l h a i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i →
    (h i-l i y)/(h i-l i a)<(h j-l j y)/(h j-l j a) ∧ l j y<h j
  apply eventually_all.mpr
  intro j
  by_cases he : j=i
  · exact Eventually.of_forall (fun _ f => False.elim (f he))
  have h₁ : ∀ᶠ y in 𝓝 x, (h i-l i y)/(h i-l i a)<(h j-l j y)/(h j-l j a) :=
    (isOpen_lt ((continuous_const.sub (l i).continuous).div_const _)
      ((continuous_const.sub (l j).continuous).div_const _)).mem_nhds (hx j he).1
  have h₂ := ((l j).continuous.tendsto x).eventually_lt_const (hx j he).2
  exact (h₁.and h₂).mono (fun _ hy _ => hy)

theorem zone_disjoint (l : ι → Dual (n+1)) (h : ι → ℝ) (a : Space (n+1))
    {i j : ι} (hij : i≠j) : Disjoint (zone l h a i) (zone l h a j) :=
  Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge (hx j hij.symm).1.le (hy i hij).1

variable {K : Set (Space (n+1))} {l : ι → Dual (n+1)} {h : ι → ℝ}
  {a x : Space (n+1)} {q : ι → Space (n+1)} {i j : ι}
  {e : ι → NI.Chart n} {z : ι → ℝ}

theorem tangential_eq {e₀ : NI.Chart n} {l₀ : Dual (n+1)} {b : ℝ}
    (he : ∀ x, (e₀ x).1=l₀ x) :
    tangential e₀ (face K l₀ b) = BBF.surface K e₀ b := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hb⟩,rfl⟩
    change e₀.symm (b,(e₀ x).2) ∈ K
    rw [←hb,←he,Prod.mk.eta,e₀.symm_apply_apply]
    exact hx
  intro hy
  refine ⟨e₀.symm (b,y),⟨hy,?_⟩,?_⟩
  · rw [←he,e₀.apply_symm_apply]
  simp

end Planar.BCF