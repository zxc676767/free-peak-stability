import BENSurface
import BEMAtoms
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEN
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

variable {f g : Dual (m+2) → ℝ} {p q : Dual (m+2)} {S : Finset (Dual (m+2))}
open BEM
variable {ι κ : Type} [Fintype ι] [Fintype κ] {l : ι → Dual (m+2)}
    {v : κ → Dual (m+2)} {b : ι → ℝ} {c : κ → ℝ}
variable {μ α w : ι → ℝ} {a' b' d : κ → ℝ} {M τ : ℝ}

omit [Fintype ι] in
theorem unit (hk : PR.Solid K) (hf : BCW.Facets K l (fun _ => 1) μ) (i : ι) :
    supVal K (l i)=1 := by
  obtain ⟨he,q,_,_,_,_,hq,hs,_⟩ := hf
  exact BCN.support hk he hq hs i

omit [Fintype ι] in
theorem extend (hf : BCW.Facets K l (fun _ => 1) μ)
    (hm : 0≤M) (ha : ∀ i, |α i|≤M) :
    ∃ u : Dual (m+2) → ℝ, (∀ i,u (l i)=α i) ∧ ∀ p,|u p|≤M := by
  obtain ⟨_,q,_,_,_,_,hq,hs,_⟩ := hf
  have hl : Function.Injective l := by
    intro i j he
    by_contra h
    have hh := hs i j (Ne.symm h)
    rw [←he,hq] at hh
    exact (lt_irrefl _ hh)
  refine ⟨Function.extend l α 0,hl.extend_apply α 0,fun p => ?_⟩
  by_cases hp : ∃ i,l i=p
  · obtain ⟨i,rfl⟩ := hp
    rw [hl.extend_apply]
    exact ha i
  rw [Function.extend_apply' _ _ _ hp]
  simpa using hm

theorem weights (hk : PR.Solid K) (hf : BCW.Facets K l (fun _ => 1) μ)
    (H : Atoms K X v a' b' d) (f : Dual (m+2) → ℝ) :
    ∑ i, μ i*f (l i)=∑ i,a' i*f (v i) :=
  surface hk (unit hk hf) H.norm (fun _ hy => (facets hk hf hy).symm.trans (H.left _ hy)) f

theorem transport (hk : PR.Solid K) (hf : BCW.Facets K l (fun _ => 1) μ)
    (hx : PR.Solid X) (hu : BCW.Facets X l w (fun i => (1-τ*α i)*μ i))
    (H : Atoms K X v a' b' d) (u : Dual (m+2) → ℝ) (he : ∀ i,u (l i)=α i) (j : κ) :
    b' j=(1-τ*u (v j))*a' j := by
  let f := fun p => if p=v j then (1:ℝ) else 0
  have h₁ := surface hk (unit hk hf) H.norm (b:=fun i => (1-τ*α i)*μ i) (c:=b')
    (fun _ hy => (facets hx hu hy).symm.trans (H.right _ hy)) f
  have h₂ := weights hk hf H (fun p => (1-τ*u p)*f p)
  have hs : ∑ i,b' i*f (v i)=∑ i,a' i*((1-τ*u (v i))*f (v i)) := by
    rw [←h₁,←h₂]
    exact Finset.sum_congr rfl fun i _ => by rw [he];ring
  simpa [f,H.injective.eq_iff,mul_ite,mul_comm] using hs

end Planar.BEN
