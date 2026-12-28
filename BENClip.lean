import BENTail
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
variable {U V : Set (Space (m+2))} {k : ℝ}

theorem clip (hk : PR.Solid K) (hv : volume.real K=1)
    (hf : BCW.Facets K l (fun _ => 1) μ) (ha : ∀ i, |α i|≤M) (ht : 0≤k)
    (hc : PR.Solid C) (hd : PR.Solid D) (hu : PR.Solid U) (hw : PR.Solid W)
    (h₁ : ∀ p,supVal U p-supVal V p =
      max (min (supVal B p-supVal A p) (k*supVal K p)) (-(k*supVal K p)))
    (h₂ : ∀ p,supVal C p-supVal D p = max (supVal B p-supVal A p-k*supVal K p) 0)
    (h₃ : ∀ p,supVal U p-supVal W p = max (supVal A p-supVal B p-k*supVal K p) 0) :
    ∑ i,μ i*α i*(supVal B (l i)-supVal A (l i)) ≤
      M*((m+2:ℕ):ℝ)*(BBC.M K D C+BBC.M K W U) +
      ∑ i,μ i*α i*(supVal U (l i)-supVal V (l i)) := by
  rw [mul_assoc M,mul_add,←linear_integral hk hv hf hd hc,←linear_integral hk hv hf hw hu,
    ←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h₁,h₂,h₃,unit hk hf,mul_one]
  linarith only [mul_le_mul_of_nonneg_left (row ht (ha i) (supVal B (l i)) (supVal A (l i)))
    (BCW.weights hf i)]

end Planar.BEN
