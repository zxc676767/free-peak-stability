import BENMass
import BEHResult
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

theorem row (hk : 0≤k) (ha : |a|≤M) (x y : ℝ) :
    a*(x-y) ≤ M*(max (x-y-k) 0+max (y-x-k) 0)+a*max (min (x-y) k) (-k) := by
  rcases abs_le.mp ha with ⟨ha₁,ha₂⟩
  by_cases h : x-y≤k
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    rcases le_total (-k) (x-y) with hu|hu
    · rw [max_eq_left hu,max_eq_right (show y-x-k≤0 by linarith only [hu])]
      simp
    rw [max_eq_right hu,max_eq_left (show 0≤y-x-k by linarith only [hu])]
    linarith only [mul_le_mul_of_nonneg_right ha₁ (show 0≤y-x-k by linarith only [hu])]
  have hu := le_of_not_ge h
  rw [min_eq_right hu,max_eq_left (by linarith only [hk] : -k≤k),
    max_eq_left (sub_nonneg.mpr hu),max_eq_right (show y-x-k≤0 by linarith only [hk,hu])]
  linarith only [mul_le_mul_of_nonneg_right ha₂ (sub_nonneg.mpr hu)]

theorem linear_integral (hk : PR.Solid K) (hv : volume.real K=1)
    (hf : BCW.Facets K l (fun _ => 1) μ) (hy : PR.Solid Y) (hz : PR.Solid Z) :
    ∑ i,μ i*(supVal Z (l i)-supVal Y (l i))=((m+2:ℕ):ℝ)*BBC.M K Y Z := by
  simp_rw [mul_sub,Finset.sum_sub_distrib,←facets hk hf hy,←facets hk hf hz]
  rw [BBC.M,lin_diff hk hy hz,hv,mul_one,mul_div_cancel₀ _ (by positivity)]

end Planar.BEN
