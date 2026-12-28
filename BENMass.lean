import BENRows
import BDRPairing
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

theorem total (hk : PR.Solid K) (hv : volume.real K=1) (H : Atoms K X v a' b' d) :
    ∑ i,a' i=((m+2:ℕ):ℝ) := by
  have hh := H.left K hk
  simp only [H.norm,mul_one,(basis hk hk).1,hv] at hh
  exact hh.symm

theorem mixed_total (hk : PR.Solid K) (hv : volume.real K=1) (hx : PR.Solid X)
    (H : Atoms K X v a' b' d) :
    ∑ i,d i/((m+1:ℕ):ℝ)=lin K X/((m+2:ℕ):ℝ)*(∑ i,a' i) := by
  have hh := H.derivative K hk
  simp only [H.norm,mul_one,(basis hk hx).2] at hh
  rw [←Finset.sum_div,←hh,total hk hv H]
  field_simp

theorem bound (hk : PR.Solid K) (hf : BCW.Facets K l (fun _ => 1) μ)
    (hx : PR.Solid X) (hu : BCW.Facets X l w (fun i => (1-τ*α i)*μ i))
    (H : Atoms K X v a' b' d) (u : Dual (m+2) → ℝ) (he : ∀ i,u (l i)=α i) (i : κ) :
    (1-τ*u (v i))^(1/((m+1:ℕ):ℝ))*a' i ≤ d i/((m+1:ℕ):ℝ) := by
  have hp : (0:ℝ)<((m+1:ℕ):ℝ) := by positivity
  rcases (H.mass i).eq_or_lt with hi|hi
  · rw [←hi,mul_zero]
    exact div_nonneg (H.extra i) hp.le
  have hh := H.lower i hi
  rw [transport hk hf hx hu H u he,mul_div_cancel_right₀ _ hi.ne'] at hh
  exact (le_div_iff₀ hp).mpr (by linarith only [hh])

end Planar.BEN
