import BEFPad
import BEFBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEF
open Dimension NP NJ OQ
variable {n : ℕ} {l : Dual (n+1)} {A B : Set (Space (n+1))}
  {X Y : Set (Space n)} {t : ℝ}

theorem summand_poly (hx : Summand X) (hy : Summand Y) :
    ∃ P : Polynomial ℝ, P.natDegree≤n ∧ ∀ t≥0, P.eval t=volume.real (X+t • Y) := by
  have hs (j) := OU.positive_polynomial (pad_solid hx j) (pad_solid hy j)
  choose P hd h₀ he using hs
  have ht (t : ℝ) (ht : t∈Ici (0:ℝ)) :
      Tendsto (fun j => (P j).eval t) atTop (𝓝 (volume.real (X+t • Y))) := by
    refine (pad_volume hx hy ht).congr (fun j => ?_)
    rcases (show 0≤t from ht).eq_or_lt with rfl|h
    · rw [Set.zero_smul_set (pad_solid hy j).nonempty,add_zero,
        ←Polynomial.coeff_zero_eq_eval_zero,h₀]
    rw [he j _ h.le,OU.positive_volume (pad_solid hx j) (pad_solid hy j) h]
  obtain ⟨Q,hQ,hj⟩ := OQ.jet_exists (g:=fun t => volume.real (X+t • Y))
    (Ici_infinite (0:ℝ)) hd ht
  exact ⟨Q,hQ,fun t h => tendsto_nhds_unique
    (hj (fun _ => t) t tendsto_const_nhds).1 (ht t h)⟩

theorem polynomial (ha : PR.Solid A) (hb : PR.Solid B) (F : NN.Frame l) :
    ∃ P : Polynomial ℝ, P.natDegree≤n ∧ ∀ t≥0, P.eval t=mass (A+t • B) F := by
  obtain ⟨Q,hQ,he⟩ := summand_poly (section_info ha F) (section_info hb F)
  refine ⟨Polynomial.C F.jac⁻¹ * Q,(Polynomial.natDegree_C_mul_le ..).trans hQ,?_⟩
  intro t ht
  rw [Polynomial.eval_mul,Polynomial.eval_C,mass,section_add ha hb ht,he _ ht,
    div_eq_inv_mul]

end Planar.BEF
