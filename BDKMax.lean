import BDKSimplex
import BDKCont
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDK
open Dimension NI
variable {n : ℕ} {ι : Type} [Fintype ι]
  {l : ι → Space (n+1) →L[ℝ] ℝ} {h b μ : ι → ℝ}
  {p : Space (n+1)} {L : ℝ}

theorem largest (hk : PR.Solid (cell l b)) (hp : ∀ i, l i p<b i)
    (hf : ∀ i, Facet l b i) (hm : ∀ i, 0<μ i) (hbal : ∀ x, ∑ i, μ i*l i x=0) :
    ∃ h : ι → ℝ, h∈simplex μ ∧ 0<volume.real (cell l h) ∧
      IsMaxOn (fun w => volume.real (cell l w)) (simplex μ) h := by
  obtain ⟨x,hx⟩ := exists_ne (0:Space (n+1))
  obtain ⟨i,_⟩ := NI.positive_row (compact_any hk.compact hp (0:ι → ℝ))
    (fun _ => le_rfl) hx
  have hc : 0<bill μ b := by
    rw [←bill_off hbal b p]
    exact Finset.sum_pos (fun j _ => mul_pos (hm j) (sub_pos.mpr (hp j)))
      ⟨i,Finset.mem_univ _⟩
  have hu := feasible hbal hp hc
  obtain ⟨h,hh,hmax⟩ := (compact hm).exists_isMaxOn ⟨_,hu⟩
    (cont hk.compact hp hf).continuousOn
  refine ⟨h,hh,lt_of_lt_of_le ?_ (hmax hu),hmax⟩
  dsimp only
  rw [vol_scale _ _ _ (inv_pos.mpr hc)]
  exact mul_pos (pow_pos (inv_pos.mpr hc) _) hk.pos

theorem optimal (hbal : ∀ x, ∑ i, μ i*l i x=0)
    (hmax : IsMaxOn (fun w => volume.real (cell l w)) (simplex μ) h)
    (hp : ∀ i, l i p<b i) (hc : 0<bill μ b) :
    volume.real (cell l b) ≤ (bill μ b)^(n+1)*volume.real (cell l h) := by
  have hu := hmax (feasible hbal hp hc)
  change volume.real (cell l ((bill μ b)⁻¹ • off l b p)) ≤ volume.real (cell l h) at hu
  rwa [vol_scale _ _ _ (inv_pos.mpr hc),inv_pow,inv_mul_le_iff₀ (pow_pos hc _)] at hu

end Planar.BDK
