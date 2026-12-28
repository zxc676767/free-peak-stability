import BDIBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDK
open Dimension NI
variable {n : ℕ} {ι : Type} [Fintype ι]
  {l : ι → Space (n+1) →L[ℝ] ℝ} {h b μ : ι → ℝ}
  {p : Space (n+1)} {L : ℝ}

def bill (μ h : ι → ℝ) := ∑ i, μ i*h i

def simplex (μ : ι → ℝ) := {h | (∀ i, 0≤h i) ∧ bill μ h=1}

theorem compact (hm : ∀ i, 0<μ i) : IsCompact (simplex μ) := by
  have hcl : IsClosed (simplex μ) := by
    have h₁ : IsClosed {h : ι → ℝ | ∀ i, 0≤h i} := by
      rw [setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hc : Continuous (bill μ) := by unfold bill; fun_prop
    exact h₁.inter (isClosed_eq hc continuous_const)
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a:=(0 : ι → ℝ)) (b:=fun i => (μ i)⁻¹)) hcl
  intro h hh
  refine ⟨hh.1,fun i => ?_⟩
  have hu := Finset.single_le_sum (f:=fun j => μ j*h j)
    (fun j _ => mul_nonneg (hm j).le (hh.1 j)) (Finset.mem_univ i)
  change h i≤(μ i)⁻¹
  rw [←one_div,le_div_iff₀ (hm i),mul_comm]
  exact hu.trans_eq hh.2

theorem bill_scale (μ h : ι → ℝ) (r : ℝ) : bill μ (r • h)=r*bill μ h := by
  simp only [bill,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem bill_off (hbal : ∀ x, ∑ i, μ i*l i x=0) (h : ι → ℝ) (q : Space (n+1)) :
    bill μ (off l h q)=bill μ h := by
  simp only [bill,off,mul_sub,Finset.sum_sub_distrib,hbal,sub_zero]

theorem feasible (hbal : ∀ x, ∑ i, μ i*l i x=0) (hp : ∀ i, l i p<h i)
    (hc : 0<bill μ h) :
    (bill μ h)⁻¹ • off l h p∈simplex μ := by
  refine ⟨fun i => (mul_pos (inv_pos.mpr hc) (sub_pos.mpr (hp i))).le,?_⟩
  rw [bill_scale,bill_off hbal,inv_mul_cancel₀ hc.ne']

omit [Fintype ι] in
theorem vol_scale (l : ι → Space (n+1) →L[ℝ] ℝ) (h : ι → ℝ)
    (p : Space (n+1)) (hL : 0<L) :
    volume.real (cell l (L • off l h p))=L^(n+1)*volume.real (cell l h) := by
  rw [cell_smul _ _ hL,smul_volume _ hL.le,off_cell,PR.vol_translate]

end Planar.BDK
