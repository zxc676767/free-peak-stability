import BCLCost
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCS
open Dimension NP YH ICZ BCL
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β P C : ℝ}
  {l : ι → Dual (n+1)} {h g m N y : ι → ℝ} {x : Space (n+1)}


def box (P : ℝ) (N : ι → ℝ) (C : ℝ) :=
  univ.pi (fun i => Icc (-(C/N i)) (C/P))

omit [Fintype ι] in
theorem box_compact (P : ℝ) (N : ι → ℝ) (C : ℝ) : IsCompact (box P N C) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem bounded (hp : 0<P) (hn : ∀ i, 0<N i) (hy : cost P N 1 y ≤ C) :
    y∈box P N C := by
  have h₀ (i : ι) : 0≤charge P (N i) (y i) :=
    add_nonneg (mul_nonneg (le_max_right _ _) hp.le)
      (mul_nonneg (le_max_right _ _) (hn i).le)
  simp only [cost,Pi.one_apply,one_mul] at hy
  intro i _
  have hb := (Finset.single_le_sum (f:=fun j => charge P (N j) (y j))
    (fun j _ => h₀ j) (Finset.mem_univ i)).trans hy
  have h₁ := charge_bound (show P∈Icc (-(N i)) P from
    ⟨(neg_nonpos.mpr (hn i).le).trans hp.le,le_rfl⟩) (y i)
  have h₂ := charge_bound (show -N i∈Icc (-(N i)) P from
    ⟨le_rfl,(neg_nonpos.mpr (hn i).le).trans hp.le⟩) (y i)
  refine ⟨?_,(le_div_iff₀ hp).mpr (by linarith only [h₁,hb])⟩
  rw [neg_le,le_div_iff₀ (hn i)]
  linarith only [h₂,hb]

/-- Minimize the positive asymmetric gauge on any translate of a closed
linear subspace. Coordinates with zero mass will be identically
zero in the weighted residual vector. -/
theorem base_minimum (hp : 0<P) (hn : ∀ i, 0<N i)
    (V : Submodule ℝ (ι → ℝ)) (g : ι → ℝ) :
    ∃ y, g-y∈V ∧ ∀ v, g-v∈V → cost P N 1 y ≤ cost P N 1 v := by
  let C := cost P N 1 g
  let K := box P N C ∩ {u | g-u∈V}
  have hK : IsCompact K := (box_compact P N C).inter_right
    (V.closed_of_finiteDimensional.preimage (continuous_const.sub continuous_id))
  have hg : g∈K := ⟨bounded hp hn le_rfl,by simp⟩
  obtain ⟨y,hy,he⟩ := hK.exists_isMinOn ⟨g,hg⟩ (cost_continuous P N 1).continuousOn
  refine ⟨y,hy.2,?_⟩
  intro v hv
  rcases le_total (cost P N 1 v) C with hh|hh
  · exact he ⟨bounded hp hn hh,hv⟩
  exact (he hg).trans hh

end Planar.BCS
