import BETBase
import BEMFacet
import IACHull
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEV
open Dimension ND NP NJ OP
variable {n : ℕ} {K : Set (Space (n+2))}
  {ι : Type} [Fintype ι] {l : ι → Dual (n+2)} {m : ι → ℝ}

private theorem expand {α : Type} [Finite α] (u : α → ℝ) (hu : ∀ j, u j < 1) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, (1+t)*u j < 1 := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, (1+t)*u j < 1 := by
    refine eventually_all.mpr fun j => ?_
    have hc : Continuous (fun t : ℝ => (1+t)*u j) := by fun_prop
    exact (hc.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto.eventually_lt_const
      (show (1+0)*u j < 1 by simpa using hu j)
  exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and he).exists

/-- A regular radial direction touches at least one defining hyperplane.
Uniqueness of the supporting covector identifies its normalized row. -/
theorem normal (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : BCW.Facets K l (fun _ => 1) m) :
    ∀ᵐ ω ∂σ (n+2), ∃ i, nu K 0 ω = l i := by
  filter_upwards [unique_nu hk hi] with ω hω
  have hu : OP.Unique K ω.1 (nu K 0 ω) := by
    simpa only [one_smul] using hω 1 zero_lt_one
  let y := reach K ω.1 • ω.1
  have hy : y∈K := (ray hk hi hu.1.nz).2
  have hg := (gauge_good hk hi hu.1.nz).ne'
  have he : nu K 0 ω y = 1 := by
    unfold y
    rw [map_smul,smul_eq_mul,hu.1.eq,reach,inv_mul_cancel₀ hg]
  have ht : ∃ i, l i y = 1 := by
    by_contra! hh
    obtain ⟨t,ht,ht'⟩ := expand (fun j => l j y) (fun j =>
      ((hf.1 y).mp hy j).lt_of_ne (hh j))
    have hy' : (1+t) • y ∈ K := by
      refine (hf.1 _).mpr fun j => ?_
      rw [map_smul,smul_eq_mul]
      exact (ht' j).le
    have hz := (sup_mem hk hy' (nu K 0 ω)).trans_eq hu.1.support
    rw [map_smul,smul_eq_mul,he,mul_one] at hz
    exact not_le.mpr (lt_add_of_pos_right _ ht) hz
  obtain ⟨i,hi'⟩ := ht
  obtain ⟨hK,_,_,_,_,_,hq,hr,_⟩ := hf
  refine ⟨i,(hu.2 _ ⟨hu.1.nz,BCN.support hk hK hq hr i,?_⟩).symm⟩
  unfold y at hi'
  rw [map_smul,smul_eq_mul,reach] at hi'
  apply mul_left_cancel₀ (inv_ne_zero hg)
  rw [hi',inv_mul_cancel₀ hg]

/-- Adjoining a point just beyond the relative interior of one facet
changes the support on this row only. -/
theorem isolate (hk : PR.Solid K) (hf : BCW.Facets K l (fun _ => 1) m) (i : ι) :
    ∃ (B : Set (Space (n+2))) (r : ℝ), PR.Solid B ∧ 0 < r ∧
      ∀ j, supVal B (l j)-supVal K (l j) = if j=i then r else 0 := by
  obtain ⟨hK,q,_,_,_,_,hq,hr,_⟩ := hf
  obtain ⟨t,ht,ht'⟩ := expand (fun j : {j // j≠i} => l j.val (q i))
    (fun j => hr i j.val j.property)
  refine ⟨_,t,IAC.solid hk ((1+t) • q i),ht,fun j => ?_⟩
  rw [IAC.sup_upper hk,BCN.support hk hK hq hr j,map_smul,smul_eq_mul]
  by_cases hji : j=i
  · subst j
    rw [hq,mul_one,max_eq_right (le_add_of_nonneg_right ht.le),if_pos rfl,add_sub_cancel_left]
  rw [max_eq_left (ht' ⟨j,hji⟩).le,sub_self,if_neg hji]

end Planar.BEV
