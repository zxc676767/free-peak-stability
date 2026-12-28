import BEWBill
import BEGResult
import ONFacet
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEX
open Dimension ND NI NP NJ OP
variable {n : ℕ} {K Y : Set (Space (n+2))}
  {ι : Type} [Fintype ι] {l : ι → Dual (n+2)} {m : ι → ℝ}
  {s c : ℝ} {p : Space (n+2)}

/-- A full-dimensional polytope with interior origin has a presentation
by essential rows normalized to unit support. -/
theorem facets (hk : PR.Solid K) (hi : 0∈interior K) (ht : ON.Polytope K) :
    ∃ (ι : Type) (_ : Fintype ι) (l : ι → Dual (n+2)) (m : ι → ℝ),
      BCW.Facets K l (fun _ => 1) m := by
  obtain ⟨κ,_,D,b,he⟩ := ht
  obtain ⟨ι,hι,L,h,he',hr⟩ := ON.minimal D b
  have hK : ∀ x, x∈K ↔ ∀ i, L i x ≤ h i := by
    rw [he,he']
    exact fun _ => Iff.rfl
  have hh (i : ι) : 0 < h i := by
    obtain ⟨x,hx,_⟩ := hr i
    have hu := (hK _).mp (interior_subset hi) i
    rw [map_zero] at hu
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => t • x) by fun_prop).continuousWithinAt
        (x:=0) (s:=Ioi 0) |>.tendsto
    obtain ⟨t,h₀,h₁⟩ := (eventually_mem_nhdsWithin.and
      (ht.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
    have hb := (hK _).mp h₁ i
    rw [map_smul,smul_eq_mul] at hb
    exact (mul_pos (show 0<t from h₀) (hu.trans_lt hx)).trans_le hb
  let l : ι → Dual (n+2) := fun i => (h i)⁻¹ • L i
  have heq (i : ι) (x : Space (n+2)) : l i x ≤ 1 ↔ L i x ≤ h i := by
    simp only [l,ContinuousLinearMap.smul_apply,smul_eq_mul,inv_mul_le_iff₀ (hh i),mul_one]
  refine ⟨ι,hι,l,BCW.facets_exist hk (fun x =>
    (hK x).trans (forall_congr' fun i => (heq i x).symm)) ?_⟩
  intro i
  obtain ⟨x,hx,hx'⟩ := hr i
  exact ⟨x,fun j hj => (heq j x).mpr (hx' j hj),
    lt_of_not_ge (fun hn => not_le.mpr hx ((heq i x).mp hn))⟩

omit [Fintype ι] in
theorem center (hf : BCW.Facets K l (fun _ => 1) m) (p : Space (n+2)) :
    BCW.Facets (NJ.center K p) l (fun i => 1-l i p) m := by
  rw [NJ.center_eq]
  exact BEG.translate hf p

theorem centered (hk : PR.Solid K) (hi : 0∈interior K) (ht : ON.Polytope K) (hp : p∈K) :
    ∃ (ι : Type) (_ : Fintype ι) (l : ι → Dual (n+2)) (m : ι → ℝ),
      BCW.Facets K l (fun _ => 1) m ∧ BCW.Facets (NJ.center K p) l (fun i => 1-l i p) m ∧
      (∀ i, 0≤1-l i p) ∧ ∀ i, 0<m i := by
  obtain ⟨ι,hι,l,m,hf⟩ := facets hk hi ht
  exact ⟨ι,hι,l,m,hf,center hf p,fun i => sub_nonneg.mpr ((hf.1 p).mp hp i),
    BCU.positive hk.compact hf⟩

end Planar.BEX
