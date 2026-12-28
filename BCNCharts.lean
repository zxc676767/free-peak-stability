import NIChart
import BAPWindow
import NPNorm
import NPGap

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Classical Pointwise
namespace Planar.BCN
open Dimension NP BAP
variable {n : ℕ} {ι : Type*} {K : Set (Space (n+1))}
  {l : ι → Dual (n+1)} {h : ι → ℝ} {q : ι → Space (n+1)}

/-- Every presented supporting wall has the indicated support value. -/
theorem support (hK : PR.Solid K) (hk : ∀ x, x∈K ↔ ∀ i, l i x≤h i)
    (hq : ∀ i, l i (q i)=h i) (hs : ∀ i j, j≠i → l j (q i)<h j) (i : ι) :
    supVal K (l i)=h i := by
  obtain ⟨x,hx,he,_⟩ := sup_bound hK (l i)
  refine le_antisymm (he.trans_le ((hk x).mp hx i)) ?_
  rw [←hq i]
  apply sup_mem hK
  apply (hk _).mpr
  intro j
  by_cases hji : j=i
  · exact hji.symm ▸ (hq i).le
  exact (hs i j hji).le

/-- Use the first coordinate of the chart to move a short distance outwards
from an interior point. Strict slack does not require a chosen facet center. -/
theorem strict (hK : PR.Solid K) {a : Space (n+1)} (ha : a∈interior K)
    {e : NI.Chart n} {u : Dual (n+1)} (he : ∀ x, (e x).1=u x) :
    u a<supVal K u := by
  let v := e.symm (1,0)
  have hv : u v=1 := by rw [←he];unfold v;rw [e.apply_symm_apply]
  have ht : Tendsto (fun t : ℝ => a+t • v) (𝓝[>] 0) (𝓝 a) := by
    simpa using (show Continuous (fun t : ℝ => a+t • v) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto
  obtain ⟨t,h₀,h₁⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (mem_interior_iff_mem_nhds.mp ha))).exists
  have hb := sup_mem hK h₁ u
  rw [map_add,map_smul,smul_eq_mul,hv,mul_one] at hb
  exact (lt_add_of_pos_right _ (show 0<t from h₀)).trans_le hb

theorem charts (hK : PR.Solid K) (hk : ∀ x, x∈K ↔ ∀ i, l i x≤h i)
    (hq : ∀ i, l i (q i)=h i) (hs : ∀ i j, j≠i → l j (q i)<h j)
    (hn : ∀ i, l i≠0) :
    ∃ (a : Space (n+1)) (e : ι → NI.Chart n) (z : ι → ℝ),
      (∀ i, l i a<h i) ∧ (∀ i, 0<z i) ∧ (∀ i, Jacobian (e i) (z i)) ∧
      (∀ i x, (e i x).1=l i x) := by
  obtain ⟨a,ha⟩ := hK.interior_nonempty
  choose e he z hz hj using fun i => NI.chart_exists (hn i)
  exact ⟨a,e,z,fun i => (strict hK ha (he i)).trans_eq (support hK hk hq hs i),hz,hj,he⟩

end Planar.BCN

