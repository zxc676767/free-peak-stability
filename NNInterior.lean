import NNSecond

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

def Proper (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) := ∀ i, ∃ x, L i x≠h i

theorem exists_strict (hk : IsCompact (cell L h)) (hp : Proper L h)
    (hv : volume.real (cell L h) ≠ 0) : ∃ p, ∀ i, L i p<h i := by
  have hh : PR.Solid (cell L h) := ⟨hk,NI.convex ..,lt_of_le_of_ne measureReal_nonneg hv.symm⟩
  obtain ⟨x,hx⟩ := hh.interior_nonempty
  refine ⟨x,fun i => ?_⟩
  have hu := interior_subset hx i
  refine hu.lt_of_ne ?_
  intro he
  obtain ⟨y,hy⟩ := hp i
  have hz (v : Space n) : L i v ≤ 0 := by
    have ht : Tendsto (fun t : ℝ => x+t • v) (𝓝[>] 0) (𝓝 x) := by
      simpa using (show Continuous (fun t : ℝ => x+t • v) by fun_prop).continuousWithinAt
        (x:=0) (s:=Ioi 0) |>.tendsto
    obtain ⟨t,ht₀,ht₁⟩ := (eventually_mem_nhdsWithin.and
      (ht.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
    have hh := ht₁ i
    rw [map_add,map_smul,smul_eq_mul,he] at hh
    exact nonpos_of_mul_nonpos_right (by linarith only [hh]) ht₀
  have hu₁ := hz (y-x)
  have hu₂ := hz (x-y)
  rw [map_sub,he] at hu₁ hu₂
  exact hy (by linarith)

namespace Frame
variable (F : Frame (D i))

theorem slack (h : ι → ℝ) (j : {j // j≠i}) (x : Space (n+1)) :
    F.ht h j-F.rows j (F.e x).2=h j-D j x-(h i-D i x)*F.coef j := by
  have he := F.eq_j j (F.e x).1 (F.e x).2
  rw [Prod.mk.eta,F.e.symm_apply_apply,F.eq] at he
  unfold ht
  rw [he]
  ring

theorem alternative (hk : IsCompact (cell D h)) (hp : Proper F.rows (F.ht h)) :
    Facet D h i ∨ volume.real (cell F.rows (F.ht h))=0 := by
  by_cases he : volume.real (cell F.rows (F.ht h))=0
  · exact Or.inr he
  obtain ⟨x,hx⟩ := exists_strict (F.compact hk) hp he
  refine Or.inl ⟨_,F.eq_i (h i) x,fun j hj => ?_⟩
  exact (F.eq_j ⟨j,hj⟩ _ _).trans_lt (lt_sub_iff_add_lt.mp (hx ⟨j,hj⟩))

end Frame

end Planar.NN
