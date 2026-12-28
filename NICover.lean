import NIPieces

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

theorem positive_row (hk : IsCompact (cell L h)) (hh : ∀ i, 0≤h i) (hx : x ≠ 0) :
    ∃ i, 0<L i x := by
  by_contra! ha
  obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  have hu := norm_pos_iff.mpr hx
  let t := (|r|+1)/‖x‖
  have ht : 0<t := by unfold t; positivity
  have hm : t • x∈cell L h := by
    intro i
    rw [map_smul,smul_eq_mul]
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (ha i)).trans (hh i)
  have hv : ‖t • x‖ ≤ r := hr _ hm
  rw [norm_smul,Real.norm_of_nonneg ht.le,show t*‖x‖=|r|+1 from div_mul_cancel₀ _ hu.ne'] at hv
  linarith only [hv,le_abs_self r]

theorem pieces_eq (hk : IsCompact (cell L h)) (hh : ∀ i, 0≤h i)
    {T : Set ι} (ht : T.Finite) (he : ∀ i, i∈T ↔ 0<h i) :
    pieces L h ∅ T = cell L h := by
  ext x
  constructor
  · rintro (rfl|⟨i,_,rfl|⟨r,hr,y,hy,rfl⟩⟩)
    · exact zero_mem hh
    · exact zero_mem hh
    intro j
    rw [map_smul,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hy.1 j) hr.1).trans (mul_le_of_le_one_left (hh j) hr.2)
  intro hx
  by_cases h₀ : x=0
  · exact Or.inl h₀
  obtain ⟨j,hj⟩ := positive_row hk hh h₀
  have hj' := hj.trans_le (hx j)
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image ht.toFinset (fun k => L k x/h k)
    ⟨j,ht.mem_toFinset.mpr ((he j).mpr hj')⟩
  have hi' := ht.mem_toFinset.mp hi
  have hi'' := (he i).mp hi'
  let r := L i x/h i
  have hr : 0<r := (div_pos hj hj').trans_le (hm j (ht.mem_toFinset.mpr ((he j).mpr hj')))
  refine Or.inr ⟨i,hi',Or.inr ⟨r,⟨hr.le,(div_le_one hi'').mpr (hx i)⟩,r⁻¹ • x,
    ⟨?_,?_⟩,smul_inv_smul₀ hr.ne' x⟩⟩
  · intro k
    rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ hr]
    rcases (hh k).eq_or_lt with h|h
    · rw [← h,mul_zero,h]
      exact hx k
    exact (div_le_iff₀ h).mp (hm k (ht.mem_toFinset.mpr ((he k).mpr h)))
  intro k hki
  have heq : k=i := by simpa using hki
  subst k
  rw [map_smul,smul_eq_mul,inv_mul_eq_iff_eq_mul₀ hr.ne']
  exact (div_mul_cancel₀ _ hi''.ne').symm

end Planar.NI
