import BCWFlat
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}
theorem away (ha : IsCompact A) (hg : A ⊆ interior (planarZone e K))
    (hd : ∀ j, 0<D j) (hR : Tendsto R atTop (𝓝 u)) (hu : 0<u)
    (hZ : Tendsto Z atTop (𝓝 x)) (p : Space (n+1)) :
    ∃ C>0, ∀ᶠ j in atTop, ∀ x∈A, ∀ t, C*D j≤t → (R j/u) • x+((D j/u)/t) • (Z j-p) ∈ planarZone e K := by
  obtain ⟨a,ha',hi⟩ := ha.exists_cthickening_subset_open isOpen_interior hg
  obtain ⟨M,hM⟩ := ha.exists_bound_of_continuousOn continuous_id.continuousOn
  let B := ‖x-p‖+1
  have hB : 0<B := by unfold B; positivity
  let C := 2*B/(a*u)
  have hC : 0<C := by unfold C; positivity
  have ht := (((hR.div_const u).sub_const 1).abs.mul_const M)
  rw [div_self hu.ne',sub_self,abs_zero,zero_mul] at ht
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually_lt_const (half_pos ha'),
    (hZ.sub_const p).norm.eventually_lt_const (show ‖x-p‖<B from lt_add_one _)]
    with j hj hj'

  intro v hv t ht'
  have hp := hd j
  have ht₀ := (mul_pos hC hp).trans_le ht'
  have he : (D j/u/t)*B≤a/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ht₀]
    calc
      _ = a/2*(C*D j) := by unfold C;field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by positivity)
  apply interior_subset
  apply hi
  refine mem_cthickening_of_dist_le _ _ _ _ hv ?_
  rw [dist_eq_norm,add_sub_right_comm,show (R j/u) • v-v=(R j/u-1) • v by rw [sub_smul,one_smul]]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0<D j/u/t by positivity)]
  exact (add_le_add ((mul_le_mul_of_nonneg_left (hM v hv) (abs_nonneg _)).trans hj.le)
    ((mul_le_mul_of_nonneg_left hj'.le (by positivity : 0≤D j/u/t)).trans he)).trans_eq (add_halves _)

end Planar.BCW
