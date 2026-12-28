import OCLine
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OC
open Dimension NP KG KL.Plane OA
variable {A B C P K : Set (Space 2)} {e : E ≃L[ℝ] Space 2}
  {δ R : ℝ} {w : Space 2} {p : Dual 2}

theorem interval (hP : LH.Body P) (hv : volume.real P=0)
    (hm : 0<mixed K P) : ∃ x y, x≠y ∧ P=segment ℝ x y := by
  have hn := proper hv hm
  obtain ⟨o,ho⟩ := hP.nonempty
  obtain ⟨v,h⟩ := (collinear_iff_of_mem ho).mp (collinear hP hv)
  simp only [vadd_eq_add] at h
  have h₀ : v ≠ 0 := by
    rintro rfl
    apply hn o
    apply Subset.antisymm _ (singleton_subset_iff.mpr ho)
    intro y hy
    obtain ⟨r,hr⟩ := h y hy
    simpa using hr
  obtain ⟨p,_,hp⟩ := exists_dual_vector ℝ v h₀
  have hpos : 0<p v := by simpa [hp] using norm_pos_iff.mpr h₀
  obtain ⟨x,hx,hmin⟩ := hP.compact.exists_isMinOn hP.nonempty p.continuous.continuousOn
  obtain ⟨y,hy,hmax⟩ := hP.compact.exists_isMaxOn hP.nonempty p.continuous.continuousOn
  obtain ⟨a,ha⟩ := h x hx
  obtain ⟨b,hb⟩ := h y hy
  have order (z) (hz : z∈P) : ∃ t : ℝ, z=t • v+o ∧ a≤t ∧ t≤b := by
    obtain ⟨t,ht⟩ := h z hz
    have l : p x≤p z := hmin hz
    have r : p z≤p y := hmax hz
    simp only [ht,ha,hb,map_add,map_smul,smul_eq_mul,add_le_add_iff_right] at l r
    exact ⟨t,ht,le_of_mul_le_mul_right l hpos,le_of_mul_le_mul_right r hpos⟩
  have hab : a<b := by
    apply lt_of_not_ge
    intro hba
    apply hn x
    apply Subset.antisymm _ (singleton_subset_iff.mpr hx)
    intro z hz
    obtain ⟨t,ht,hl,hr⟩ := order z hz
    rw [mem_singleton_iff,ht,ha,show t=a by linarith]
  have hxy : x≠y := by
    intro hh
    have ht := congrArg p hh
    rw [ha,hb,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at ht
    linarith only [ht,mul_lt_mul_of_pos_right hab hpos]
  refine ⟨x,y,hxy,Subset.antisymm ?_ (hP.convex.segment_subset hx hy)⟩
  intro z hz
  obtain ⟨t,ht,hl,hr⟩ := order z hz
  have h₁ : 0<b-a := sub_pos.mpr hab
  rw [segment_eq_image]
  refine ⟨(t-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hl) h₁.le,
    (div_le_one h₁).mpr (by linarith)⟩,?_⟩
  dsimp only
  rw [ha,hb,ht,smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,
    ← add_smul,← add_smul,sub_add_cancel,one_smul]
  congr 2
  field_simp
  ring

end Planar.OC
