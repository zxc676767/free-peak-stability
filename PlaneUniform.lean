import PlaneGauge

/-! Uniform members of the planar family, on arbitrary compact convex bodies. -/
noncomputable section
open Set
namespace Planar.Geometry

variable {K : Set Plane}

theorem uniform_set_level (K : Set Plane) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    level (K.indicator (fun _ => (1:ℝ))) t = K := by
  ext x
  change t ≤ K.indicator (fun _ => (1:ℝ)) x ↔ x ∈ K
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact iff_of_true ht.2 hx
  · rw [indicator_of_not_mem hx]
    exact iff_of_false (not_le_of_gt ht.1) hx

theorem uniform_shape (hk : Body K) :
    Shape (K.indicator (fun _ => (1:ℝ))) ∧
    closure (positive (K.indicator (fun _ => (1:ℝ)))) = K ∧
    ∀ t ∈ Icc (0:ℝ) 1, radius (K.indicator (fun _ => (1:ℝ))) t = 1 := by
  obtain ⟨z,hz⟩ := hk.nonempty
  have hd : Radius (fun _ => 1) := by
    simpa using affine_radius (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have hm : AntitoneOn (fun _ => (1:ℝ)) (Icc (0:ℝ) 1) := fun _ _ _ _ _ => le_rfl
  have h := radial_tower hk hz hd continuous_const hm
  have he : K.indicator (fun _ => (1:ℝ)) = roof (fun _ => dilate K z 1) := by
    refine levels_determine ?_ (fun x => h.roof_mem x) (fun t ht => ?_)
    · intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact right_mem_Icc.mpr zero_le_one
      · rw [indicator_of_not_mem hx]
        exact left_mem_Icc.mpr zero_le_one
    · rw [uniform_set_level K ht,h.levels ht,dilate_one]
  rw [he]
  exact ⟨h.shape,h.support.trans (dilate_one K z),radial_radius hk hz hd continuous_const hm⟩

end Planar.Geometry

