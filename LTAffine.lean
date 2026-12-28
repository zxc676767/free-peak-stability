import LTBase

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.LT
open Dimension
variable {n : ℕ} {A B C : Set (Space n)}

variable {e : Space n ≃L[ℝ] Space n}

def aff (e : Space n ≃L[ℝ] Space n) (z : Space n) (x : Space n) := z + e x

theorem aff_inj (e : Space n ≃L[ℝ] Space n) (z : Space n) :
    Function.Injective (aff e z) := fun _ _ h => e.injective (add_left_cancel h)

theorem volume_aff (he : MeasurePreserving e volume volume) (z : Space n)
    (A : Set (Space n)) : volume.real (aff e z '' A) = volume.real A := by
  have hf : (aff e z '' A) = (fun x => z+x) '' (e '' A) := by
    rw [image_image]; rfl
  rw [hf,PR.vol_translate]
  unfold Measure.real
  have hm : MeasurableEmbedding (e : Space n → Space n) := e.toHomeomorph.measurableEmbedding
  conv_lhs => rw [← he.map_eq,hm.map_apply]
  rw [Set.preimage_image_eq _ e.injective]

theorem linear_relation (e : Space n ≃L[ℝ] Space n) (z x y : Space n)
    {a b : ℝ} (hab : a+b=1) :
    aff e z (a • x+b • y) = a • aff e z x + b • aff e z y := by
  simp only [aff,map_add,map_smul,smul_add]
  rw [add_add_add_comm (a • z),← add_smul,hab,one_smul]

theorem solid_aff (he : MeasurePreserving e volume volume) (z : Space n)
    (ha : PR.Solid A) : PR.Solid (aff e z '' A) := by
  refine ⟨ha.compact.image (continuous_const.add e.continuous),?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha' hb' hab
    exact ⟨_,ha.convex hx hy ha' hb' hab,linear_relation e z x y hab⟩
  rw [volume_aff he]
  exact ha.pos

open scoped Pointwise in
theorem mix_aff (e : Space n ≃L[ℝ] Space n) (z : Space n)
    (A B : Set (Space n)) (r : ℝ) :
    JS.mix (aff e z '' A) (aff e z '' B) r = aff e z '' JS.mix A B r := by
  unfold JS.mix
  apply Subset.antisymm
  · rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy),
      linear_relation e z x y (by ring)⟩
  rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
  rw [linear_relation e z x y (by ring : r+(1-r)=1)]
  exact Set.add_mem_add (Set.smul_mem_smul_set (mem_image_of_mem _ hx))
    (Set.smul_mem_smul_set (mem_image_of_mem _ hy))

theorem transfer (he : MeasurePreserving e volume volume) (z w : Space n)
    (C A : Set (Space n)) :
    volume.real ((aff e z '' C) \ ((fun x => w+x) '' (aff e z '' A))) =
    volume.real (C \ BL.shell A (e.symm w) 1) := by
  have hs : (fun x => w+x) '' (aff e z '' A) =
      aff e z '' BL.shell A (e.symm w) 1 := by
    rw [BL.shell,image_image,image_image]
    apply congrArg (fun r : Space n → Space n => r '' A)
    funext x
    simp only [aff,one_smul,map_add,e.apply_symm_apply]
    abel
  rw [hs,← image_diff (aff_inj e z),volume_aff he]

end Planar.LT

