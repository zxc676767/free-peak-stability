import PRBody

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BG
open ND PR Dimension
variable {n : ℕ} {K L S : Set (Split n)} {a b : ℝ}

scoped instance splitHaar : (volume : Measure (Split n)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (Space n))

def centroid (K : Set (Split n)) := (volume.real K)⁻¹ • ∫ x in K, x

def Mix (a b : ℝ) (K L S : Set (Split n)) :=
  ∀ x ∈ K, ∀ y ∈ L, a • x + b • y ∈ S

theorem direction (f : Split n →L[ℝ] ℝ) (hf : f ≠ 0) :
    ∃ E : Split n ≃L[ℝ] Split n, ∀ x, (E x).1 = f x := by
  obtain ⟨z,hz⟩ : ∃ z : Space n, f (1,z) ≠ 0 := by
    by_contra! h
    apply hf
    apply ContinuousLinearMap.ext
    intro x
    have e : x = (1,x.2) + (x.1-1) • ((1,0) : Split n) := by ext <;> simp
    rw [e,map_add,map_smul,h,h,smul_zero,add_zero]
    rfl
  let l : Split n →ₗ[ℝ] Space n := LinearMap.snd ℝ ℝ (Space n) -
    (LinearMap.fst ℝ ℝ (Space n)).smulRight z
  let g : Split n →ₗ[ℝ] Split n := f.toLinearMap.prod l
  have hi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have h1 : f x = 0 := congrArg Prod.fst hx
    have h2 : x.2 - x.1 • z = 0 := congrArg Prod.snd hx
    have he : x = x.1 • ((1,z) : Split n) :=
      Prod.ext (by simp) (sub_eq_zero.mp h2)
    have hh : x.1 * f (1,z) = 0 := by
      simpa only [map_smul,smul_eq_mul] using (congrArg f he.symm).trans h1
    rw [he,(mul_eq_zero.mp hh).resolve_right hz,zero_smul]
  exact ⟨(LinearEquiv.ofInjectiveEndo g hi).toContinuousLinearEquiv,fun _ => rfl⟩

end Planar.BG
