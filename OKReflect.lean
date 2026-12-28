import OKPlaced
import LFPlane


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}


open JI LB.Patch

def turn (hu : 0<u) : E ≃ₗ[ℝ] E where
  toFun x := point (-(x 0)) (x 1/u)
  invFun x := point (-(x 0)) (x 1*u)
  left_inv x := by ext j;fin_cases j <;> simp [hu.ne']
  right_inv x := by ext j;fin_cases j <;> simp [hu.ne']
  map_add' x y := by ext j;fin_cases j <;> simp <;> ring
  map_smul' z x := by ext j;fin_cases j <;> simp;ring

def reflectV (u : ℝ) (v : E) : E := point (1-v 0) (v 1/u)

theorem reflect_slice (hu : 0<u) (x : E) :
    x∈LB.slice u γ t ↔ point (t-x 0) (x 1/u)∈LB.slice u⁻¹ (γ/u) t := by
  simp only [LB.slice,mem_setOf_eq,mem_Icc,fst,snd]
  rw [div_le_iff₀ hu,show (t+γ/u+(u⁻¹-1)*(t-x 0))*u=t+γ+(u-1)*x 0 by field_simp;ring,
    le_div_iff₀ hu,zero_mul]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h₃⟩

theorem moved_iff (x : E) (B : Set E) (v : E) : x∈LP.move v B ↔ x+v∈B := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    simpa using hz
  exact fun h => ⟨_,h,add_sub_cancel_right ..⟩

theorem reflect_set (hu : 0<u) (t γ : ℝ) (v : E) :
    turn hu '' LP.move (t • v) (LB.slice u γ t) =
      LP.move (t • reflectV u v) (LB.slice u⁻¹ (γ/u) t) := by
  ext y
  obtain ⟨z,rfl⟩ := (turn hu).surjective y
  simp only [Set.mem_image,(turn hu).injective.eq_iff,exists_eq_right]
  rw [moved_iff,moved_iff,reflect_slice hu]
  apply iff_of_eq
  apply congrArg (fun p => p∈LB.slice u⁻¹ (γ/u) t)
  ext j
  fin_cases j <;> simp [turn,reflectV] <;> ring

theorem affine_level {n : ℕ} {g : Space n → ℝ}
    (A : Space n ≃ₗ[ℝ] Space n) (hg : Law s g) (y : ℝ) :
    level (imageDensity A 0 g) y = A '' level g y := by
  ext x
  obtain ⟨z,rfl⟩ := A.surjective x
  simp only [Set.mem_image,A.injective.eq_iff,exists_eq_right]
  rw [level,level,mem_setOf_eq,mem_setOf_eq,
    image_peak A 0 hg,imageDensity,JI.back,sub_zero,A.symm_apply_apply,mul_assoc]
  exact ⟨fun h => le_of_mul_le_mul_left h (JI.scale_pos A),fun h => mul_le_mul_of_nonneg_left h (JI.scale_pos A).le⟩

theorem Placed.reflect (hpl : Placed s u γ v f) (hu : 0<u) :
    Placed s u⁻¹ (γ/u) (reflectV u v) (imageDensity (turn hu) 0 f) := by
  refine ⟨image_law _ _ hpl.law,?_,fun y hy => ?_⟩
  · have h := (reflect_slice hu v).mp hpl.vertex
    rwa [zero_div] at h
  rw [affine_level _ hpl.law,hpl.levels _ hy,reflect_set]

theorem score_affine (hs : 0<1+2*s) (A : E ≃ₗ[ℝ] E) (z : E) (hf : Law s f) :
    scoreA s (imageDensity A z f) = scoreA s f := by
  rw [scoreA,scoreA,affine_dist A z (by decide) (adm hs) hf,V.errorV,(preserved A z hf).2]
  rfl

theorem choose_inv (hu : 0<u) (s ε : ℝ) :
    chooseγ s u ε/u=chooseγ s u⁻¹ ε := by
  unfold chooseγ V₀
  field_simp
  ring

end Planar.OK
