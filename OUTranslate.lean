import OULayers
import OPBlend
import NIFamily
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON
variable {n m : ℕ} {A B K D : Set (Space n)} {p : Dual n}
  {X Y Z W : Set (Space (m+2))} {x t a b τ r c : ℝ}
variable {s u : ℝ}
open ND Ref

variable {f : Space n → ℝ} {z : Space n}

theorem translate_law (h : Law s f) (z : Space n) :
    Law s (fun x => f (x-z)) := by
  have hm : (∫ x, f (x-z))=1 := by
    simpa only [sub_eq_add_neg] using (integral_add_right_eq_self (μ:=volume) f (-z)).trans h.mass
  have hi : Integrable (fun x => f (x-z)) := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans hm)
  refine ⟨fun _ => h.nonneg _,hi,hm,h.usc.comp_continuous (continuous_id.sub continuous_const),
    PR.shape_of_cost ?_⟩
  have he (x y : Space n) {a b : ℝ} (hab : a+b=1) :
      a • x + b • y-z = a • (x-z)+b • (y-z) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,hab,one_smul]
  constructor
  · intro x hx y hy a b ha hb hab
    change 0<f (a • x+b • y-z)
    rw [he _ _ hab]
    exact h.cost.1 (show x-z∈positive f from hx) (show y-z∈positive f from hy) ha hb hab
  intro x hx y hy a b ha hb hab
  dsimp only
  rw [he _ _ hab]
  exact h.cost.2 (show x-z∈positive f from hx) (show y-z∈positive f from hy) ha hb hab

theorem translate_peak (f : Space n → ℝ) (z : Space n) : M (fun x => f (x-z))=M f := by
  have hr : range (fun x => f (x-z))=range f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,rfl⟩
    rintro ⟨x,rfl⟩
    exact ⟨x+z,by simp only [add_sub_cancel_right]⟩
  rw [M,M,hr]

theorem translate_levels (z : Space n) (τ : ℝ)
    (hf : level f t=K+τ • NJ.center D z) :
    level (fun x => f (x-τ • z)) t = K+τ • D := by
  ext x
  rw [level,translate_peak,mem_setOf_eq]
  change x-τ • z∈level f t ↔ _
  rw [hf]
  constructor
  · rintro ⟨y,hy,_,⟨u,hu,rfl⟩,he⟩
    refine ⟨y,hy,_,Set.smul_mem_smul_set (show z+u∈D from hu),?_⟩
    dsimp only at he ⊢
    rw [smul_add,add_comm (τ • z),←add_assoc,he,sub_add_cancel]
  rintro ⟨y,hy,_,⟨u,hu,rfl⟩,rfl⟩
  have hu' : u-z∈NJ.center D z := by
    change z+(u-z)∈D
    rwa [add_sub_cancel]
  refine ⟨y,hy,_,Set.smul_mem_smul_set hu',?_⟩
  dsimp only
  rw [smul_sub,add_sub_assoc]

end Planar.OU