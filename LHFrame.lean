import LHSurface
import KGProfile

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}
namespace Frame
open KG
variable {w : ℝ} {S : Set E} {p : E}

def shear (d : ℝ) (p : E) : E := (p.1,p.2+d*p.1)

theorem shear_preserving (d : ℝ) : MeasurePreserving (shear d) := by
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g:=fun x y => y+d*x) (by unfold Function.uncurry; fun_prop)
    (Eventually.of_forall fun x => (measurePreserving_add_right volume (d*x)).map_eq)

def normalize (w d : ℝ) (p : E) : E := (p.1/w,w*p.2-d*p.1)

theorem normalize_preserving (hw : 0<w) (d : ℝ) :
    MeasurePreserving (normalize w d) := by
  have hs : MeasurePreserving (Prod.swap : E → E) := Measure.measurePreserving_swap
  have hn : MeasurePreserving (fun p : E => (p.1,-p.2)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume)
  have ht := hn.comp (hs.comp ((shear_preserving w⁻¹).comp (hs.comp
    ((shear_preserving (-w)).comp (hs.comp ((shear_preserving w⁻¹).comp (shear_preserving (-(d/w)))))))))
  convert ht using 1
  ext p <;> simp only [normalize,Function.comp_apply,shear,Prod.fst_swap,Prod.snd_swap] <;>
    field_simp <;> ring

def map (hw : 0<w) (d : ℝ) : E ≃L[ℝ] E :=
  let f : E →ₗ[ℝ] E := {
    toFun := normalize w d
    map_add' := by intros;ext <;> simp [normalize] <;> ring
    map_smul' := by intros;ext <;> simp [normalize] <;> ring }
  have hi : Function.Injective f := by
    intro x y he
    have h₁ : x.1/w=y.1/w := congrArg Prod.fst he
    have h₂ : w*x.2-d*x.1=w*y.2-d*y.1 := congrArg Prod.snd he
    have hx := (div_left_inj' hw.ne').mp h₁
    rw [hx] at h₂
    exact Prod.ext hx (mul_left_cancel₀ hw.ne' (sub_left_inj.mp h₂))
  (LinearEquiv.ofInjectiveEndo f hi).toContinuousLinearEquiv

end Frame

end Planar.LH
