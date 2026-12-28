import KMLoss
import HIHeight

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β η m : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

def charged (m : ℝ) (f g : E → ℝ) (q : ℝ × E) :=
  charge (layer m f q - layer m g q)

theorem mass_one (hm : 0<m) (hf : Law 0 f) :
    (∫ q, layer m f q ∂volume.prod volume) = 1 := by
  rw [integral_prod_symm _ (HI.height_prod hm hf)]
  simp only [(HI.height_fiber hm hf _).2,hf.mass]

theorem charged_int (hm : 0<m) (hf : Law 0 f) (hg : Law 0 g) :
    Integrable (charged m f g) (volume.prod volume) ∧
      (∫ q, charged m f g q ∂volume.prod volume) = 2*tv f g := by
  have ha := HI.height_prod hm hf
  have hb := HI.height_prod hm hg
  have hh : Integrable (fun q => layer m f q-layer m g q) (volume.prod volume) := ha.sub hb
  refine ⟨hh.abs.sub (hh.const_mul bias),?_⟩
  have he : (∫ q, |layer m f q-layer m g q| ∂volume.prod volume) = 2*tv f g := by
    rw [integral_prod _ hh.abs]
    exact (HI.height_tv hm hf hg).2
  unfold charged charge
  rw [integral_sub hh.abs (hh.const_mul bias),he,integral_const_mul,integral_sub ha hb,
    mass_one hm hf,mass_one hm hg,sub_self,mul_zero,sub_zero]

theorem charged_pos (hm : 0<m) (hf : Law 0 f) (hg : Law 0 g) :
    Integrable (fun t => ∫ x, charged m f g (t,x)) pos ∧
    (∫ t, (∫ x, charged m f g (t,x)) ∂pos) ≤ 2*tv f g := by
  obtain ⟨hi,he⟩ := charged_int hm hf hg
  have hu := hi.integral_prod_left
  refine ⟨hu.integrableOn,?_⟩
  rw [← he,integral_prod _ hi]
  exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall
    (fun t => integral_nonneg fun _ => charge_nn _)) hu

end Planar.JW.Patch
