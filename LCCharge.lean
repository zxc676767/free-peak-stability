import LBHelpers
import HIHeight
import LDProb

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}
def charged (c m : ℝ) (f g : E → ℝ) (q : ℝ × E) :=
  charge c (layer m f q - layer m g q)

theorem mass_one (hm : 0<m) (hf : Law s f) :
    (∫ q, layer m f q ∂volume.prod volume) = 1 := by
  rw [integral_prod_symm _ (HI.height_prod hm hf)]
  simp only [(HI.height_fiber hm hf _).2,hf.mass]

theorem charged_int (hm : 0<m) (hf : Law s f) (hg : Law s g) :
    Integrable (charged c m f g) (volume.prod volume) ∧
      (∫ q, charged c m f g q ∂volume.prod volume) = 2*tv f g := by
  have ha := HI.height_prod hm hf
  have hb := HI.height_prod hm hg
  have hh : Integrable (fun q => layer m f q-layer m g q) (volume.prod volume) := ha.sub hb
  refine ⟨hh.abs.sub (hh.const_mul c),?_⟩
  have he : (∫ q, |layer m f q-layer m g q| ∂volume.prod volume) = 2*tv f g := by
    rw [integral_prod _ hh.abs]
    exact (HI.height_tv hm hf hg).2
  unfold charged charge
  rw [integral_sub hh.abs (hh.const_mul c),he,integral_const_mul,integral_sub ha hb,
    mass_one hm hf,mass_one hm hg,sub_self,mul_zero,sub_zero]

theorem charged_pos (hc : c ∈ Icc (-1:ℝ) 1) (hm : 0<m) (hf : Law s f) (hg : Law s g) :
    Integrable (fun t => ∫ x, charged c m f g (t,x)) pos ∧
    (∫ t, (∫ x, charged c m f g (t,x)) ∂pos) ≤ 2*tv f g := by
  obtain ⟨hi,he⟩ := charged_int (c:=c) hm hf hg
  have hu := hi.integral_prod_left
  refine ⟨hu.integrableOn,?_⟩
  rw [← he,integral_prod _ hi]
  exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall
    (fun t => integral_nonneg fun _ => charge_nn hc _)) hu


theorem loss_input_meas (s c u γ η : ℝ) (z : E) (hF : IsCompact F) :
    Measurable (Function.uncurry (loss s c u γ η z F)) := by
  have ht : Measurable (fun q : ℝ×E => T s q.1) := (T_continuous s).measurable.comp measurable_fst
  have hi : MeasurableSet {q : ℝ×E | γ • z + T s q.1 • q.2 ∈ model u γ η (T s q.1)} :=
    (ht.prodMk (measurable_const.add (ht.smul measurable_snd))) (model_meas u γ η)
  have hk : Measurable (fun q : ℝ×E =>
      (model u γ η (T s q.1)).indicator (fun _ => (1:ℝ)) (γ • z + T s q.1 • q.2)) := by
    exact Measurable.ite hi measurable_const measurable_const
  have hj : Measurable (fun q : ℝ×E => F.indicator (fun _ => (1:ℝ)) q.2) :=
    (show Measurable (F.indicator (fun _ => (1:ℝ))) from
      measurable_const.indicator hF.measurableSet).comp measurable_snd
  have hw := hk.sub hj
  exact Measurable.mul (show Measurable (fun q : ℝ×E => pdf s q.1*(T s q.1/γ)) by
    unfold pdf;fun_prop) ((continuous_abs.measurable.comp hw).sub (measurable_const.mul hw))

theorem loss_positive (hc : c ∈ Icc (-1:ℝ) 1) (hγ : 0<γ) (η : ℝ) (z : E) (F : Set E)
    (ht : 0<t) (x : E) : 0≤loss s c u γ η z F t x :=
  mul_nonneg (mul_nonneg (pdf_nn _ ht) (div_pos (T_pos _ ht) hγ).le) (charge_nn hc _)

end Planar.LB
