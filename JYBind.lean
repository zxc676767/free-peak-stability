import JYInitial
import JYRadial
import Mathlib.MeasureTheory.Measure.GiryMonad

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

def prior (s : ℝ) (f : Space n → ℝ) :=
  mixing (U_law n s) (ell n s (radius s f)) (radius s f 0 ^ n)

def kernel (s : ℝ) (f : Space n → ℝ) :=
  component (U_law n s) (ell n s (radius s f))

theorem prior_prob (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    IsProbabilityMeasure (prior s f) := by
  letI := U_prob hn hs
  letI := hf.sampling_prob
  exact normalization (ell_meas (MT.law_adm hf hn) hs)
    (ell_nn (MT.law_adm hf hn) hs)
    (by rw [← likelihood hf hn hs];exact isProbabilityMeasure_map (cost_meas hf).aemeasurable)

theorem kernel_meas (s : ℝ) (f : Space n → ℝ) : Measurable (kernel s f) :=
  Measure.measurable_of_measurable_coe _ fun _ hA => component_meas _ _ hA

theorem kernel_prob (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (f : Space n → ℝ) (u : ℝ) :
    IsProbabilityMeasure (kernel s f u) := by
  letI := U_prob hn hs
  exact component_prob _ _

theorem mixture (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (sampling f).map (cost s f) = (prior s f).bind (kernel s f) := by
  letI := U_prob hn hs
  ext A hA
  rw [likelihood hf hn hs,Measure.bind_apply hA (kernel_meas s f).aemeasurable]
  exact as_mixture (ell_meas (MT.law_adm hf hn) hs) (ell_nn (MT.law_adm hf hn) hs) _ hA

theorem time_mixture (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (sampling f).map (information f) =
      (prior s f).bind (fun u => (kernel s f u).map (BP.time s)) := by
  have hm := time_meas s
  have he : BP.time s ∘ cost s f = information f := funext fun _ => time_T s _
  have h := congrArg (Measure.map (BP.time s)) (mixture hf hn hs)
  rw [Measure.map_map hm (cost_meas hf),he] at h
  rw [h]
  ext A hA
  erw [Measure.map_apply hm hA,Measure.bind_apply (hm hA) (kernel_meas s f).aemeasurable,
    Measure.bind_apply hA ((Measure.measurable_map _ hm).comp (kernel_meas s f)).aemeasurable]
  exact lintegral_congr fun _ => (Measure.map_apply hm hA).symm

theorem components (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (u : ℝ) :
    kernel s f u = Measure.dirac 0 ∨ kernel s f u = U_law n s ∨
    ∃ a ∈ BP.interval s, kernel s f u = HR.given (U_law n s) (Iic a) := by
  by_cases hu : 0 < u
  · rcases initial (MT.law_adm hf hn) hn hs hu with h|h|h
    · exact Or.inl h.2
    · exact Or.inr (Or.inl h.2)
    · exact Or.inr (Or.inr ⟨_,h.1,h.2.2⟩)
  exact Or.inl (by simp [kernel,component,hu])

end Planar.JY
