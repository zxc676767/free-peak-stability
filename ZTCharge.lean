import ZTIntegral
import QDTranslation

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZT
open Ref
open Dimension HG
variable {n : ℕ} {s A C' : ℝ} {U H : ℕ → ℝ → Set (Space n)} {d : ℕ → ℝ}

/-- Integrate both errors against the common majorant. The signed
    estimate needs no additional pointwise bound. -/
theorem charge (hs : 0<1+(n:ℝ)*s) (hd : ∀ j, 0<d j)
    (hu : ∀ᶠ j in atTop, ∀ y>0, IsCompact (U j y))
    (hc : ∀ᶠ j in atTop, ∀ y>0, IsCompact (H j y))
    (hm : ∀ᶠ j in atTop, AEStronglyMeasurable
      (fun y => Real.exp (-y)*delta (U j y) (H j y)) (volume.restrict (Ioi 0)) ∧
      AEStronglyMeasurable (fun y => Real.exp (-y)*(volume.real (U j y)-volume.real (H j y)))
        (volume.restrict (Ioi 0)))
    (hlim : ∀ y>0, Tendsto (fun j => delta (U j y) (H j y)/d j)
      atTop (𝓝 (T s y^n * |(T s y)⁻¹-(T s (XT.cut n s))⁻¹| * A)))
    (hsign : ∀ y>0, Tendsto (fun j => (volume.real (U j y)-volume.real (H j y))/d j)
      atTop (𝓝 0))
    (hbound : ∀ᶠ j in atTop, ∀ y>0, delta (U j y) (H j y)/d j ≤ C'*(1+T s y^n)) :
    Tendsto (fun j => (∫ y in Ioi 0, Real.exp (-y)*delta (U j y) (H j y))/d j)
      atTop (𝓝 (A*XT.spread n s)) ∧
    Tendsto (fun j => (∫ y in Ioi 0, Real.exp (-y)*(volume.real (U j y)-volume.real (H j y)))/d j)
      atTop (𝓝 0) := by
  constructor
  · rw [←mass_value]
    refine integrate (f:=fun j y => delta (U j y) (H j y)) (C:=C') hs
      (hm.mono fun _ hj => hj.1) hlim ?_
    filter_upwards [hbound] with j hj
    intro y hy
    rw [abs_of_nonneg (div_nonneg (delta_nn _ _) (hd j).le)]
    exact hj y hy
  have h₀ : (∫ y in Ioi (0:ℝ), Real.exp (-y)*(0:ℝ)) = 0 := by simp
  have h := integrate (f:=fun j y => volume.real (U j y)-volume.real (H j y))
    (F:=fun _ => 0) (C:=C') (d:=d) hs (hm.mono fun _ hj => hj.2) hsign
  rw [h₀] at h
  refine h ?_
  filter_upwards [hu,hc,hbound] with j hu' hc' hj
  intro y hy
  rw [abs_div,abs_of_pos (hd j)]
  exact (div_le_div_of_nonneg_right (QD.volume_delta (hu' y hy) (hc' y hy)) (hd j).le).trans
    (hj y hy)

end Planar.ZT
