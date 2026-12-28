import OUCentered
import OUCoefficient
import OUTranslate
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON
variable {n m : ℕ} {A B K D : Set (Space n)} {p : Dual n}
  {X Y Z W : Set (Space (m+2))} {x t a b τ r c : ℝ}
variable {s u : ℝ}
open ND Ref

/-- For every solid with 0 in the base, build the moving levels
T(s,y) K + τ D exactly. The added body need not contain the origin.
The peak is included by allowing y=0. -/
theorem moving_laws (hx : PR.Solid X) (hy : PR.Solid Y)
    (hx' : 0∈X) (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∃ f : ℝ → Space (m+2) → ℝ, ∀ᶠ τ in 𝓝[>] (0:ℝ), Law s (f τ) ∧
      ∀ y≥0, level (f τ) y=T s y • X+τ • Y := by
  obtain ⟨z,hz⟩ := hy.nonempty
  have hy' : 0∈NJ.center Y z := by
    change z+0∈Y
    rwa [add_zero]
  obtain ⟨F,hF⟩ := centered_laws hx (OP.center_body hy z) hx' hy' hs
  refine ⟨fun τ x => F τ (x-τ • z),?_⟩
  filter_upwards [hF] with τ hτ
  exact ⟨translate_law hτ.1 _,fun y hy => translate_levels z τ (hτ.2 y hy)⟩

theorem layer_variance (hX : PR.Solid X) (hY : PR.Solid Y)
    (hx : x∈Ioo (0:ℝ) 1)
    (hk : Z=ON.segment X Y x) (hd : W=(1-x)⁻¹ • Y)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (f : ℝ → Space (m+2) → ℝ)
    (hf : ∀ᶠ τ in 𝓝[>] (0:ℝ), Law s (f τ) ∧ ∀ y>0,
      volume.real (level (f τ) y)=volume.real (T s y • Z+τ • W)) :
    Tendsto (fun τ => V.errorV s (f τ)/τ^2) (𝓝[>] 0) (𝓝 (Q Z X Y)) := by
  have hz : PR.Solid Z := by rw [hk];exact stable hX hY (Ioo_subset_Icc_self hx)
  have hw : PR.Solid W := by rw [hd];exact solid_scaled hY (inv_pos.mpr (sub_pos.mpr hx.2))
  rw [←layer_energy hX hY hx hk hd]
  exact actual_variance hz hw hs f hf

/-- Every positive interior chord supplies a true density family
realizing its mixed-volume energy as a variance-deficit coefficient. -/
theorem layer_family (hX : PR.Solid X) (hY : PR.Solid Y)
    (hx : x∈Ioo (0:ℝ) 1)
    (hk : Z=ON.segment X Y x) (hd : W=(1-x)⁻¹ • Y) (hz : 0∈Z)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∃ f : ℝ → Space (m+2) → ℝ,
      (∀ᶠ τ in 𝓝[>] (0:ℝ), Law s (f τ) ∧ ∀ y≥0,
        level (f τ) y=T s y • Z+τ • W) ∧
      Tendsto (fun τ => V.errorV s (f τ)/τ^2) (𝓝[>] 0) (𝓝 (Q Z X Y)) := by
  have hZ : PR.Solid Z := by rw [hk];exact stable hX hY (Ioo_subset_Icc_self hx)
  have hW : PR.Solid W := by rw [hd];exact solid_scaled hY (inv_pos.mpr (sub_pos.mpr hx.2))
  obtain ⟨F,hF⟩ := moving_laws hZ hW hz hs
  refine ⟨F,hF,layer_variance hX hY hx hk hd hs F ?_⟩
  filter_upwards [hF] with τ hτ
  exact ⟨hτ.1,fun y hy => congrArg volume.real (hτ.2 y hy.le)⟩

end Planar.OU