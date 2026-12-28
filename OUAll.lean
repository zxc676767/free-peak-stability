import OUFamily
import OUMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON
variable {n m : ℕ} {A B K D : Set (Space n)} {p : Dual n}
  {X Y Z W : Set (Space (m+2))} {x t a b τ r c : ℝ}
variable {s u : ℝ}
open ND Ref

theorem centered_all (hn : 0<n) (hk : PR.Solid K) (hd : PR.Solid D)
    (hk' : 0∈K) (hd' : 0∈D) (hs : 0<1+(n:ℝ)*s) :
    ∃ f : ℝ → Space n → ℝ, ∀ τ>0, Law s (f τ) ∧
      ∀ y≥0, level (f τ) y=T s y • K+τ • D := by
  obtain ⟨G,_,_,hG⟩ := full_motion hk hd hk' hd'
  refine ⟨G.lawFn s,?_⟩
  intro τ hτ
  have hh (y : ℝ) (hy : 0≤y) : G.body τ (T s y)=T s y • K+τ • D := by
    apply hG τ hτ
    rcases hy.eq_or_lt with he|hp
    · rw [←he,T_zero]
    exact (T_pos s hp).le
  have hm : 0<G.mass s τ := by
    have he : G.mass s τ = ∫ y in Ioi (0:ℝ), Real.exp (-y)*volume.real (T s y • K+τ • D) := by
      unfold Motion.mass
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      rw [hh y (show 0<y from hy).le]
    rw [he]
    exact layer_mass_pos hk hd hs hτ
  obtain ⟨hl,_,he⟩ := G.law hn hτ hm
  exact ⟨hl,fun y hy => (he y hy).trans (hh y hy)⟩

theorem physical_peak (hn : 0<n) (hs : 0<1+(n:ℝ)*s) {f : Space n → ℝ}
    (hf : Law s f) (hv : ∀ y≥0, level f y=T s y • K+τ • D) :
    M f = 1/(∫ y in Ioi (0:ℝ), Real.exp (-y)*volume.real (T s y • K+τ • D)) := by
  have hm := (FG.volume_rules (V₀:=1) (P:=fun y => volume.real (T s y • K+τ • D))
    hn hs hf (fun y hy => by rw [hv y hy.le,one_mul])).1
  simp only [BP.moment,mul_one,pow_one,pow_zero] at hm
  have h₀ := right_ne_zero_of_mul_eq_one hm
  exact (eq_div_iff h₀).mpr hm

/-- There is one family of genuine s-concave probability densities,
with exactly the requested superlevels at every positive parameter. -/
theorem all_scales (hn : 0<n) (hk : PR.Solid K) (hd : PR.Solid D)
    (hk' : 0∈K) (hs : 0<1+(n:ℝ)*s) :
    ∃ f : ℝ → Space n → ℝ, ∀ τ>0, Law s (f τ) ∧
      (∀ y≥0, level (f τ) y=T s y • K+τ • D) ∧
      M (f τ) = 1/(∫ y in Ioi (0:ℝ), Real.exp (-y)*volume.real (T s y • K+τ • D)) := by
  obtain ⟨z,hz⟩ := hd.nonempty
  have hd' : 0∈NJ.center D z := by
    change z+0∈D
    rwa [add_zero]
  obtain ⟨F,hF⟩ := centered_all hn hk (OP.center_body hd z) hk' hd' hs
  refine ⟨fun τ x => F τ (x-τ • z),?_⟩
  intro τ hτ
  obtain ⟨h₁,h₂⟩ := hF τ hτ
  have hl := translate_law h₁ (τ • z)
  have he (y) (hy : 0≤y) := translate_levels z τ (h₂ y hy)
  exact ⟨hl,he,physical_peak hn hs hl he⟩

/-- The nested layers attain the full mixed-volume energy coefficient.
The actual probability laws and the peak normalization are conclusions. -/
theorem density_realization (hX : PR.Solid X) (hY : PR.Solid Y)
    (hx : x∈Ioo (0:ℝ) 1)
    (hk : Z=ON.segment X Y x) (hd : W=(1-x)⁻¹ • Y) (hz : 0∈Z)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∃ f : ℝ → Space (m+2) → ℝ,
      (∀ τ>0, Law s (f τ) ∧ (∀ y≥0, level (f τ) y=T s y • Z+τ • W) ∧
        M (f τ)=1/(∫ y in Ioi (0:ℝ), Real.exp (-y)*volume.real (T s y • Z+τ • W))) ∧
      Tendsto (fun τ => V.errorV s (f τ)/τ^2) (𝓝[>] 0) (𝓝 (Q Z X Y)) := by
  have hZ : PR.Solid Z := by rw [hk];exact stable hX hY (Ioo_subset_Icc_self hx)
  have hW : PR.Solid W := by rw [hd];exact solid_scaled hY (inv_pos.mpr (sub_pos.mpr hx.2))
  obtain ⟨F,hF⟩ := all_scales (by omega) hZ hW hz hs
  refine ⟨F,hF,layer_variance hX hY hx hk hd hs F ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with τ hτ
  exact ⟨(hF τ hτ).1,fun y hy => congrArg volume.real ((hF τ hτ).2.1 y hy.le)⟩

end Planar.OU