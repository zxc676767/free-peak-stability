import YRParam

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YR
open Dimension NP NJ OP OQ BL
open ND Ref OR OX
variable {m : ℕ} {s y t : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {d l k : ℕ → ℝ} {E β : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ} {Z : ℕ → Space (m+2)} {x : Space (m+2)}
variable {b : ℕ → ℝ} {X : ℕ → Space (m+2)}

theorem variable_observation (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hb : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (hy : 0<y) (ht : 0<t) :
    Strong (fun j ω => (power (sectionAt s (l j) y (G j)) ω -
      power (trial s (l j) (d j) (G j) (b j) (X j) t) ω)/(((m+2:ℕ):ℝ)*(l j*d j)))
      (fun ω => power Y ω*(((T s y)⁻¹-(T s t)⁻¹)*F ω+(T s t)⁻¹*(β+nu Y 0 ω x))) := by
  obtain ⟨ha,hc⟩ := variable_parameters s hb hx ht hl hl' hd hd'
  have h := levels_of_limits hk hz hf hr hd hd' hl hl' hG hy ht
    (k:=fun j => ratio s (l j) (d j) (b j) t)
    (Z:=fun j => movement s (l j) (d j) (b j) (X j) t) ha hc
  refine h.congr (Eventually.of_forall fun j ω => ?_) (fun ω => ?_)
  · rw [shell_identity s _ _ (b j) (X j) (hl j) ht]
  rw [map_smul,smul_eq_mul]
  ring

/-- The signed first variation for two trial sections with a common shift
and affine scale perturbation, with no ordering restriction on the heights. -/
theorem variable_diff (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hb : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (hy : 0<y) (ht : 0<t) :
    Strong (fun j ω => (power (trial s (l j) (d j) (G j) (b j) (X j) y) ω -
      power (trial s (l j) (d j) (G j) (b j) (X j) t) ω)/(((m+2:ℕ):ℝ)*(l j*d j)))
      (fun ω => ((T s y)⁻¹-(T s t)⁻¹)*power Y ω*(F ω-(β+nu Y 0 ω x))) := by
  have h₁ := variable_observation hk hz hf hr hd hd' hl hl' hG hb hx hy ht
  have h₂ := variable_observation hk hz hf hr hd hd' hl hl' hG hb hx hy hy
  refine (h₁.sub h₂).congr (Eventually.of_forall fun j ω => ?_) (fun ω => ?_)
  · rw [←sub_div,sub_sub_sub_cancel_left]
  ring

theorem variable_volume (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hb : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (hy : 0<y) (ht : 0<t) :
    Tendsto (fun j => (volume.real (trial s (l j) (d j) (G j) (b j) (X j) y) -
      volume.real (trial s (l j) (d j) (G j) (b j) (X j) t))/(l j*d j))
      atTop (𝓝 (((T s y)⁻¹-(T s t)⁻¹)*
        ((∫ ω, power Y ω*F ω ∂σ (m+2))-volume.real Y*((m+2:ℕ):ℝ)*β))) := by
  have hn : 0<m+2 := by omega
  have he := (variable_diff hk hz hf hr hd hd' hl hl' hG hb hx hy ht).integral
  simp only [mul_assoc] at he
  rw [integral_const_mul] at he
  simp only [mul_sub] at he
  rw [integral_sub (QC.rate_int hk hz hf) (QC.move_int hk hz β x),
    affine_mass hn hk hz β x] at he
  refine he.congr' ?_
  filter_upwards [(variable_geometry hk hz hr hl hl' hd' hG hb hx hy).2.2,
    (variable_geometry hk hz hr hl hl' hd' hG hb hx ht).2.2] with j hj hj'
  obtain ⟨hi,hv⟩ := power_mass hn hj.1 hj.2
  obtain ⟨hi',hv'⟩ := power_mass hn hj'.1 hj'.2
  rw [integral_div,integral_sub hi hi',hv,hv',←sub_mul,mul_comm ((m+2:ℕ):ℝ),
    mul_div_mul_right _ _ (by positivity : ((m+2:ℕ):ℝ)≠0)]

end Planar.YR
