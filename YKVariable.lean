import YKPull
import YKStrong
import YRVariable
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YK
open Dimension NP NJ OP OQ BL
open ND Ref OR OX YR
variable {m : ℕ} {s y t z : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {d l k : ℕ → ℝ} {E β : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ} {Z : ℕ → Space (m+2)} {x : Space (m+2)}


variable {b : ℕ → ℝ} {X : ℕ → Space (m+2)}

private theorem variable_ordered (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hβ : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (hy : 0<y) (ht : 0<t) (hyt : y<t) :
    Tendsto (fun j => waste (trial s (l j) (d j) (G j) (b j) (X j) y)
      (trial s (l j) (d j) (G j) (b j) (X j) t)/(l j*d j)) atTop (𝓝 0) := by
  have hm := ZU.moving hk hz hf hr hd hd' hl hG (a:=fun _ => y) (b:=fun _ => t)
    (fun _ => hy) (fun _ => hyt)
  have hw : 0<(T s y)⁻¹-(T s t)⁻¹ := sub_pos.mpr
    (inv_lt_inv₀ (T_pos s ht) (T_pos s hy) |>.mpr (T_strict s hyt))
  obtain ⟨ha,hu⟩ := variable_parameters s hβ hx hy hl hl' hd hd'
  obtain ⟨hb,hv⟩ := variable_parameters s hβ hx ht hl hl' hd hd'
  have h := rescaled (d:=fun j => l j*d j) (r:=fun j => ZU.shift s (l j) y t)
    (a:=fun j => ratio s (l j) (d j) (b j) y) (b:=fun j => ratio s (l j) (d j) (b j) t)
    (U:=fun j => movement s (l j) (d j) (b j) (X j) y) (V:=fun j => movement s (l j) (d j) (b j) (X j) t)
    hm (ZU.shift_limit s hl' hy ht) hw ha hb hu hv
  refine h.congr' ?_
  filter_upwards [hG] with j hj
  rw [shell_identity s _ _ (b j) (X j) (hl j) hy,shell_identity s _ _ (b j) (X j) (hl j) ht,
    PC.sections (R j) (hl j) hj.2 hy,PC.sections (R j) (hl j) hj.2 ht]
  rfl

theorem variable_waste (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hβ : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (hy : 0<y) (ht : 0<t) :
    Tendsto (fun j => waste (trial s (l j) (d j) (G j) (b j) (X j) y)
      (trial s (l j) (d j) (G j) (b j) (X j) t)/(l j*d j)) atTop (𝓝 0) := by
  rcases lt_trichotomy y t with h|rfl|h
  · exact variable_ordered hk hz hf hr hd hd' hl hl' hG hβ hx hy ht h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(variable_geometry hk hz hr hl hl' hd' hG hβ hx hy).2.2] with j hj
    rw [waste_self hj.1,zero_div]
  refine (variable_ordered hk hz hf hr hd hd' hl hl' hG hβ hx ht hy h).congr' ?_
  filter_upwards with j
  rw [waste_comm]

/-- Both lattice operations on the two normalized comparison trials
have the expected signed first variation, for either order of heights. -/
theorem variable_trials (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hβ : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (hy : 0<y) (ht : 0<t) :
    let A := fun j => trial s (l j) (d j) (G j) (b j) (X j) y
    let B := fun j => trial s (l j) (d j) (G j) (b j) (X j) t
    let P := fun ω => ((T s y)⁻¹-(T s t)⁻¹)*power Y ω*(F ω-(β+nu Y 0 ω x))
    (∀ᶠ j in atTop, (PR.Solid (upper (A j) (B j)) ∧ 0∈interior (upper (A j) (B j))) ∧
      PR.Solid (A j∩B j) ∧ 0∈interior (A j∩B j)) ∧
    Strong (fun j ω => (power (upper (A j) (B j)) ω-power (B j) ω)/(((m+2:ℕ):ℝ)*(l j*d j)))
      (fun ω => max (P ω) 0) ∧
    Strong (fun j ω => (power (A j∩B j) ω-power (B j) ω)/(((m+2:ℕ):ℝ)*(l j*d j)))
      (fun ω => min (P ω) 0) := by
  intro A B P
  have ha := (variable_geometry hk hz hr hl hl' hd' hG hβ hx hy).2.2
  have hb := (variable_geometry hk hz hr hl hl' hd' hG hβ hx ht).2.2
  refine ⟨?_,strong_hull (d:=fun j => l j*d j) (by omega) ha hb
    (fun j => mul_pos (hl j) (hd j)) (variable_diff hk hz hf hr hd hd' hl hl' hG hβ hx hy ht)
      (variable_waste hk hz hf hr hd hd' hl hl' hG hβ hx hy ht)⟩
  filter_upwards [ha,hb] with j hj hj'
  exact ⟨⟨solid hj.1 hj'.1,interior_mono (left _ _) hj.2⟩,common hj.1 hj.2 hj'.1 hj'.2⟩

end Planar.YK
