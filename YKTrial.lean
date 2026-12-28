import YKVariable
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YK
open Dimension NP NJ OP OQ BL
open ND Ref OR OX YR
variable {m : ℕ} {s y t z : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {d l k : ℕ → ℝ} {E β : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ} {Z : ℕ → Space (m+2)} {x : Space (m+2)}


theorem trial_waste (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (β : ℝ) (x : Space (m+2)) (hy : 0<y) (ht : 0<t) :
    Tendsto (fun j => waste (trial s (l j) (d j) (G j) β x y)
      (trial s (l j) (d j) (G j) β x t)/(l j*d j)) atTop (𝓝 0) :=
  variable_waste hk hz hf hr hd hd' hl hl' hG
    (tendsto_const_nhds (x:=β)) (tendsto_const_nhds (x:=x)) hy ht

theorem trials (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (β : ℝ) (x : Space (m+2)) (hy : 0<y) (ht : 0<t) :
    let A := fun j => trial s (l j) (d j) (G j) β x y
    let B := fun j => trial s (l j) (d j) (G j) β x t
    let P := fun ω => ((T s y)⁻¹-(T s t)⁻¹)*power Y ω*(F ω-(β+nu Y 0 ω x))
    (∀ᶠ j in atTop, (PR.Solid (upper (A j) (B j)) ∧ 0∈interior (upper (A j) (B j))) ∧
      PR.Solid (A j∩B j) ∧ 0∈interior (A j∩B j)) ∧
    Strong (fun j ω => (power (upper (A j) (B j)) ω-power (B j) ω)/(((m+2:ℕ):ℝ)*(l j*d j)))
      (fun ω => max (P ω) 0) ∧
    Strong (fun j ω => (power (A j∩B j) ω-power (B j) ω)/(((m+2:ℕ):ℝ)*(l j*d j)))
      (fun ω => min (P ω) 0) :=
  variable_trials hk hz hf hr hd hd' hl hl' hG
    (tendsto_const_nhds (x:=β)) (tendsto_const_nhds (x:=x)) hy ht

variable {b : ℕ → ℝ} {X : ℕ → Space (m+2)}

/-- The same two bodies work for every observation height z.
The signed difference is oriented from the observation to the fitted body. -/
theorem variable_all (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hβ : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (hy : 0<y) (ht : 0<t) :
    let C := fun z j => trial s (l j) (d j) (G j) (b j) (X j) z
    let P := fun z ω => ((T s z)⁻¹-(T s t)⁻¹)*power Y ω*(F ω-(β+nu Y 0 ω x))
    ∀ z>0, Strong (fun j ω =>
      (power (C z j) ω - power (upper (C y j) (C t j)) ω)/(((m+2:ℕ):ℝ)*(l j*d j)))
      (fun ω => P z ω-max (P y ω) 0) ∧
    Strong (fun j ω =>
      (power (C z j) ω - power (C y j ∩ C t j) ω)/(((m+2:ℕ):ℝ)*(l j*d j)))
      (fun ω => P z ω-min (P y ω) 0) := by
  intro C P z hz'
  obtain ⟨_,ha,hb⟩ := variable_trials hk hz hf hr hd hd' hl hl' hG hβ hx hy ht
  have hw := variable_diff hk hz hf hr hd hd' hl hl' hG hβ hx hz' ht
  exact ⟨(hw.sub ha).congr (Eventually.of_forall fun _ _ => by rw [←sub_div,
      sub_sub_sub_cancel_right]) (fun _ => rfl),
    (hw.sub hb).congr (Eventually.of_forall fun _ _ => by rw [←sub_div,sub_sub_sub_cancel_right])
      (fun _ => rfl)⟩

theorem all_heights (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (β : ℝ) (x : Space (m+2)) (hy : 0<y) (ht : 0<t) :
    let C := fun z j => trial s (l j) (d j) (G j) β x z
    let P := fun z ω => ((T s z)⁻¹-(T s t)⁻¹)*power Y ω*(F ω-(β+nu Y 0 ω x))
    ∀ z>0, Strong (fun j ω =>
      (power (C z j) ω - power (upper (C y j) (C t j)) ω)/(((m+2:ℕ):ℝ)*(l j*d j)))
      (fun ω => P z ω-max (P y ω) 0) ∧
    Strong (fun j ω =>
      (power (C z j) ω - power (C y j ∩ C t j) ω)/(((m+2:ℕ):ℝ)*(l j*d j)))
      (fun ω => P z ω-min (P y ω) 0) :=
  variable_all hk hz hf hr hd hd' hl hl' hG
    (tendsto_const_nhds (x:=β)) (tendsto_const_nhds (x:=x)) hy ht

end Planar.YK
