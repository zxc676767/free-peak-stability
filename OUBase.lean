import OULayers
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON
variable {n m : ℕ} {A B K D : Set (Space n)} {p : Dual n}
  {X Y Z W : Set (Space (m+2))} {x t a b τ r c : ℝ}

theorem homothetic_path {s : ℝ} (hk : PR.Solid K) (hd : PR.Solid D)
    (ha : PR.Solid A) (hs : 0<1+s-r) (hr : 0≤r)
    (hu : ∀ p, supVal A p=(1+s-r)*supVal K p+r*supVal D p) :
    (∀ t∈Icc (0:ℝ) 1, (path K A).eval t=(1+s*t)^n*(path K D).eval (r*t/(1+s*t))) ∧
    (∀ t∈Icc (0:ℝ) 1, 0<1+s*t) := by
  have hl (t) (ht : t∈Icc (0:ℝ) 1) : r*t<1+s*t := by
    rcases ht.1.eq_or_lt with hh|hh
    · rw [←hh,mul_zero,mul_zero,add_zero];exact zero_lt_one
    linarith only [mul_pos hs hh,ht.2]
  have hp (t) (ht : t∈Icc (0:ℝ) 1) := (mul_nonneg hr ht.1).trans_lt (hl t ht)
  refine ⟨?_,hp⟩
  intro t ht
  have h₂ := hp t ht
  have hi : r*t/(1+s*t) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg hr ht.1) h₂.le,(div_lt_one h₂).mpr (hl t ht) |>.le⟩
  have he : ON.segment K A t=(1+s*t) • ON.segment K D (r*t/(1+s*t)) := by
    apply eq_support (stable hk ha ht) (solid_scaled (stable hk hd hi) h₂)
    intro p
    rw [support hk ha ht,hu,sup_scaled (stable hk hd hi) h₂,support hk hd hi]
    rw [mul_add (1+s*t),←mul_assoc,←mul_assoc,mul_sub,mul_one,
      mul_div_cancel₀ _ h₂.ne']
    ring
  rw [value hk ha ht,value hk hd hi,he,NI.smul_volume _ h₂.le]

theorem chord_energy (hX : PR.Solid X) (hY : PR.Solid Y) (hx : x∈Ioo (0:ℝ) 1) :
    Q (ON.segment X Y x) ((1-x)⁻¹ • ON.segment X Y x) ((1-x)⁻¹ • Y) =
      Q (ON.segment X Y x) X Y := by
  have hc := inv_pos.mpr (sub_pos.mpr hx.2)
  have hk := stable hX hY (Ioo_subset_Icc_self hx)
  have hd : Diff X Y ((1-x)⁻¹ • ON.segment X Y x) ((1-x)⁻¹ • Y) 1 := by
    intro p
    rw [direction hX hY hx,sup_scaled hk hc,div_eq_mul_inv]
    ring
  have he : Diff X Y X Y 1 := fun _ => (one_mul _).symm
  exact (identify hX hY (solid_scaled hk hc) (solid_scaled hY hc) hd zero_lt_one hx).trans
    (identify hX hY hX hY he zero_lt_one hx).symm

end Planar.OU