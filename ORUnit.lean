import ORLimit
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

def volRadius (A : Set (Space n)) := (volume.real A)^(1/(n:ℝ))
def multiplier (A : Set (Space n)) := (volRadius A)⁻¹
def unitBody (A : Set (Space n)) := multiplier A • A

theorem vol_pos (ha : PR.Solid A) : 0<volRadius A := Real.rpow_pos_of_pos ha.pos _
theorem multi_pos (ha : PR.Solid A) : 0<multiplier A := inv_pos.mpr (vol_pos ha)
theorem unit_solid (ha : PR.Solid A) : PR.Solid (unitBody A) :=
  solid_scaled ha (multi_pos ha)
theorem unit_poly (ha : PR.Solid A) (hp : ON.Polytope A) : ON.Polytope (unitBody A) :=
  poly_scale hp (multi_pos ha)

theorem unit_mass (hx : PR.Solid X) : volume.real (unitBody X)=1 := by
  rw [unitBody,NI.smul_volume _ (multi_pos hx).le,multiplier,inv_pow,
    volRadius,one_div,Real.rpow_inv_natCast_pow hx.pos.le (by omega),inv_mul_cancel₀ hx.pos.ne']

theorem multi_lim (hk : PR.Solid K) (hu : ∀ j, PR.Solid (U j))
    (h : Near K U) (h₁ : volume.real K=1) :
    Tendsto (fun j => multiplier (U j)) atTop (𝓝 1) := by
  have hm := h.mass hk hu
  rw [h₁] at hm
  have hq := hm.rpow_const (p:=1/(n:ℝ)) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hq
  simpa only [inv_one] using hq.inv₀ one_ne_zero

theorem vol_scale (X : Set (Space (m+2))) (ha : 0<a) :
    volRadius (a • X)=a*volRadius X := by
  rw [volRadius,NI.smul_volume X ha.le,Real.mul_rpow (pow_nonneg ha.le _) measureReal_nonneg,
    one_div,Real.pow_rpow_inv_natCast ha.le (by omega),volRadius,one_div]

theorem chord_end (ha : PR.Solid A) (hb : PR.Solid B) (t : ℝ) :
    chord (size A B) 0 1 t=(1-t)*volRadius A+t*volRadius B := by
  have hu : ON.segment A B 0=A := by
    rw [ON.segment,sub_zero,one_smul,Set.zero_smul_set hb.nonempty,add_zero]
  have hv : ON.segment A B 1=B := by
    rw [ON.segment,sub_self,one_smul,Set.zero_smul_set ha.nonempty,zero_add]
  rw [chord,size,size,hu,hv,sub_zero,sub_zero,div_one]
  rfl

end Planar.OR
