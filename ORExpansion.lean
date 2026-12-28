import ORResult
import ORExcess
import OPMass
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

open OP
variable {M d g l z' : ℝ} {F : Dir n → ℝ}

theorem expansion (he : 0<ε) (hd : 0<d) (hl : 0≤l) (hm : l≤M)
    (hn : 0≤a) (hb : 0≤b)
    (h : u ≤ l*(1+a*d*g+b*(d*g)^2)) :
    u ≤ l + d*(a*(l*z') + (M*a/ε)*(ε^2+|g-z'|^2) +
      (M*b*2*d)*(|g-z'|^2+z'^2)) := by
  have hp : 0≤M := hl.trans hm
  have h₁ : ε*(g-z')≤ε^2+(g-z')^2 := by
    nlinarith only [sq_nonneg (ε-(g-z')),sq_nonneg ε,sq_nonneg (g-z')]
  have h₂ : g^2≤2*((g-z')^2+z'^2) := by nlinarith only [sq_nonneg (g-2*z')]
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by rw [le_div_iff₀' he];exact h₁ : g-z'≤(ε^2+(g-z')^2)/ε) hl) (mul_nonneg hn hd.le)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (by positivity : 0≤(ε^2+(g-z')^2)/ε)) (mul_nonneg hn hd.le)
  have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul hm h₂ (sq_nonneg _) hp)
    (mul_nonneg hb (sq_nonneg d))
  rw [sq_abs]
  simp only [div_eq_mul_inv] at h₃ h₄ ⊢
  linarith only [h,h₃,h₄,h₅]

theorem expansion_ray (h : Pair A B C) {ω : Dir n} (hw : Touch C ω.1 p)
    (hd : 0<d) :
    power A ω ≤ power C ω*(1+(n:ℝ)/2*d*((supVal A p-supVal B p)/d) +
      (penalty n/4)*(d*((supVal A p-supVal B p)/d))^2) := by
  obtain ⟨hu,hA,_⟩ := ray_compare h hw
  have hp := pow_le_pow_left₀ (ray h.a h.a0 hw.nz).1.le hA n
  rw [mul_pow] at hp
  have he := sup_midpoint h.a h.b h.c h.mid p
  rw [hw.support] at he
  have hh : supVal A p-supVal B p=2*(supVal A p-1) := by linarith only [he]
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (ray h.c h.c0 hw.nz).1.le _))
  rw [hh,mul_assoc,mul_div_cancel₀ _ hd.ne']
  linarith only [power_taylor hu n]

theorem root_growth (ha : PR.Solid A) (hc : PR.Solid C) (hn : 0<n) :
    n*(volume.real C)*(volRadius A-volRadius C) ≤
      volRadius C*(volume.real A-volume.real C) := by
  have hp := vol_pos ha
  have hq := vol_pos hc
  have hh := one_add_mul_le_pow (show (-2:ℝ)≤volRadius A/volRadius C-1 by
    linarith only [div_pos hp hq]) n
  rw [add_sub_cancel,div_pow,show volRadius A^n=volume.real A from
    CX.rroot measureReal_nonneg hn,show volRadius C^n=volume.real C from
    CX.rroot measureReal_nonneg hn] at hh
  have hv := hc.pos
  field_simp at hh
  linarith only [(div_le_div_iff₀ hq hv).mp hh]

end Planar.OR
