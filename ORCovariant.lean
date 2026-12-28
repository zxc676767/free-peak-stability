import ORTilt
import OPNormal
import OPTransfer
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
theorem sup_dual (ha : PR.Solid A) (ht : 0<t) (p : Dual n) :
    supVal A (t • p)=t*supVal A p := by
  obtain ⟨x,hx,he,hx'⟩ := sup_bound ha p
  obtain ⟨y,hy,hf,hy'⟩ := sup_bound ha (t • p)
  rw [hf,he]
  exact le_antisymm (mul_le_mul_of_nonneg_left (hx' _ hy) ht.le) (hy' _ hx)

theorem scale_nu (ha : PR.Solid A) (hz : 0∈interior A) (ht : 0<t) :
    ∀ᵐ ω ∂σ n, nu (t • A) 0 ω=t⁻¹ • nu A 0 ω := by
  have hb := solid_scaled ha ht
  have h₀ : 0∈interior (t • A) := by
    rw [interior_smul₀ ht.ne']
    exact ⟨0,hz,smul_zero _⟩
  filter_upwards [unique_nu hb h₀,sphere_touch ha hz] with ω hω h
  have hu := hω 1 zero_lt_one
  rw [one_smul] at hu
  symm
  refine hu.2 _ ⟨h.nz,?_,?_⟩
  · rw [sup_scaled ha ht,sup_dual ha (inv_pos.mpr ht),h.support,mul_one,
      mul_inv_cancel₀ ht.ne']
  rw [gauge_smul_left_of_nonneg ht.le,Pi.smul_apply,←h.eq]
  rfl

theorem scale_affine (ha : PR.Solid A) (hb : PR.Solid B)
    (h₁ : 0<a) (h₂ : 0<b) (ht : t∈Ioo (0:ℝ) 1)
    (hz : 0∈interior (ON.segment A B (tilt a b t))) :
    ∀ᵐ ω ∂σ n,
      let p := nu (ON.segment A B (tilt a b t)) 0 ω
      let q := nu (ON.segment (a • A) (b • B) t) 0 ω
      supVal (b • B) q-supVal (a • A) q =
        a*b/lam a b t^2*(supVal B p-supVal A p)+(b-a)/lam a b t := by
  have hl := lam_pos h₁ h₂ ht
  have hi := Ioo_subset_Icc_self (tilt_mem h₁ h₂ ht)
  have hc := stable ha hb hi
  rw [tilt_segment A B h₁ h₂ ht]
  filter_upwards [scale_nu hc hz hl,sphere_touch hc hz] with ω hω hw
  dsimp only
  rw [hω,sup_scaled hb h₂,sup_scaled ha h₁,sup_dual hb (inv_pos.mpr hl),
    sup_dual ha (inv_pos.mpr hl)]
  have he := hw.support
  rw [support ha hb hi] at he
  generalize supVal A _ = u at he ⊢
  generalize supVal B _ = v at he ⊢
  have hc' : (1-t)*a*u+t*b*v=lam a b t := by
    have hh := congrArg (fun x : ℝ => lam a b t*x) he
    dsimp only [tilt] at hh
    field_simp at hh
    unfold lam at hh ⊢
    linarith only [hh]
  field_simp
  have hu := congrArg (fun y : ℝ => ((b-a)*lam a b t^2)*y) hc'
  dsimp only at hu
  unfold lam at hu ⊢
  linarith only [hu]

end Planar.OR
