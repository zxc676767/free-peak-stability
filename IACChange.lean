import IACRecovery
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}
open KY
variable {A : ℝ} {D : Dual n → ℝ}

variable {G : Dir n → ℝ}

theorem price_change (hn : 0<n) (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : PR.Solid C) (hz : 0∈interior C) (ht : PR.Solid T) (hw : 0∈interior T)
    (δ : ℝ) (hf : MemLp F 2 (σ n)) (hg : MemLp G 2 (σ n)) :
    (∫ ω, price K C T δ F ω ∂σ n) ≤ (∫ ω, price K C T δ G ω ∂σ n) +
      (n:ℝ)*(∫ ω, power K ω*|F ω-G ω| ∂σ n) := by
  have h₁ := price_int hn hk hi hs hz ht hw δ hg
  have hd : MemLp (fun ω => |F ω-G ω|) 2 (σ n) := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hf.sub hg).norm
  have h₂ := (QC.rate_int hk hi hd).const_mul (n:ℝ)
  rw [←integral_const_mul,←integral_add h₁ h₂]
  refine integral_mono (price_int hn hk hi hs hz ht hw δ hf) (h₁.add h₂) (fun ω => ?_)
  have hp : 0≤power K ω := pow_nonneg (ray hk hi (dir_nz ω)).1.le _
  have he : (power T ω-power C ω)/δ-(n:ℝ)*power K ω*F ω =
      ((power T ω-power C ω)/δ-(n:ℝ)*power K ω*G ω) -
        (n:ℝ)*power K ω*(F ω-G ω) := by ring
  unfold price
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul ((n:ℝ)*power K ω),abs_of_nonneg (by positivity : 0≤(n:ℝ)*power K ω)]
  simp only [mul_assoc,le_refl]

end Planar.IAC
