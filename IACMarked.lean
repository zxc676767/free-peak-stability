import IACAligned
import IACCost
import OQNear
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

variable {J : ℕ → Set (Space n)} {t : ℝ} {E : Dir n → ℝ}

theorem segment_mem (h : OP.Aligned K S H J d F)
    (ht : t∈Icc (0:ℝ) 1) (hm : ∀ᶠ j in atTop, Z j∈ON.segment (S j) (H j) t)
    (hZ : Tendsto Z atTop (𝓝 x)) : x∈K := by
  have h₁ : Near K S := h.nearA
  have h₂ : Near K H := h.nearB
  have ha := h₁.mix h₂ h.body h.body h.left h.right ht
  have hx := marked_limit (OQ.stable h.body h.body ht)
    (fun j => OQ.stable (h.left j) (h.right j) ht) ha hZ hm
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩ := hx
  exact h.body.convex hu hv (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

/-- Pointed segment of aligned endpoint bodies. No contact-integral assumption
is imposed. At the midpoint t = 1/2 only the sign of the correction matters. -/
theorem aligned_fit [Nontrivial (Space n)] (hn : 0<n) (h : OP.Aligned K S H J d F)
    (ht : t∈Icc (0:ℝ) 1) (hm : ∀ᶠ j in atTop, Z j∈ON.segment (S j) (H j) t)
    (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D)
    (hsign : ∀ᵐ ω ∂σ n, nu K 0 ω x=1 → (2*t-1)*F ω≤field K D ω) :
    Tendsto (fun j => volume.real
      (adjoin (cut (J j) (d j) D) (Z j) \ cut (J j) (d j) D)/d j) atTop (𝓝 0) :=
  obstacle_fit hn h.body h.center (aligned_bodies h) h.nearC h.pos h.scale
    (segment_mem h ht hm hZ) hZ hc ((h.square.integrable (by norm_num)).const_mul (2*t-1))
    hsign (aligned_violation h ht hm)

theorem aligned_budget [Nontrivial (Space n)] (hn : 0<n) (h : OP.Aligned K S H J d F)
    (ht : t∈Icc (0:ℝ) 1) (hm : ∀ᶠ j in atTop, Z j∈ON.segment (S j) (H j) t)
    (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D)
    (he : MemLp E 2 (σ n)) (he₀ : ∀ᵐ ω ∂σ n, 0≤E ω)
    (hsign : ∀ᵐ ω ∂σ n, nu K 0 ω x=1 → (2*t-1)*F ω ≤ field K D ω+E ω) :
    ∀ e>0, ∀ᶠ j in atTop, volume.real
      (adjoin (cut (J j) (d j) D) (Z j) \ cut (J j) (d j) D)/d j <
      (∫ ω, power K ω*E ω ∂σ n)+e :=
  contact_budget hn h.body h.center (aligned_bodies h) h.nearC h.pos h.scale
    (segment_mem h ht hm hZ) hZ hc ((h.square.integrable (by norm_num)).const_mul (2*t-1))
    he he₀ hsign (aligned_violation h ht hm)

theorem marked_fit [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hZ : Tendsto Z atTop (𝓝 x)) (hm : ∀ᶠ j in atTop, Z j∈S j)
    (hc : Continuous D) (hsign : ∀ᵐ ω ∂σ n, nu K 0 ω x=1 → 0≤field K D ω) :
    Tendsto (fun j => volume.real
      (adjoin (cut (S j) (d j) D) (Z j) \ cut (S j) (d j) D)/d j) atTop (𝓝 0) := by
  refine obstacle_fit (F:=0) hn hk hi hs hS hd ht (marked_limit hk hs hS hZ hm)
    hZ hc (integrable_zero _ _ _) hsign ?_
  obtain ⟨_,_,hss⟩ := PC.inner hk hi hs hS
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hm,hss] with j hj hj'
  rw [←integral_zero (Dir n) ℝ (μ:=σ n)]
  apply integral_congr_ae
  filter_upwards [sphere_touch (hs j) hj'.1] with ω hw
  have hu := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((sup_mem (hs j) hj _).trans_eq hw.support)) (hd j).le
  exact (max_eq_right (sub_nonpos.mpr hu)).symm

end Planar.IAC
