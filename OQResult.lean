import OQMoving
import OQRealization

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

open NJ NP
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T L : ℕ → Set (Space (m+2))}

variable {k : ℕ} {z : Space (m+2)} {f : Dir (m+2) → ℝ} {E : ℝ}

/-- Finite ridge tests characterize the moving-base relaxation exactly.
In the reverse direction the supports of the test can be completely
unrelated to the normal directions of the base. -/
theorem FiniteTest.moving (hx : PR.Solid X) (hw : Good k f) (h : FiniteTest X z k f E) :
    Moving X z k f E := by
  intro c hc
  obtain ⟨ε,he,hb⟩ := h.general hx hw hc
  refine ⟨ε,he,?_⟩
  intro Y Z W hy hZ hW hz hd hl
  have ht : (1/2:ℝ)∈Ioo 0 1 := by constructor <;> norm_num
  have hi := fun j => Ioo_subset_Icc_self (shrink_in j)
  let U := fun j => ON.segment Y Z (shrink j)
  let V := fun j => ON.segment Y W (shrink j)
  have hu (j) : PR.Solid (U j) := stable hy hZ (hi j)
  have hv (j) : PR.Solid (V j) := stable hy hW (hi j)
  have hU : Near Y U := collapse hy hZ hi shrink_lim
  have hV : Near Y V := collapse hy hW hi shrink_lim
  have hi' := Ioo_subset_Icc_self ht
  have hm := hU.same hV hy hu hv hi'
  have hk := fun j => stable (hu j) (hv j) hi'
  have hℓ := loss_limit hy hZ hW hk (fun _ => hZ) (fun _ => hW) hm (constant_near _)
    (constant_near _) hz hw 1
  refine ge_of_tendsto (realize hy hZ hW ht) ?_
  filter_upwards [shrink_lim.eventually_lt_const he,centers hy hz hk hm,hU.move hy hx hd,
    hV.move hy hx hd,hℓ.eventually_lt_const hl] with j hj h₀ h₁ h₂ h₃
  refine hb _ _ (hu j) (hv j) _ ⟨(shrink_in j).1,hj⟩ _ ht h₀ h₁ h₂ ?_
  have hd : Diff (U j) (V j) Z W (shrink j) := by
    intro p
    unfold U V
    rw [support hy hW (hi j),support hy hZ (hi j)]
    ring
  rw [convert_error hd (shrink_in j).1]
  exact h₃

theorem finite_iff (hx : PR.Solid X) (hw : Good k f) :
    FiniteTest X z k f E ↔ Moving X z k f E :=
  ⟨FiniteTest.moving hx hw,Moving.finite hx⟩

/-- The fixed-parameter hypothesis only asks for convergence of radial
support traces. It may be used with L¹ or L² convergence. -/
theorem lower (hx : PR.Solid X) (hz : z∈interior X)
    (h : Moving X z k f E) (hs : ∀ j, PR.Solid (S j)) (ht : ∀ j, PR.Solid (T j))
    (hS : Near X S) (hT : Near X T) (hd : ∀ j, 0<δ j) (hd' : Tendsto δ atTop (𝓝 0))
    (hb : Samples S T δ)
    (he : ∀ r∈Ioo (0:ℝ) 1, Tendsto (fun j => error k (ON.segment (S j) (T j) r)
      (S j) (T j) z (δ j) f) atTop (𝓝 0))
    (hu : 0≤u) (hv : v≤1) (hr : t∈Ioo u v)
    (ha : a<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*(t-u)*(v-t)*E) :
    ∀ᶠ j in atTop, a<excess (S j) (T j) (δ j) t-chord (excess (S j) (T j) (δ j)) u v t := by
  refine OQ.transfer hs ht hd hd' hb ?_ hu hv hr ha
  intro r hi c hc
  exact h.lsc hx hz hs ht hS hT hd (τ:=fun _ => r) (fun _ => hi) (he r hi) hc

end Planar.OQ
