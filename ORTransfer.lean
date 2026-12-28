import ORBound
import OPAligned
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

open OP

/-- Strong trace on the midpoint transfers to each uniformly interior
family of sections. No rate of Hausdorff convergence is needed. -/
theorem transfer (h : Aligned X S T H δ f) {κ : ℝ} (hk : 0<κ)
    (hi : ∀ j, κ≤τ j) (hi' : ∀ j, κ≤1-τ j) :
    Tendsto (fun j => error 2 (ON.segment (S j) (T j) (τ j))
        (S j) (T j) 0 (2*δ j) f) atTop (𝓝 0) := by
  let D := fun j => ON.segment (S j) (T j) (τ j)
  have ht : ∀ j, τ j∈Icc (0:ℝ) 1 := fun j =>
    ⟨hk.le.trans (hi j), by linarith only [hk,hi' j]⟩
  have hD : ∀ j, PR.Solid (D j) := fun j => stable (h.left j) (h.right j) (ht j)
  have hn : Near X D := Near.interval h.nearA h.nearB h.body h.left h.right ht
  obtain ⟨M,hM,hc⟩ := h.quadratic
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (h.pair.and ((centers h.body h.center hD hn).and hc))
  let l := fun i : ℕ => i+N
  have hm : StrictMono l := fun _ _ h => Nat.add_lt_add_right h N
  have hp : ∀ j, Pair ((S ∘ l) j) ((T ∘ l) j) ((H ∘ l) j) :=
    fun j => (hN (l j) (Nat.le_add_left _ _)).1
  have hw := fun j => (hN (l j) (Nat.le_add_left _ _)).2
  have hs : Near X (S ∘ l) := h.nearA.comp hm.tendsto_atTop
  have hu : Near X (T ∘ l) := h.nearB.comp hm.tendsto_atTop
  have hh : Near X (H ∘ l) := h.nearC.comp hm.tendsto_atTop
  unfold Near at hn
  have hd : Near X (D ∘ l) := hn.comp hm.tendsto_atTop
  rw [← tendsto_add_atTop_iff_nat N]
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  let I := ∫ ω, f ω^2 ∂σ (m+2)
  let P := fun r : ℝ => 3*(1/κ^2+1/κ)^2*r*M + 3*r^2*I
  have cp : Continuous P := by unfold P; fun_prop
  have ep : ∀ᶠ r in 𝓝[>] (0:ℝ), P r<e :=
    cp.continuousWithinAt.tendsto.eventually_lt_const (by simpa [P] using he)
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r := self_mem_nhdsWithin
  obtain ⟨r,hr,hpr⟩ := (ev.and ep).exists
  have ht' : Tendsto (fun j => 3*(1/κ^2+1/κ)^2*r*M +
      3*(1/κ)^2*error 2 (H (l j)) (S (l j)) (T (l j)) 0 (2*δ (l j)) f +
      3*r^2*I) atTop (𝓝 (P r)) := by
    simpa only [P,mul_zero,add_zero,Function.comp_apply] using
      (((h.trace.comp hm.tendsto_atTop).const_mul (3*(1/κ)^2)).const_add
        (3*(1/κ^2+1/κ)^2*r*M)).add_const (3*r^2*I)
  filter_upwards [loss_small h.body h.center hp hs hu hh hr,
    weight_close h.body h.center (fun j => (hp j).c) (fun j => hD (l j))
      (fun j => (hp j).c0) (fun j => (hw j).1) hh hd hr,
    ht'.eventually_lt_const hpr] with j h₁ h₂ h₃
  have hq : (∫ ω : Dir (m+2), OP.loss (S (l j)) (T (l j)) (H (l j)) ω.1 ∂σ (m+2))
      ≤ M*(2*δ (l j))^2 :=
    (hw j).2.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (δ (l j))]) hM.le)
  have h₀ : 0≤error 2 (D (l j)) (S (l j)) (T (l j)) 0 (2*δ (l j)) f :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h₀]
  exact (transfer_bound hk (hi (l j)) (hi' (l j)) (hp j) rfl (hD (l j))
    (hw j).1 (good_two h.square) (mul_pos (by norm_num) (h.pos (l j))) hr hq h₁ h₂).trans_lt h₃

end Planar.OR
