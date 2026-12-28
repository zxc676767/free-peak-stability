import ODSweep
import ODSigned
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}
variable {X Y : ℕ → Set (Space 2)} {U : Dual 2 → ℝ} {a : ℕ → Dual 2 → ℝ}

theorem Sweep.signed_limit (hg : closeTo K G) (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    {c : ℕ → Dual 2 → ℝ} {V : Dual 2 → ℝ}
    (hx : Sweep a U)
    (hy : Sweep c V) :
    Tendsto (fun j => (volume.real (slice (G j) (δ j) (a j))-volume.real (slice (G j) (δ j) (c j))) /δ j) atTop
      (𝓝 (∫ ω, (K.r ω)^2*(U (normal K ω)-V (normal K ω)) ∂σ 2)) := by
  obtain ⟨M,hM,hx'⟩ := hx.vary hg hd ht
  obtain ⟨D,hD,hy'⟩ := hy.vary hg hd ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx'.and hy')
  let l := fun i : ℕ => i+N
  have hm : StrictMono l := fun _ _ h => Nat.add_lt_add_right h N
  choose H he hh using fun i => (hN (l i) (Nat.le_add_left _ _)).1
  choose L hl hl' using fun i => (hN (l i) (Nat.le_add_left _ _)).2
  have hk : closeTo K (G ∘ l) := by
    unfold closeTo at *
    exact hg.comp hm.tendsto_atTop
  have hu' : TraceLimit K (fun j p (_ : Space 2) => a (l j) p)
      (fun ω => U (normal K ω)) :=
    Eventually.of_forall fun _ _ _ h _ => hx.2.2 l hm _ _ h
  have hv' : TraceLimit K (fun j p (_ : Space 2) => c (l j) p)
      (fun ω => V (normal K ω)) :=
    Eventually.of_forall fun _ _ _ h _ => hy.2.2 l hm _ _ h
  have hp := signed_cost (G:=G ∘ l) (δ:=δ ∘ l) hk hM.le hD.le
    (fun j => hd _) (ht.comp hm.tendsto_atTop) hh hl' hu' hv'
  rw [← tendsto_add_atTop_iff_nat N]
  exact hp.congr' (Eventually.of_forall (fun j => by simp only [Function.comp_apply,he,hl,l]))

end Planar.OD
