import ODControl
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}
variable {X Y : ℕ → Set (Space 2)} {U : Dual 2 → ℝ} {a : ℕ → Dual 2 → ℝ}

def MovesTo (a : ℕ → Dual 2 → ℝ) (U : Dual 2 → ℝ) :=
  ∀ l : ℕ → ℕ, StrictMono l → ∀ (x : ℕ → Dual 2) (y : Dual 2),
    Tendsto x atTop (𝓝 y) → Tendsto (fun j => a (l j) (x j)) atTop (𝓝 (U y))

theorem Motion.fit (hg : closeTo K G) (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hx : Motion G X δ a) (hu : MovesTo a U) (hb : 0≤B)
    (hl : ∀ j, Perturb (G j) (L j) B (δ j) (g j)) (hf : ∀ l : ℕ → ℕ, StrictMono l → TraceLimit K (g ∘ l) f) :
    Tendsto (fun j => cost volume (X j) (L j).body /δ j) atTop
      (𝓝 (∫ ω, (K.r ω)^2*|U (normal K ω)-f ω| ∂σ 2)) := by
  obtain ⟨M,hM,hx'⟩ := hx.perturb hg hd ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp hx'
  let l := fun i : ℕ => i+N
  have hm : StrictMono l := fun _ _ h => Nat.add_lt_add_right h N
  choose H he hh using fun i => hN (l i) (Nat.le_add_left _ _)
  have hk : closeTo K (G ∘ l) := by
    unfold closeTo at *
    exact hg.comp hm.tendsto_atTop
  have hu' : TraceLimit K (fun j p (_ : Space 2) => a (l j) p)
      (fun ω => U (normal K ω)) :=
    Eventually.of_forall fun _ _ _ h _ => hu l hm _ _ h
  have hp := two_cost (G:=G ∘ l) (L:=L ∘ l) (δ:=δ ∘ l) hk hM.le hb
    (fun j => hd _) (ht.comp hm.tendsto_atTop) hh (fun j => hl (l j)) hu' (hf _ hm)
  rw [← tendsto_add_atTop_iff_nat N]
  exact hp.congr' (Eventually.of_forall (fun j => by simp only [Function.comp_apply,he,l]))

end Planar.OD
