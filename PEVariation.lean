import PESweep
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M R t : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ}
  {U V : Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

def traceAt (K : Profile₂) (U : Dual 2 → Space 2 → ℝ) (ω : Dir 2) :=
  U (normal K ω) (K.r ω • ω.1)

def variation (K : Profile₂) (U : Dual 2 → Space 2 → ℝ) :=
  ∫ ω, (K.r ω)^2*traceAt K U ω ∂σ 2

theorem Sweep.both (hg : closeTo K G) (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hx : Sweep b U) (hy : Sweep g V) :
    Tendsto (fun j => (volume.real (slice (G j) (δ j) (b j))-
        volume.real (slice (G j) (δ j) (g j))) /δ j) atTop
      (𝓝 (∫ ω, (K.r ω)^2*(traceAt K U ω-traceAt K V ω) ∂σ 2)) ∧
    Tendsto (fun j => cost volume (slice (G j) (δ j) (b j))
      (slice (G j) (δ j) (g j)) /δ j) atTop
      (𝓝 (∫ ω, (K.r ω)^2*|traceAt K U ω-traceAt K V ω| ∂σ 2)) := by
  obtain ⟨M,hM,_,_,hx'⟩ := hx.vary hg hd ht
  obtain ⟨D,hD,_,_,hy'⟩ := hy.vary hg hd ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx'.and hy')
  let l := fun i : ℕ => i+N
  have hm : StrictMono l := fun _ _ h => Nat.add_lt_add_right h N
  choose H he hh _ using fun i => (hN (l i) (Nat.le_add_left _ _)).1
  choose L hl hl' _ using fun i => (hN (l i) (Nat.le_add_left _ _)).2
  have hk : closeTo K (G ∘ l) := by
    unfold closeTo at *
    exact hg.comp hm.tendsto_atTop
  have hu := (hx.restrict hm).trace K
  have hv := (hy.restrict hm).trace K
  have hp := signed_cost (G:=G ∘ l) (δ:=δ ∘ l) hk hM.le hD.le
    (fun j => hd _) (ht.comp hm.tendsto_atTop) hh hl' hu hv
  have hq := two_cost (G:=G ∘ l) (δ:=δ ∘ l) hk hM.le hD.le
    (fun j => hd _) (ht.comp hm.tendsto_atTop) hh hl' hu hv
  constructor
  · rw [← tendsto_add_atTop_iff_nat N]
    exact hp.congr' (Eventually.of_forall (fun j => by simp only [Function.comp_apply,he,hl,l]))
  rw [← tendsto_add_atTop_iff_nat N]
  exact hq.congr' (Eventually.of_forall (fun j => by simp only [Function.comp_apply,he,hl,l]))

theorem Sweep.mass_limit (hg : closeTo K G) (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hx : Sweep b U) :
    Tendsto (fun j => (volume.real (slice (G j) (δ j) (b j))-volume.real (G j).body)/δ j)
      atTop (𝓝 (variation K U)) := by
  have hz : Sweep (fun _ _ _ => 0) (fun _ _ => 0) :=
    .lift ⟨fun _ => continuous_const,fun _ _ _ _ => (mul_zero _).symm,
      fun _ _ _ _ _ => tendsto_const_nhds⟩
  have he (j : ℕ) : slice (G j) (δ j) (fun _ _ => 0)=(G j).body := by
    ext x
    simp only [slice,mul_zero,add_zero,mem_setOf_eq]
    exact ⟨NL.from_ht (OD.solid _),fun h p => NL.le_ht (OD.solid _) h p⟩
  simpa only [variation,traceAt,he,sub_zero] using (Sweep.both hg hd ht hx hz).1

end Planar.PE
