import PABlend

noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PA
open Dimension NP NJ KY LD LY OD
open JS LU JGTV ND Ref LK LP NA
variable {K : Profile₂} {G : ℕ → Profile₂}
  {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}
  {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}
  {A B : Set (Space 2)} {ε δ q C : ℝ}


variable {a : ℕ → Dual 2 → ℝ} {V : Dual 2 → ℝ}
  {l d Δ : ℕ → ℝ} {l₀ d₀ : ℝ} {x : ℕ → Space 2} {x₀ : Space 2}

theorem fit_control (hg : closeTo K G) (ha : Sweep a V)
    (hd : ∀ j, 0 < Δ j) (ht : Tendsto Δ atTop (𝓝 0))
    (hl : Tendsto l atTop (𝓝 l₀)) (hd' : Tendsto d atTop (𝓝 d₀))
    (hx : Tendsto x atTop (𝓝 x₀)) (ξ : Space 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ D ≥ C, ∀ q : ℝ, 0 < q →
      0 < 1+Δ j*(l j+d j/q) →
      Band (G j) (width (Δ j) D q)
        (imageLevel G Δ (fun i => l i+d i/q)
          (fun i => q⁻¹ • ξ-(l i+d i/q) • x i) a j) := by
  let u := fun j => -(l j • x j)
  let w := fun j => ξ-d j • x j
  let L := adapted G Δ l u a
  let R := fun j p => adapted G Δ d w a j p-a j p
  have h₁ := adapt hg ht ha hl (u:=u) (hl.smul hx).neg
  have h₂ := adapt hg ht ha hd' (u:=w) (tendsto_const_nhds.sub (hd'.smul hx))
  have h₃ : Sweep R (fun p => d₀*supVal K.body p+V p+p (ξ-d₀ • x₀)-V p) := by
    refine ⟨fun j => (h₂.1 j).sub (ha.1 j),?_,?_⟩
    · intro j p r hr
      unfold R
      rw [h₂.2.1 j p r hr,ha.2.1 j p r hr,mul_sub]
    intro k hk q p hq
    exact (h₂.2.2 k hk q p hq).sub (ha.2.2 k hk q p hq)
  obtain ⟨C,hC,hj⟩ := blend_control hg h₁ h₃ hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hj] with j hj'
  intro D hD q hq hp
  rw [image_eq G _ a (show 0 < 1+Δ j*((fun i => l i+d i/q) j) from hp)]
  have he : adapted G Δ (fun i => l i+d i/q)
      (fun i => q⁻¹ • ξ-(l i+d i/q) • x i) a j = fun p => L j p+R j p/q := by
    funext p
    simp only [L,R,u,w,adapted,map_neg,map_sub,map_smul,smul_eq_mul]
    ring
  rw [he]
  exact hj' D hD q hq

end Planar.PA
