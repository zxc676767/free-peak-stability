import ODHom
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}
variable {X Y : ℕ → Set (Space 2)} {U : Dual 2 → ℝ} {a : ℕ → Dual 2 → ℝ}

variable {α : ℕ → ℝ} {d : ℝ} {x : Space 2} {u : ℕ → Space 2}

def imageLevel (G : ℕ → Profile₂) (δ α : ℕ → ℝ) (u : ℕ → Space 2)
    (a : ℕ → Dual 2 → ℝ) (j : ℕ) :=
  (fun y => (1+δ j*α j) • y+δ j • u j) '' (slice (G j) (δ j) (a j))

theorem image_eq (G : ℕ → Profile₂) (u : ℕ → Space 2)
    (a : ℕ → Dual 2 → ℝ) {j : ℕ} (hj : 0<1+δ j*α j) :
    imageLevel G δ α u a j = slice (G j) (δ j) (adapted G δ α u a j) := by
  let t := 1+δ j*α j
  have he (y : Space 2) (p : Dual 2) : p y≤supVal (G j).body p+δ j*a j p ↔
      p (t • y+δ j • u j) ≤ supVal (G j).body p+δ j*adapted G δ α u a j p := by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,adapted]
    unfold t
    constructor
    · intro h
      linarith only [mul_le_mul_of_nonneg_left h hj.le]
    intro h
    apply le_of_mul_le_mul_left _ hj
    linarith only [h]
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩ p
    exact (he v p).mp (hv p)
  intro h
  let v := t⁻¹ • (y-δ j • u j)
  have hv : t • v+δ j • u j=y := by
    unfold v
    rw [smul_inv_smul₀ (show t≠0 from hj.ne'),sub_add_cancel]
  exact ⟨v,fun p => (he v p).mpr (by rw [hv];exact h p),hv⟩

end Planar.OD
