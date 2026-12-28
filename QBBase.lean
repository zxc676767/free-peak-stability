import TARoot

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r N k : ℕ}


/-- Variance of the latent part, up to the ratio of the current prefix length
to the block scale. -/
def V (x : ℝ) := 1/4 - (2/9)*x + x^2/18

def target (r : ℕ) (β : ℝ) (N k : ℕ) :=
  (r:ℝ)*β*k-(k:ℝ)^2/(72*N)

def E (r : ℕ) (β : ℝ) (N k : ℕ) := ⌊target r β N k⌋₊

def X (r : ℕ) (β : ℝ) (N : ℕ) :=
  2 + Real.sqrt (18*((r:ℝ)*β*N-E r β N N)-1/2)

def D (r : ℕ) (β : ℝ) (N : ℕ) := (N:ℝ) / X r β N

structure Rate (r : ℕ) (β : ℝ) : Prop where
  pos : 0 < β
  lt : β < 1
  lower : 1 < (r:ℝ)*β
  upper : 2 < (r:ℝ)*(1-β)

theorem exists_rate (h : 0 < β) (h' : β < 1) : ∃ r, Rate r β := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max (1/β) (2/(1-β)))
  exact ⟨r,h,h',(div_lt_iff₀ h).mp ((le_max_left _ _).trans_lt hr),
    (div_lt_iff₀ (sub_pos.mpr h')).mp ((le_max_right _ _).trans_lt hr)⟩

theorem Rate.r_large (h : Rate r β) : 3 < r := by
  have a : (3:ℝ) < r := by linarith [h.lower,h.upper]
  exact_mod_cast a

@[simp] theorem E_zero (r : ℕ) (β : ℝ) (N : ℕ) : E r β N 0 = 0 := by
  simp [E,target]

theorem X_pos (r : ℕ) (β : ℝ) (N : ℕ) : 0 < X r β N := by
  unfold X;positivity

theorem D_pos (r : ℕ) (β : ℝ) (hn : 0 < N) : 0 < D r β N :=
  div_pos (by positivity) (X_pos _ _ _)

end Planar.QB
