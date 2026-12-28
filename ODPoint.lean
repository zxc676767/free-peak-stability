import ODCommon
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

variable {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}


variable {x : ℕ → Space 2} {a b₁ : ℕ → Dual 2 → ℝ} {U₁ : Dual 2 → ℝ}

theorem extract_foot (hg : closeTo K G) (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (ha : Sweep a U) (hx : ∀ᶠ j in atTop, x j ∈ slice (G j) (δ j) (a j)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ y∈K.body, Tendsto (x ∘ k) atTop (𝓝 y) := by
  have hh := base_sweep hg
  let S := sphere (0 : Dual 2) 1
  obtain ⟨C,hC,hb⟩ := compact_bound hh.2.2 S (isCompact_sphere _ _)
  obtain ⟨D,hD,hv⟩ := compact_bound ha.2.2 S (isCompact_sphere _ _)
  have he : ∀ᶠ j in atTop, x j ∈ closedBall 0 (C+D) := by
    filter_upwards [hx,hb,hv,ht.eventually_lt_const zero_lt_one] with j hj h₁ h₂ h₃
    rw [mem_closedBall,dist_zero_right]
    by_cases hz' : x j=0
    · rw [hz',norm_zero];positivity
    obtain ⟨p,hp,hp'⟩ := exists_dual_vector ℝ (x j) hz'
    have hi : p∈S := by simp [S,hp]
    change p (x j) = ‖x j‖ at hp'
    rw [← hp']
    exact (hj p).trans (add_le_add (le_trans (le_abs_self _) (h₁ p hi))
      ((mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (h₂ p hi)) (hd j).le).trans
        (mul_le_of_le_one_left hD.le h₃.le)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let q := fun j : ℕ => j+N
  have hq : StrictMono q := fun _ _ h => Nat.add_lt_add_right h _
  obtain ⟨y,_,k,hk,hy⟩ := (isCompact_closedBall 0 (C+D)).tendsto_subseq
    (x := x ∘ q) (fun j => hN (q j) (Nat.le_add_left _ _))
  have hl := hq.comp hk
  refine ⟨q ∘ k,hl,y,NL.from_ht (solid K) ?_,hy⟩
  intro p
  have h₀ := (hh.2.2 _ hl _ p tendsto_const_nhds).add
    ((ht.comp hl.tendsto_atTop).mul (ha.2.2 _ hl _ p tendsto_const_nhds))
  rw [zero_mul,add_zero] at h₀
  exact le_of_tendsto_of_tendsto ((p.continuous.tendsto y).comp hy) h₀
    ((hl.tendsto_atTop.eventually hx).mono fun _ h => h p)

def repair (G : ℕ → Profile₂) (δ : ℕ → ℝ) (x : ℕ → Space 2)
    (a : ℕ → Dual 2 → ℝ) j (p : Dual 2) :=
  max (a j p) ((p (x j)-supVal (G j).body p)/δ j)

theorem repaired (G : ℕ → Profile₂) (x : ℕ → Space 2) (a : ℕ → Dual 2 → ℝ)
    {j : ℕ} (hd : 0<δ j) : x j∈slice (G j) (δ j) (repair G δ x a j) := by
  intro p
  exact sub_le_iff_le_add'.mp ((div_le_iff₀' hd).mp (le_max_right _ _))

end Planar.OD
