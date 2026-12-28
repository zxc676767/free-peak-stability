import PCCharge
import OARecover
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NJ OP OQ
variable {S H J : ℕ → Set (Space n)} {d k q₀ : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {x : Space n} {α β : ℝ}

theorem inner (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hu : ∀ j, PR.Solid (S j)) (hs : Near K S) :
    ∃ r>0, ∀ᶠ j in atTop, 0∈interior (S j) ∧ closedBall 0 r ⊆ S j := by
  obtain ⟨t,ht,hb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h₀)
  have hr := half_pos ht
  have hh := (closedBall_subset_ball (half_lt_self ht)).trans hb
  refine ⟨t/2,hr,?_⟩
  filter_upwards [MD.inside hk.compact hk.nonempty hu hs (isCompact_closedBall _ _) hh]
    with j hj
  exact ⟨hj (mem_closedBall_self hr.le),hj.trans interior_subset⟩

/-- If a moving body loses only o(d) volume, the support loss on almost
every moving normal is o(d) after passing to a common subsequence. -/
theorem extract_cost (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hu : ∀ j, PR.Solid (S j)) (hs : Near K S) (hd : ∀ j, 0<d j)
    (hδ : Tendsto (fun j => delta (S j) (J j)/d j) atTop (𝓝 0))
    {P : ℕ → Dual n → ℝ} (hP : ∀ j, ∀ y∈J j, ∀ p : Dual n, p y≤P j p) :
    ∃ (r : ℝ) (p : ℕ → ℕ), StrictMono p ∧
      (∀ᵐ ω ∂σ n, Tendsto (fun j => charge (S (p j)) (P (p j)) (d (p j)) r ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂σ n, ∀ᶠ j in atTop, let i:=p j; let v:=nu (S i) 0 ω
        supVal (S i) v=1 ∧ min (1/2) (1-P i v)≤d i*charge (S i) (P i) (d i) r ω) := by
  obtain ⟨r,hr,hb⟩ := inner hk h₀ hu hs
  let G := fun j => charge (S j) (P j) (d j) r
  have hn' (j) (ω) : 0≤G j ω := by
    have := hd j
    unfold G charge
    positivity
  have he := hb.mono fun j hj => charge_bound hn (hu j) hj.1 hr hj.2 (hd j) (hP j)
  have hi : Tendsto (fun j => ∫ ω, G j ω ∂σ n) atTop (𝓝 0) := by
    have hh := hδ.mul_const ((n:ℝ)/r^n)
    rw [zero_mul] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun j => integral_nonneg (hn' j)) (he.mono fun _ h => h.2.1)
  obtain ⟨p,hp,hh⟩ := OA.ae_extract hn' (he.mono fun _ h => h.1) hi
  refine ⟨r,p,hp,hh,?_⟩
  have hm := ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun h : 0∈interior (S j) ∧
      closedBall 0 r ⊆ S j => (charge_bound hn (hu j) h.1 hr h.2 (hd j) (hP j)).2.2))
  filter_upwards [hm] with ω hω
  exact (hp.tendsto_atTop.eventually hb).mono (fun j hj => hω _ hj)

end Planar.PC