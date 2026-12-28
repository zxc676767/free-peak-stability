import PCExtract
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

theorem extract_trace [Nontrivial (Space n)] (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hu : ∀ j, PR.Solid (S j)) (hs : Near K S) (hv : ∀ j, PR.Solid (H j))
    (hf : Good 2 F) (ht : Tendsto (fun j => error 2 (S j) (H j) (S j) 0 (d j) F)
      atTop (𝓝 0)) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂σ n, Tendsto
      (fun j => let i:=p (l j); let v:=nu (S i) 0 ω
                (supVal (S i) v-supVal (H i) v)/d i) atTop (𝓝 (F ω)) := by
  obtain ⟨r,hr,hb⟩ := inner hk h₀ hu hs
  have hm := (hp.tendsto_atTop.eventually hb).mono fun j hj =>
    integrable_loss (hv (p j)) (hu (p j)) (hu (p j)) hj.1 hf (d (p j))
  obtain ⟨l,hl,hh⟩ := OA.ae_extract (fun _ _ => pow_nonneg (abs_nonneg _) 2)
    hm (ht.comp hp.tendsto_atTop)
  refine ⟨l,hl,?_⟩
  filter_upwards [hh] with ω hω
  have h := hω.sqrt
  simp only [OQ.loss,Real.sqrt_sq (abs_nonneg _),Real.sqrt_zero] at h
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using h)

end Planar.PC