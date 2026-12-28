import BPBase
import BLGauges
import BLLimits

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

variable {K : Set (Space n)} {x y z : Space n} {r t : ℝ}

/-- Exactly the infimum over translated Minkowski gauges in the paper. -/
def Dpaper (f : Space n → ℝ) :=
  sInf {v : ℝ | ∃ (z : Space n) (K : Set (Space n)), PR.Solid K ∧ 0 ∈ K ∧
    M f * (n.factorial : ℝ) * volume.real K = 1 ∧
    v = (∫ x, |f x - exponentialGauge (M f) K z x|) / 2}

theorem distance_eq (hn : 0 < n) (hf : Law 0 f) : distance f = Dpaper f := by
  unfold distance Dpaper
  congr 1
  ext v
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨z,K,hK,h0,hv,rfl⟩ := (gauges hn hf.M_eq.1).mp hg
    exact ⟨z,K,hK,h0,hv,rfl⟩
  rintro ⟨z,K,hK,h0,hv,rfl⟩
  exact ⟨_,gauge_law hn hf.M_eq.1 hK h0 hv z,rfl⟩

theorem paper_limit {θ : ℝ} {f : (n : ℕ) → Space n → ℝ} (ht : θ < 1)
    (hp : ∀ᶠ n in atTop, Law 0 (f n) ∧ mean (f n) = θ*(n:ℝ)) :
    Tendsto (fun n => Dpaper (f n)) atTop (𝓝 1) := by
  apply (distance_limit ht hp).congr'
  filter_upwards [hp,eventually_gt_atTop 0] with n h hn
  exact distance_eq hn h.1

theorem paper_no_modulus :
    ¬ ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] (0:ℝ)) (𝓝 0) ∧
       ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, Law 0 f → 0 < (n:ℝ)-variance f →
         Dpaper f ≤ ω ((n:ℝ)-variance f) := by
  rintro ⟨ω,hω,hb⟩
  apply no_uniform_modulus
  exact ⟨ω,hω,fun n hn f hf hp => (distance_eq hn hf).trans_le (hb n hn f hf hp)⟩

end Planar.BL
