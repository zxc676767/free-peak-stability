import BPBase
import BLSeparation

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

variable {θ : ℝ} {p : (n : ℕ) → Space n → ℝ}

theorem distance_limit (ht : θ < 1)
    (hp : ∀ᶠ n in atTop, Law 0 (p n) ∧ mean (p n) = θ*(n:ℝ)) :
    Tendsto (fun n => distance (p n)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hle : Tendsto (fun n : ℕ => 1 - 8*((n:ℝ)+1)/((1-θ)*(n:ℝ))^2) atTop (𝓝 1) := by
    have h := ((hi.add (hi.pow 2)).const_mul 8).div_const ((1-θ)^2)
    have h' := (tendsto_const_nhds (x:=(1:ℝ))).sub h
    norm_num at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [mul_pow]
    congr 1
    have hh := sub_pos.mpr ht
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hle tendsto_const_nhds ?_ ?_
  · filter_upwards [hp,eventually_gt_atTop 0] with n h hn
    exact separation hn h.1 ht h.2
  · filter_upwards [hp,eventually_gt_atTop 0] with n h hn
    exact distance_le hn h.1

theorem no_bound_of_seq (ht : θ < 1)
    (hp : ∀ᶠ n in atTop, Law 0 (p n) ∧ mean (p n) = θ*(n:ℝ))
    (hv : Tendsto (fun n : ℕ => (n:ℝ)-variance (p n)) atTop (𝓝[>] (0:ℝ))) :
    ¬ ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] (0:ℝ)) (𝓝 0) ∧
       ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, Law 0 f → 0 < (n:ℝ)-variance f →
         distance f ≤ ω ((n:ℝ)-variance f) := by
  rintro ⟨ω,hw,hb⟩
  apply not_le_of_gt (show (0:ℝ) < 1 from zero_lt_one)
  refine le_of_tendsto_of_tendsto (distance_limit ht hp) (hw.comp hv) ?_
  filter_upwards [hp,eventually_gt_atTop 0,hv.eventually self_mem_nhdsWithin] with n h hn h'
  exact hb n hn (p n) h.1 h'

end Planar.BL
