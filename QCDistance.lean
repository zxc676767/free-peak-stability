import QCCompare
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QC
open Dimension ND NP NJ OP OQ BL HG
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ}

theorem distance_limit (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K)
    (hS : ∀ᶠ j in atTop, PR.Solid (S j) ∧ 0∈interior (S j))
    (hH : ∀ᶠ j in atTop, PR.Solid (H j) ∧ 0∈interior (H j))
    (hJ : ∀ᶠ j in atTop, PR.Solid (J j) ∧ 0∈interior (J j))
    (hd : ∀ j, 0<d j) (hf : MemLp F 2 (σ n))
    (h₁ : Tendsto (fun j => ∫ ω, |diff S H d j ω-(n:ℝ)*power K ω*F ω| ∂σ n) atTop (𝓝 0))
    (h₂ : Tendsto (fun j => ∫ ω, |diff J H d j ω-
        (n:ℝ)*power K ω*(β+nu K 0 ω x)| ∂σ n) atTop (𝓝 0)) :
    Tendsto (fun j => delta (S j) (J j)/d j) atTop (𝓝 (cost K F β x)) := by
  have hi := (rate_int hk hz hf).const_mul (n:ℝ)
  have ht := (move_int hk hz β x).const_mul (n:ℝ)
  have h := h₁.add h₂
  rw [add_zero] at h
  have hb : Tendsto (fun j => (n:ℝ)*(delta (S j) (J j)/d j)-(n:ℝ)*cost K F β x) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h
    filter_upwards [hS,hH,hJ] with j hs hh hj
    have h₀ := (power_mass hn hh.1 hh.2).1
    have hs' : Integrable (diff S H d j) (σ n) :=
      (((power_mass hn hs.1 hs.2).1).sub h₀).div_const _
    have hj' : Integrable (diff J H d j) (σ n) :=
      (((power_mass hn hj.1 hj.2).1).sub h₀).div_const _
    have hv := compare hs' hj' hi ht
    simp only [← mul_assoc (n:ℝ)] at hv
    rw [exact_diff hn hs.1 hs.2 hj.1 hj.2 (hd j),exact_cost hk hz] at hv
    exact hv
  have hh : Tendsto (fun j => (n:ℝ)*(delta (S j) (J j)/d j)) atTop
      (𝓝 ((n:ℝ)*cost K F β x)) := by
    simpa only [zero_add,sub_add_cancel] using hb.add_const ((n:ℝ)*cost K F β x)
  simpa only [mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)] using hh.div_const (n:ℝ)
end Planar.QC
