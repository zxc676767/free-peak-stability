import YUGap
import YRParam
import YRModel
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YU
open Ref YR
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {W : ℕ → Set (Space (m+2))} {β y t s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


open OP
variable {U : Dir (m+2) → ℝ}
theorem limits (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (β : ℝ) (x : Space (m+2)) (hy : 0<y)
    (hW : ∀ᶠ j in atTop, PR.Solid (W j) ∧ 0∈interior (W j))
    (h : Strong (fun j ω => (power (trial s (l j) (d j) (G j) β x y) ω -
        power (W j) ω)/(((m+2:ℕ):ℝ)*(l j*d j))) U) :
    let H := fun j => shell (W j) ((l j*d j) • x) (T s y+2*l j+l j*d j*β)
    Tendsto (fun j => delta (level (G j) y) (H j)/(l j*d j))
      atTop (𝓝 (T s y^(m+2) * (∫ ω, |U ω| ∂σ (m+2)))) ∧
    Tendsto (fun j => (volume.real (level (G j) y)-volume.real (H j))/(l j*d j))
      atTop (𝓝 (T s y^(m+2) * (∫ ω, U ω ∂σ (m+2)))) := by
  intro H
  have hh := (trial_geometry hk hz hr hl hl' hd' hG β x hy).2.2
  obtain ⟨h₁,h₂⟩ := pair_limit (by omega) (fun j => mul_pos (hl j) (hd j)) hh hW h
  have ha := denom_limit s β y hl' hd'
  have hp : ∀ᶠ j in atTop, 0<T s y+2*l j+l j*d j*β := ha.eventually_const_lt (T_pos s hy)
  constructor
  · refine ((ha.pow _).mul h₁).congr' ?_
    filter_upwards [hp] with j hj
    unfold H
    rw [←shell_trial (G j) x hj,delta_shell _ _ _ hj,mul_div_assoc]
    rfl
  · refine ((ha.pow _).mul h₂).congr' ?_
    filter_upwards [hp] with j hj
    unfold H
    rw [←shell_trial (G j) x hj,shell_vol _ _ hj.le,shell_vol _ _ hj.le,←mul_sub,mul_div_assoc]
    rfl
end Planar.YU
