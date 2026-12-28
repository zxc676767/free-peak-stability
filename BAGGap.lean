import YKStrong
import IKResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAG
open Dimension ND NP NJ OP OT OQ BL HG
variable {n : ℕ} {A B C K Y : Set (Space n)} {a r b c t l d : ℝ}
  {S H J U : ℕ → Set (Space n)} {δ : ℕ → ℝ} {F : Dir n → ℝ}
  {ω : Dir n} {p : Dual n}
open Ref JS LU
variable {s u v y : ℝ} {f g : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {o w z x : Space n} {D N : ℝ}

open YR
variable {G : Dir n → ℝ}

def Good (U : ℕ → Set (Space n)) :=
  ∀ᶠ j in atTop, PR.Solid (U j) ∧ 0∈interior (U j)

def Diff (U J : ℕ → Set (Space n)) (δ : ℕ → ℝ) (F : Dir n → ℝ) :=
  Strong (fun j ω => (power (U j) ω-power (J j) ω)/((n:ℝ)*δ j)) F

theorem distance (hn : 0<n) (hd : ∀ j, 0<δ j)
    (hu : Good U) (hj : Good J) (h : Diff U J δ F) :
    Tendsto (fun j => HG.delta (U j) (J j)/δ j) atTop (𝓝 (∫ ω, |F ω| ∂σ n)) := by
  refine (YK.strong_abs h).integral.congr' ?_
  filter_upwards [hu,hj] with j hu' hj'
  have hp : 0<(n:ℝ)*δ j := mul_pos (by positivity) (hd j)
  simp only [QC.gap hn hu'.1 hu'.2 hj'.1 hj'.2,abs_div,abs_of_pos hp,integral_div,div_div]

theorem bounded (hn : 0<n) (hd : ∀ j, 0<δ j)
    (hu : Good U) (hj : Good J) (h : Diff U J δ F) :
    ∃ D>0, ∀ᶠ j in atTop, HG.delta (J j) (U j) ≤ D*δ j := by
  let L := ∫ ω, |F ω| ∂σ n
  have ht := (distance hn hd hu hj h).eventually_lt_const (lt_add_one L)
  have hl : 0≤L := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨L+1,by positivity,?_⟩
  filter_upwards [ht] with j he
  rw [HG.delta_symm]
  exact ((div_lt_iff₀ (hd j)).mp he).le

theorem trial (hn : 0<n) 
    (hj : Good J) (hu : Good U) (hi : Integrable (fun ω => power K ω*F ω) (σ n))
    (hl : Tendsto (fun j => ∫ ω, IAC.price K (J j) (U j) (δ j) F ω ∂σ n) atTop (𝓝 0)) :
    Diff U J δ (fun ω => power K ω*F ω) := by
  apply YR.normalize hn
  refine ⟨?_,?_,hl⟩
  · filter_upwards [hj,hu] with j ha hb
    exact (((power_mass hn hb.1 hb.2).1).sub (power_mass hn ha.1 ha.2).1).div_const _
  simpa only [mul_assoc] using hi.const_mul (n:ℝ)

end Planar.BAG
