import IACMass
import YKCore
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}

variable {U : Set (Space n)} {G : Dir n → ℝ}

def price (K C T : Set (Space n)) (δ : ℝ) (F : Dir n → ℝ) (ω : Dir n) :=
  |(power T ω-power C ω)/δ-(n:ℝ)*power K ω*F ω|

theorem price_int (hn : 0<n) (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : PR.Solid C) (hz : 0∈interior C) (ht : PR.Solid T) (hw : 0∈interior T)
    (δ : ℝ) (hf : MemLp F 2 (σ n)) : Integrable (price K C T δ F) (σ n) := by
  have h₁ := ((power_mass hn ht hw).1.sub (power_mass hn hs hz).1).div_const δ
  have h₂ := (QC.rate_int hk hi hf).const_mul (n:ℝ)
  unfold price
  simpa only [mul_assoc] using (h₁.sub h₂).abs

theorem join_bound (hn : 0<n) (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : PR.Solid C) (hz : 0∈interior C) (ht : PR.Solid T) (hw : 0∈interior T)
    (hu : PR.Solid U) (hy : 0∈interior U)
    (hd : 0<δ) (hf : MemLp F 2 (σ n)) (hg : MemLp G 2 (σ n)) (x : Space n) :
    (∫ ω, price K C U δ (F+G) ω ∂σ n) ≤
      (∫ ω, price K C T δ F ω ∂σ n) + (∫ ω, price K (adjoin T x) U δ G ω ∂σ n) +
      (n:ℝ)*(volume.real (adjoin T x \ T)/δ) := by
  have hp := solid ht x
  have hx := interior_mono (left T x) hw
  obtain ⟨hp₁,hp₂⟩ := power_mass hn hp hx
  obtain ⟨ht₁,ht₂⟩ := power_mass hn ht hw
  have he : (∫ ω, (power (adjoin T x) ω-power T ω)/δ ∂σ n) =
      (n:ℝ)*(volume.real (adjoin T x \ T)/δ) := by
    rw [integral_div,integral_sub hp₁ ht₁,hp₂,ht₂,
      measureReal_diff (left T x) ht.compact.measurableSet hp.compact.measure_lt_top.ne]
    ring
  have h₁ := price_int hn hk hi hs hz ht hw δ hf
  have h₂ := price_int hn hk hi hp hx hu hy δ hg
  have h₁₂ : Integrable (fun ω => price K C T δ F ω + price K (adjoin T x) U δ G ω) (σ n) :=
    h₁.add h₂
  have h₃ : Integrable (fun ω => (power (adjoin T x) ω-power T ω)/δ) (σ n) :=
    (hp₁.sub ht₁).div_const _
  rw [←he,←integral_add h₁ h₂,←integral_add h₁₂ h₃]
  refine integral_mono (price_int hn hk hi hs hz hu hy δ (hf.add hg)) (h₁₂.add h₃) (fun ω => ?_)
  simp only [price,Pi.add_apply]
  have hm := div_nonneg (sub_nonneg.mpr (YK.power_mono ht hw hp hx (left T x) ω)) hd.le
  let a := (power T ω-power C ω)/δ-(n:ℝ)*power K ω*F ω
  let b := (power U ω-power (adjoin T x) ω)/δ-(n:ℝ)*power K ω*G ω
  let c := (power (adjoin T x) ω-power T ω)/δ
  have h : (power U ω-power C ω)/δ-(n:ℝ)*power K ω*(F ω+G ω) = a+b+c := by
    unfold a b c
    ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_of_nonneg hm).le)

end Planar.IAC
