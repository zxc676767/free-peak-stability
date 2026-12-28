import YRSigned
import ZUMotion

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YR
open Dimension NP NJ OP OQ BL

theorem rescale {n : ℕ} [Nontrivial (Space n)] {K : Set (Space n)}
    {S H : ℕ → Set (Space n)} {F : Dir n → ℝ} {d μ : ℕ → ℝ} {b : ℝ}
    (h : QC.Motion K S H (fun j => d j*μ j) F) (hμ : Tendsto μ atTop (𝓝 b)) :
    Strong (fun j ω => (power (S j) ω-power (H j) ω)/((n:ℝ)*d j))
      (fun ω => power K ω*(b*F ω)) := by
  refine ((radial h).scale hμ).congr (Eventually.of_forall fun j ω => ?_) (fun ω => ?_)
  · have hh : μ j≠0 := right_ne_zero_of_mul (h.scale j).ne'
    rw [←mul_assoc (n:ℝ),←div_div,mul_div_cancel₀ _ hh]
  rw [mul_left_comm]

open ND Ref OR OX
variable {m : ℕ} {s y t : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {d l k : ℕ → ℝ} {E β : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ} {Z : ℕ → Space (m+2)} {x : Space (m+2)}

/-- Exact signed variation of the normalized recovery sections, for either
ordering of the observation and reference height. -/
theorem pair (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hy : 0<y) (ht : 0<t) :
    Strong (fun j ω => (power (ZU.slice (R j) s (l j) y) ω -
      power (ZU.slice (R j) s (l j) t) ω)/(((m+2:ℕ):ℝ)*(l j*d j)))
      (fun ω => power Y ω*(((T s y)⁻¹-(T s t)⁻¹)*F ω)) := by
  rcases lt_trichotomy y t with h|rfl|h
  · have hm := ZU.moving hk hz hf hr hd hd' hl hG (a:=fun _ => y) (b:=fun _ => t)
      (fun _ => hy) (fun _ => h)
    exact rescale (d:=fun j => l j*d j) hm (ZU.shift_limit s hl' hy ht)
  · simp only [sub_self,zero_div,zero_mul,mul_zero]
    exact ⟨Eventually.of_forall fun _ => integrable_zero _ _ _,integrable_zero _ _ _,by simp⟩
  have hm := ZU.moving hk hz hf hr hd hd' hl hG (a:=fun _ => t) (b:=fun _ => y)
    (fun _ => ht) (fun _ => h)
  have h₁ := rescale (d:=fun j => l j*d j) (XU.reverse hm) (ZU.shift_limit s hl' ht hy)
  refine h₁.congr (Eventually.of_forall fun _ _ => rfl) (fun ω => ?_)
  rw [Pi.neg_apply,mul_neg,←neg_mul,neg_sub]

end Planar.YR
