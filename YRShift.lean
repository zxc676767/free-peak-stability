import YRLevels
import YRMass
import ZUScalar

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YR
open Dimension NP NJ OP OQ BL
open ND Ref OR OX
variable {m : ℕ} {s y t : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {d l k : ℕ → ℝ} {E β : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ} {Z : ℕ → Space (m+2)} {x : Space (m+2)}


/-- Test body of the recovery law with one common shift and one
common perturbation of the scale intercept. -/
def trial (s u d : ℝ) (f : Space (m+2) → ℝ) (β : ℝ) (x : Space (m+2)) (y : ℝ) :=
  (T s y+2*u+u*d*β)⁻¹ • NJ.center (level f y) ((u*d) • x)

def denom (s u d β y : ℝ) := ZU.rad s u y + u*d*β

def ratio (s u d β y : ℝ) := ZU.rad s u y / denom s u d β y

def movement (s u d β : ℝ) (x : Space (m+2)) (y : ℝ) :=
  (-(u*d)/denom s u d β y) • x

theorem shell_identity {u : ℝ} (s d₀ : ℝ) (f : Space (m+2) → ℝ) (β : ℝ)
    (x : Space (m+2)) (hu : 0<u) (hy : 0<y) :
    trial s u d₀ f β x y =
      shell (sectionAt s u y f) (movement s u d₀ β x y) (ratio s u d₀ β y) := by
  have hr := ZU.rad_pos s hu hy
  have he : ratio s u d₀ β y * (ZU.rad s u y)⁻¹ = (denom s u d₀ β y)⁻¹ := by
    rw [ratio,div_mul_eq_mul_div,mul_inv_cancel₀ hr.ne',one_div]
  have hx : (denom s u d₀ β y)⁻¹ • -((u*d₀) • x) = movement s u d₀ β x y := by
    rw [smul_neg,smul_smul,←neg_smul,movement,div_eq_mul_inv,neg_mul,mul_comm]
  change (denom s u d₀ β y)⁻¹ • NJ.center (level f y) ((u*d₀) • x) =
    shell ((ZU.rad s u y)⁻¹ • level f y) _ _
  rw [NJ.center_eq,←XU.origin_shell,←XU.origin_shell,BL.shell,BL.shell,BL.shell,image_image,image_image]
  simp only [zero_add,smul_add,smul_smul,he,hx]

theorem denom_limit (s β y : ℝ) (hl : Tendsto l atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun j => denom s (l j) (d j) β y) atTop (𝓝 (T s y)) := by
  simpa only [zero_mul,add_zero] using (ZU.rad_limit s y hl).add ((hl.mul hd).mul_const β)

theorem trial_parameters (s β : ℝ) (x : Space (m+2)) (hy : 0<y)
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun j => (ratio s (l j) (d j) β y-1)/(l j*d j)) atTop (𝓝 (-(T s y)⁻¹*β)) ∧
    Tendsto (fun j => (l j*d j)⁻¹ • movement s (l j) (d j) β x y)
      atTop (𝓝 ((-(T s y)⁻¹) • x)) := by
  have hp := T_pos s hy
  have hf := denom_limit s β y hl' hd'
  have hi := (hf.inv₀ hp.ne').neg
  constructor
  · refine (hi.mul_const β).congr' ?_
    filter_upwards [hf.eventually_const_lt hp] with j hj
    have h := mul_pos (hl j) (hd j)
    dsimp only [ratio]
    field_simp
    unfold denom
    ring
  · refine (hi.smul (tendsto_const_nhds (x:=x))).congr' ?_
    filter_upwards with j
    have h := mul_pos (hl j) (hd j)
    dsimp only [movement]
    rw [smul_smul]
    congr 1
    rw [div_eq_mul_inv,←mul_assoc,mul_neg,inv_mul_cancel₀ h.ne',neg_mul,one_mul]

end Planar.YR
