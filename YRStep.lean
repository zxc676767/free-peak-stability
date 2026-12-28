import YRTrial
import ZUResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YR
open Dimension NP NJ OP OQ BL
open ND Ref OR OX
variable {m : ℕ} {s y t : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {d l k : ℕ → ℝ} {E β : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ} {Z : ℕ → Space (m+2)} {x : Space (m+2)}
open HG
variable {a : ℕ → ℝ} {u d₀ : ℝ} {f : Space (m+2) → ℝ}


/-- The effective displacement and dilation on the original normalized
sections use the same correction factor at the reference height. -/
def jump (s u d β y t : ℝ) := ZU.step s u d y t * ratio s u d β t

def rate (s u d : ℝ) (f : Space (m+2) → ℝ) (β : ℝ) (x : Space (m+2)) (y t : ℝ) :=
  delta (sectionAt s u y f) (shell (sectionAt s u t f)
    (jump s u d β y t • x) (1+jump s u d β y t*β))/|ZU.step s u d y t|

theorem ratio_limit (s β : ℝ) (ht : 0<t) (hl' : Tendsto l atTop (𝓝 0))
    (hd' : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun j => ratio s (l j) (d j) β t) atTop (𝓝 1) := by
  simpa only [div_self (T_pos s ht).ne'] using
    (ZU.rad_limit s t hl').div (denom_limit s β t hl' hd') (T_pos s ht).ne'

theorem adjusted {n : ℕ} [Nontrivial (Space n)] {K : Set (Space n)}
    {S H : ℕ → Set (Space n)} {F : Dir n → ℝ}
    (h : QC.Motion K S H d F) (β : ℝ) (x : Space n) (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun j => delta (S j) (shell (H j) ((d j*a j) • x) (1+d j*a j*β))/d j)
      atTop (𝓝 (QC.cost K F β x)) := by
  let r := fun j => 1+d j*a j*β
  let c := fun j => max (1/2) (r j)
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa only [zero_mul,add_zero] using ((h.small.mul ha).mul_const β).const_add 1
  have hc (j) : 0<c j := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have he : ∀ᶠ j in atTop, c j=r j :=
    (hr.eventually_const_lt (by norm_num : (1:ℝ)/2<1)).mono fun _ hj => max_eq_right hj.le
  have hb : Tendsto (fun j => (c j-1)/d j) atTop (𝓝 β) := by
    have ht := ha.mul_const β
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [he] with j hj
    rw [hj]
    dsimp only [r]
    rw [add_sub_cancel_left,mul_assoc,mul_div_cancel_left₀ _ (h.scale j).ne']
  have hx : Tendsto (fun j => (d j)⁻¹ • (d j*a j) • x) atTop (𝓝 x) := by
    have ht := ha.smul (tendsto_const_nhds (x:=x))
    rw [one_smul] at ht
    exact ht.congr' (Eventually.of_forall fun j => by
      dsimp only
      rw [smul_smul,inv_mul_cancel_left₀ (h.scale j).ne'])
  refine (h.limit (Z:=fun j => (d j*a j) • x) hc hb hx).congr' ?_
  filter_upwards [he] with j hj
  rw [hj]

end Planar.YR
