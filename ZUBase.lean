import XUTransfer
import XTResult

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s u d₀ y z : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {f : Space (m+2) → ℝ}
  {d l a b : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

def model (s u d : ℝ) (f : Space (m+2) → ℝ) (x : Space (m+2)) (y : ℝ) :=
  BL.shell (OX.sectionAt s u (XT.cut (m+2) s) f)
    ((u*d*(1-(T s y+2*u)/(T s (XT.cut (m+2) s)+2*u))) • x) (T s y+2*u)

def rad (s u y : ℝ) := T s y+2*u
def shift (s u y z : ℝ) := (rad s u y)⁻¹-(rad s u z)⁻¹
def step (s u d y z : ℝ) := u*d*shift s u y z

theorem rad_pos (s : ℝ) (hu : 0<u) (hy : 0<y) : 0<rad s u y :=
  add_pos (T_pos s hy) (by positivity)

theorem step_eq (s d₀ : ℝ) (hu : 0<u) (hy : 0<y) (hz : 0<z) :
    step s u d₀ y z = u*OX.separation s u y z*d₀ := by
  have h₁ := T_pos s hy
  have h₂ := T_pos s hz
  unfold step shift rad OX.separation
  field_simp
  ring

theorem step_pos (s : ℝ) (hu : 0<u) (hd : 0<d₀) (hy : 0<y) (hz : y<z) :
    0<step s u d₀ y z := by
  rw [step_eq s d₀ hu hy (hy.trans hz)]
  exact mul_pos (mul_pos hu (XU.sep_pos s hy hz hu)) hd

theorem step_bound (s : ℝ) (hu : 0<u) (hd : 0<d₀) (hy : 0<y) (hz : 0<z) :
    step s u d₀ y z ≤ d₀ := by
  have h := rad_pos s hu hy
  have h' := rad_pos s hu hz
  have ha : u*shift s u y z ≤ 1 := by
    unfold shift
    rw [mul_sub,←div_eq_mul_inv]
    exact (sub_le_self _ (mul_nonneg hu.le (inv_pos.mpr h').le)).trans
      ((div_le_one h).mpr (by unfold rad;linarith only [hu,T_pos s hy]))
  rw [step,mul_right_comm]
  exact mul_le_of_le_one_left hd.le ha

theorem shift_limit (s : ℝ) (hl' : Tendsto l atTop (𝓝 0)) (hy : 0<y) (hz : 0<z) :
    Tendsto (fun j => shift s (l j) y z) atTop (𝓝 ((T s y)⁻¹-(T s z)⁻¹)) := by
  have ht (t : ℝ) : Tendsto (fun j => rad s (l j) t) atTop (𝓝 (T s t)) := by
    simpa only [mul_zero,add_zero] using (hl'.const_mul 2).const_add (T s t)
  exact ((ht y).inv₀ (T_pos s hy).ne').sub ((ht z).inv₀ (T_pos s hz).ne')

end Planar.ZU
