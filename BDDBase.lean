import BBDUpper
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDD
open Dimension ND Ref
variable {n : ℕ} {s a B V C d β r δ y : ℝ} {K : Set (Space n)} {z : Space n}
  {f : Space n → ℝ} {G : ℕ → Space n → ℝ} {W : ℕ → Set (Space n)}
  {p : ℕ → Space n} {D : ℕ → ℝ} {P Q : ℝ → ℝ}

/-- Use the empty slice at nonpositive radius. A normalized gauge may
have a singleton slice at radius zero, at just one exceptional height. -/
def shell (K : Set (Space n)) (z : Space n) (r : ℝ) :=
  if 0<r then BL.shell K z r else ∅

theorem shell_pos (K : Set (Space n)) (z : Space n) (hr : 0<r) :
    shell K z r=BL.shell K z r := if_pos hr

theorem shell_nonpos (K : Set (Space n)) (z : Space n) (hr : r≤0) :
    shell K z r=∅ := if_neg (not_lt.mpr hr)

def pos (s β : ℝ) (f : Space n → ℝ) (K : Set (Space n)) (z : Space n) (d y : ℝ) :=
  Real.exp (-y)*volume.real (level f y \ shell K z (T s y+β*d))/d

def neg (s β : ℝ) (f : Space n → ℝ) (K : Set (Space n)) (z : Space n) (d y : ℝ) :=
  Real.exp (-y)*volume.real (shell K z (T s y+β*d) \ level f y)/d

theorem pos_nonneg (s β : ℝ) (f : Space n → ℝ) (K : Set (Space n)) (z : Space n)
    (hd : 0<d) (y : ℝ) : 0≤pos s β f K z d y :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg) hd.le

theorem neg_nonneg (s β : ℝ) (f : Space n → ℝ) (K : Set (Space n)) (z : Space n)
    (hd : 0<d) (y : ℝ) : 0≤neg s β f K z d y :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg) hd.le

end Planar.BDD
