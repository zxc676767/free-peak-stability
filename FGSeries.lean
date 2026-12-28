import FGReference

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
open BP Ref Center
variable {n m : ℕ} {s x z t : ℝ}

/-- Arbitrary continuous third-order remainder, in particular any
higher mixed-volume polynomial after integrating the powers of T. -/
def series (m : ℕ) (s x z : ℝ) (R : ℝ → ℕ → ℝ) (t : ℝ) (i : ℕ) :=
  J (m+2) s i + (↑(m+2:ℕ):ℝ)*x*t*J (m+1) s i +
  (↑(m+2:ℕ):ℝ)*(↑(m+1:ℕ):ℝ)/2*z*t^2*J m s i + t^3*R t i

def vgap (n : ℕ) (s : ℝ) (A : ℕ → ℝ) :=
  sigma2 n s+1-(A 2/A 0-(A 1/A 0)^2)

theorem identity (n : ℕ) (s : ℝ) (A : ℕ → ℝ) (ha : A 0 ≠ 0) :
    vgap n s A = (D n s A / A 0)^2 - Q n s A / A 0 := by
  unfold vgap D Q
  field_simp
  ring

variable {R : ℝ → ℕ → ℝ}

theorem series_rules (hs : 0 < 1+((m+2:ℕ):ℝ)*s) (x z : ℝ) (R : ℝ → ℕ → ℝ) (t : ℝ) :
    D (m+2) s (series m s x z R t) =
      t*(x*J (m+2) s 0 + t*((↑(m+2:ℕ):ℝ)*(↑(m+1:ℕ):ℝ)/2*z*D (m+2) s (J m s)) +
        t^2*D (m+2) s (R t)) ∧
    Q (m+2) s (series m s x z R t) =
      t^2*(z*J (m+2) s 0 + t*Q (m+2) s (R t)) := by
  obtain ⟨hd,he,hq,hr,hz⟩ := J_rules hs
  constructor
  · unfold D at hd he
    unfold D series
    linear_combination hd + (x*t)*he
  unfold Q at hq hr hz
  unfold Q series
  linear_combination hq + ((↑(m+2:ℕ):ℝ)*x*t)*hr + (z*t^2)*hz

end Planar.FG
