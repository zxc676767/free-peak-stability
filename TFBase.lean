import MTCommon

/-! Abstract weighted power profiles for the linear total variation bound. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {R S X Y w l p : ℝ → ℝ} {a b t x y C θ : ℝ} {n : ℕ}

structure Model (I : Set ℝ) (n : ℕ) (w l : ℝ → ℝ) : Prop where
  dom : Dom I
  dim : 0 < n
  wc : ContinuousOn w I
  wp : ∀ t ∈ I, 0 < w t
  lc : ContinuousOn l I
  ls : StrictMonoOn l I
  wi : IntegrableOn (fun t => (1+t)^n*w t) I
  li : IntegrableOn (fun t => l t*(1+t)^n*w t) I

def Rep (I : Set ℝ) (n : ℕ) (R : ℝ → ℝ) :=
  ∃ (α β : ℝ) (a : ℝ → ℝ), 0 ≤ α ∧ 0 ≤ β ∧ Measurable a ∧
    (∀ u, a u = 0 ∨ a u ∈ I) ∧
    ∀ t ∈ I, IntegrableOn (fun u => min (t^n) (a u ^ n)) (Ioi 0) ∧
      R t ^ n = α + β*t^n + ∫ u in Ioi (0:ℝ), min (t^n) (a u ^ n)

def mass (I : Set ℝ) (w X : ℝ → ℝ) := ∫ t in I, X t*w t
def J (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) := mass I w (fun t => t^n)
def T (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (t : ℝ) := t^n / J I n w
def clip (n : ℕ) (a t : ℝ) := if a = 0 then 1 else min (t^n) (a^n)
def U (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (a t : ℝ) := clip n a t / mass I w (clip n a)
def D (I : Set ℝ) (n : ℕ) (w X : ℝ → ℝ) := (∫ t in I, |T I n w t - X t| * w t)/2
def d (I : Set ℝ) (n : ℕ) (w l X : ℝ → ℝ) := ∫ t in I, l t*(T I n w t-X t)*w t

end Planar.TF
