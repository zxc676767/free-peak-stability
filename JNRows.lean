import JNSeries

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JN
open HD BP
variable {n j p q x y u z : ℕ} {a b c m d t : ℝ}

def E : ℕ := 50000000

structure Row where
  n : ℕ
  u : ℕ
  x : ℕ
  y : ℕ
  l : ℕ
  b : ℕ
  g : ℕ
  h : ℕ

def valid (w : Row) : Prop :=
  let n := w.n
  let z := n*(D-w.u)
  let M := n*w.u
  0 < n ∧ 0 < w.u ∧ w.u < D ∧
  0 < w.l ∧ w.l ≤ w.b ∧ w.b ≤ 32*D ∧ 0 < w.g ∧ w.g ≤ w.h ∧
  z*den (n-1)*(poly w.l 64 + w.l^64) ≤ w.l^n*den 64 + z*poly w.l (n-1)*den 64 ∧
  w.b^n*den 64 + z*poly w.b (n-1)*den 64 ≤ z*den (n-1)*poly w.b 64 ∧
  w.g*poly w.g n ≤ z*poly w.g n + w.g^(n+1) ∧
  z*poly w.h n + w.h^(n+1) ≤ w.h*poly w.h n ∧
  n*w.x*D + w.b*z ≤ M*D + M*z + n*E*D ∧
  M*D + M*z ≤ n*w.x*D + w.l*z + n*E*D ∧
  n*w.y*D + M*w.h ≤ n*D*D + M*z + n*E*D ∧
  n*D*D + M*z ≤ n*w.y*D + M*w.g + n*E*D

instance decValid (w : Row) : Decidable (valid w) := by
  unfold valid
  dsimp only
  infer_instance

end Planar.JN
