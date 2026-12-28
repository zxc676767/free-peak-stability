import JSWeights

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


def scaleN (n : ℕ) (s c : ℝ) := (moment n (BP.high s c) 0) ^ (-(1/(n:ℝ)))

theorem scaleN_pos (hs : 0<1+(n:ℝ)*s) (hc : 0≤c) : 0 < scaleN n s c :=
  Real.rpow_pos_of_pos (mass_pos (high_arc s hc) hs) _

theorem scaleN_pow (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : 0≤c) :
    scaleN n s c ^ n = (moment n (BP.high s c) 0)⁻¹ := by
  have hp := (mass_pos (high_arc s hc) hs).le
  rw [scaleN,Real.rpow_neg hp,inv_pow,rroot hp hn]

def fitted (s : ℝ) (f : Space n → ℝ) :=
  model s (scaleN n s (matched s f)) (matched s f)
def trial (s u v : ℝ) (f : Space n → ℝ) :=
  model s (slopeF s u v f) (matched s f)

theorem weight_model (hs : 0<1+(n:ℝ)*s) (hc : 0≤c) (hd : 0≤d) (hk : 0<k) :
    weight n (model s k c) (model s k d) =
      |k^n*(sumMom n (BP.high s c)-sumMom n (BP.high s d))| := by
  have ho : (∀ x>0, model s k c x ≤ model s k d x) ∨ (∀ x>0, model s k d x ≤ model s k c x) := by
    rcases le_total c d with h|h
    · exact Or.inl fun x _ => mul_le_mul_of_nonneg_left (add_le_add_left h (T s x)) hk.le
    exact Or.inr fun x _ => mul_le_mul_of_nonneg_left (add_le_add_left h (T s x)) hk.le
  unfold model
  rw [weight_nested hs ((high_arc s hc).mul hk) ((high_arc s hd).mul hk) ho,
    sumMom_scale,sumMom_scale,mul_sub]

def ratio (n : ℕ) (s c : ℝ) := sumMom n (BP.high s c) / moment n (BP.high s c) 0

theorem weight_normalize (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : 0≤c) (hk : 0<k) :
    weight n (model s k c) (model s (scaleN n s c) c) =
      |(moment n (model s k c) 0-1)*ratio n s c| := by
  have ha := high_arc s hc
  have hm := mass_pos ha hs
  have ht := scaleN_pos hs hc
  have ho : (∀ x>0, model s k c x ≤ model s (scaleN n s c) c x) ∨
      (∀ x>0, model s (scaleN n s c) c x ≤ model s k c x) := by
    rcases le_total k (scaleN n s c) with h|h
    · exact Or.inl fun x hx => mul_le_mul_of_nonneg_right h (ha.pos _ hx).le
    exact Or.inr fun x hx => mul_le_mul_of_nonneg_right h (ha.pos _ hx).le
  unfold model
  rw [weight_nested hs (ha.mul hk) (ha.mul ht) ho,sumMom_scale,sumMom_scale,
    scaleN_pow hn hs hc,moment_scale,ratio]
  congr 1
  field_simp
  ring

end Planar.JS
