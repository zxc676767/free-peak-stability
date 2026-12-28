import BAPStrong
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension ND NP NJ OQ OP LU JGTV LK LT JS Ref
open YR OW
variable {n : ℕ} {K : Set (Space n)} {S H J Y : ℕ → Set (Space n)}
  {d a : ℕ → ℝ} {α : ℝ} {F G : Dir n → ℝ} {U V : ℕ → Dir n → ℝ}

def rayLine (S H : Set (Space n)) (a : ℝ) (ω : Dir n) :=
  (1-a)*rad S ω+a*rad H ω

theorem mult_line (g : Strong U G) (h : Aligned K S H J d F)
    (ha : Tendsto a atTop (𝓝 α)) :
    Strong (fun j ω => rayLine (S j) (H j) (a j) ω * U j ω)
      (fun ω => rad K ω * G ω) := by
  have h₁ := (mult_rad g h.body h.center h.left h.nearA).scale (ha.const_sub 1)
  have h₂ := (mult_rad g h.body h.center h.right h.nearB).scale ha.neg
  refine (h₁.sub h₂).congr (Eventually.of_forall fun j ω => ?_) (fun ω => ?_)
  · unfold rayLine;ring
  ring

theorem mult_pow (g : Strong U G) (h : Aligned K S H J d F) (k : ℕ) :
    Strong (fun j ω => rad (S j) ω^k * U j ω)
      (fun ω => rad K ω^k * G ω) := by
  induction k with
  | zero => simpa only [pow_zero,one_mul] using g
  | succ k ih =>
    refine (mult_rad ih h.body h.center h.left h.nearA).congr
      (Eventually.of_forall fun j ω => ?_) (fun ω => ?_) <;> rw [pow_succ] <;> ring

/-- No restriction on the limiting coefficient. Signed affine extrapolation
is only used for the scalar radii in this lemma. -/
theorem line_power [Nontrivial (Space n)] (h : Aligned K S H J d F)
    (ha : Tendsto a atTop (𝓝 α)) (k : ℕ) :
    Strong (fun j ω => (rayLine (S j) (H j) (a j) ω^k-rad (S j) ω^k)/d j)
      (fun ω => (k:ℝ)*rad K ω^k*(2*α*F ω)) := by
  induction k with
  | zero =>
    simp only [pow_zero,sub_self,zero_div,Nat.cast_zero,zero_mul]
    exact ⟨Eventually.of_forall fun _ => integrable_zero _ _ _,integrable_zero _ _ _,by simp⟩
  | succ k ih =>
    have h₁ := mult_line ih h ha
    have h₂ := (mult_pow (strong_radius h) h k).scale (ha.const_mul (-2))
    refine (h₁.sub h₂).congr (Eventually.of_forall fun j ω => ?_) (fun ω => ?_)
    · have hd := h.pos j
      rw [pow_succ,pow_succ]
      unfold rayLine
      field_simp
      ring
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    ring

end Planar.BAP
