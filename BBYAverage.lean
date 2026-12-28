import BBYKernel
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Ref XT YH ICZ
variable {n : ℕ} {s r t c x y ξ : ℝ}


def heights (n : ℕ) (s : ℝ) (f : ℝ → ℝ) (y : ℝ) := w n s y*f (T s y)⁻¹

def above (n : ℕ) (s r t : ℝ) := heights n s (plus n r t)

def below (n : ℕ) (s r t : ℝ) := heights n s (minus n r t)

def cost (n : ℕ) (s r t : ℝ) :=
  fee n s 1 (r-q n s) +
    fee (n-1) (s/(1+s)) (factor n s) (slope n t-q n s)

def shift (n : ℕ) (s r t : ℝ) := (r-q n s)+(slope n t-q n s)

theorem parts (n : ℕ) (r t x : ℝ) :
    plus n r t x + minus n r t x = |x-r| + cone n t x ∧
    plus n r t x - minus n r t x = (r+slope n t) - 2*x := by
  dsimp only [plus,minus,cone,slope]
  rcases le_total x r with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h)]
    constructor <;> ring
  rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h),
    max_eq_right (sub_nonpos.mpr h)]
  constructor <;> ring

theorem added (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (r : ℝ) (ht : 0<t) :
    IntegrableOn (above n s r t + below n s r t) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ), (above n s r t + below n s r t) y) =
      cost n s r t * FG.J n s 0 := by
  obtain ⟨h₁,h₂⟩ := cone_int hn hs ht
  have h₃ := fee_height_int (by omega) hs 1 (r-q n s)
  have he : above n s r t + below n s r t =
      (fun y => w n s y*|((T s y)⁻¹-q n s)*1-(r-q n s)|) + heights n s (cone n t) := by
    funext y
    simp only [Pi.add_apply,above,below,heights,←mul_add,(parts n r t _).1,
      mul_one,sub_sub_sub_cancel_right]
  rw [he]
  refine ⟨h₃.add h₁,?_⟩
  simp only [Pi.add_apply,heights]
  rw [integral_add h₃ h₁,fee_integral hs,h₂,cost,add_mul]

theorem subtracted (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (r t : ℝ) :
    IntegrableOn (above n s r t - below n s r t) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ), (above n s r t - below n s r t) y) =
      shift n s r t * FG.J n s 0 := by
  have h₁ := (w_int hs).mul_const (r+slope n t)
  have h₂ := (mean_int (by omega) hs).const_mul 2
  have he : above n s r t - below n s r t =
      (fun y => w n s y*(r+slope n t)) - (fun y => 2*(w n s y*(T s y)⁻¹)) := by
    funext y
    simp only [Pi.sub_apply,above,below,heights,←mul_sub,(parts n r t _).2]
    ring
  rw [he]
  refine ⟨h₁.sub h₂,?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub h₁ h₂,integral_const_mul,integral_mul_const,mean_integral (by omega) hs,
    XT.mass,shift]
  ring

end Planar.BBY
