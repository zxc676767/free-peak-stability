import YJDual
import XTFatou

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YF
open Ref YH YJ
variable {n : ℕ} {s c P Q C : ℝ} {B : ℕ → ℝ → ℝ} {h k : ℕ → ℝ}

/-- Centered sign tests annihilate both constant offsets independently. -/
def test (n : ℕ) (s c P Q u v y : ℝ) :=
  XT.w n s y * ((YH.sign n s c y-c)*(((T s y)⁻¹-YH.q n s)*P-u) +
    (-YH.sign n s (-c) y-c)*(-((T s y)⁻¹-YH.q n s)*Q-v))

def arm (n : ℕ) (s c P u y : ℝ) :=
  XT.w n s y * ((YH.sign n s c y-c)*(((T s y)⁻¹-YH.q n s)*P-u))

theorem arm_mass (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (P u : ℝ) :
    IntegrableOn (arm n s c P u) (Ioi 0) ∧
      (∫ y in Ioi 0, arm n s c P u y)=P*price n s c*FG.J n s 0 := by
  let g := fun y => XT.w n s y * (YH.sign n s c y*(((T s y)⁻¹-q n s)*P-u))
  let l := fun y => XT.w n s y * (T s y)⁻¹
  let f := fun y => l y * P - XT.w n s y * (q n s*P+u)
  have hi : IntegrableOn g (Ioi 0) := fee_test_int hn hs c P u
  have hj : IntegrableOn f (Ioi 0) :=
    ((mean_int hn hs).mul_const P).sub ((XT.w_int hs).mul_const _)
  have he : arm n s c P u=fun y => g y - c*f y := by
    funext y
    unfold arm g f l
    ring
  rw [he]
  refine ⟨hi.sub (hj.const_mul c),?_⟩
  rw [integral_sub hi (hj.const_mul c),integral_const_mul]
  have hm : (∫ y in Ioi 0, f y)= -u*FG.J n s 0 := by
    unfold f l
    rw [integral_sub ((mean_int hn hs).mul_const P) ((XT.w_int hs).mul_const (q n s*P+u)),
      integral_mul_const,integral_mul_const,XT.mass,mean_integral hn hs]
    ring
  rw [hm,show (∫ y in Ioi 0, g y)=(P*price n s c-c*u)*FG.J n s 0 from fee_test hn hs hc P u]
  ring

theorem test_mass (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (P Q u v : ℝ) :
    IntegrableOn (test n s c P Q u v) (Ioi 0) ∧
      (∫ y in Ioi 0, test n s c P Q u v y)=YJ.gain n s c P Q*FG.J n s 0 := by
  obtain ⟨hi,he⟩ := arm_mass hn hs hc P u
  obtain ⟨hj,hf⟩ := arm_mass hn hs (YJ.flip hc) Q (-v)
  have h : test n s c P Q u v=fun y => arm n s c P u y+arm n s (-c) Q (-v) y := by
    funext y
    unfold test arm
    ring
  rw [h]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,he,hf,YJ.gain,add_mul]

end Planar.YF
