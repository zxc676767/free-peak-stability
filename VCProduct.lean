import BLPattern

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.V.Cmp
open BP Ref ND Dimension CX BL
variable {n : ℕ} {s c m x y t z a b d u v r K : ℝ} {f g : Space n → ℝ}
  {D F G P Q : ℝ → ℝ}


def product (a b : ℝ) (D : ℝ → ℝ) (x : ℝ) := D x*(x-a)*(x-b)

theorem sign (h : Pattern D a b) (x : ℝ) : 0 ≤ product a b D x := by
  unfold product
  rcases lt_trichotomy x a with e|e|e
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (h.left x e) (sub_nonpos.mpr e.le))
      (sub_nonpos.mpr (e.le.trans h.ab))
  · rw [e,sub_self,mul_zero,zero_mul]
  rcases lt_trichotomy x b with e'|e'|e'
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (h.mid x ⟨e,e'⟩) (sub_nonneg.mpr e.le))
      (sub_nonpos.mpr e'.le)
  · rw [e',sub_self,mul_zero]
  exact mul_nonneg (mul_nonneg (h.right x e') (sub_nonneg.mpr e.le)) (sub_nonneg.mpr e'.le)

theorem identity (hd : Balanced D) (hs : Integrable (fun t => D t*t^2)) (a b : ℝ) :
    Integrable (product a b D) ∧ (∫ x, product a b D x) = ∫ x, D x*x^2 := by
  have he : product a b D = fun t => D t*t^2 - (D t*t)*(a+b) + D t*(a*b) := by
    ext x
    unfold product
    ring
  rw [he]
  have h₁ := hd.mom.mul_const (a+b)
  have h₂ := hd.int.mul_const (a*b)
  refine ⟨(hs.sub h₁).add h₂,?_⟩
  have hi : Integrable (fun t => D t*t^2 - D t*t*(a+b)) := hs.sub h₁
  dsimp only
  rw [integral_add hi h₂,integral_sub hs h₁,
    integral_mul_const,integral_mul_const,hd.mean,hd.mass]
  ring

theorem product_mass (hd : Balanced D) (hs : Integrable (fun t => D t*t^2))
    (h : Pattern D a b) :
    (∫ x, |(x-a)*(x-b)*D x|) = ∫ x,D x*x^2 := by
  refine Eq.trans ?_ (identity hd hs a b).2
  apply integral_congr_ae
  filter_upwards with x
  rw [show (x-a)*(x-b)*D x = product a b D x by unfold product;ring,abs_of_nonneg (sign h x)]

def box (a r x : ℝ) := (Icc (a-r) (a+r)).indicator (fun _ => (1:ℝ)) x

theorem box_int (a r : ℝ) : Integrable (box a r) := by
  exact (integrableOn_const.mpr (Or.inr measure_Icc_lt_top)).integrable_indicator measurableSet_Icc

theorem box_mass (a : ℝ) (hr : 0 < r) : (∫ x,box a r x) = 2*r := by
  unfold box
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one,
    measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
  ring

theorem box_nn (a r x : ℝ) : 0 ≤ box a r x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem box_one (h : |x-a| < r) : box a r x = 1 := by
  unfold box
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  exact indicator_of_mem (show x ∈ Icc (a-r) (a+r) from ⟨by linarith,by linarith⟩) _

end Planar.V.Cmp
