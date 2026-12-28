import JGTVAffine
import JGTVScalar

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

/-- Uniform all-dimensional estimate. The scale, vertex and two levels are
arbitrary. In particular no translation is chosen by a limiting argument. -/
theorem geometric (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hk : 0<k) (hc : 0≤c) (hc' : -s*c<1) (z : Space n)
    (ha : a ∈ BP.interval s) (hb : b ∈ BP.interval s) (hab : a<b)
    (hsmall : delta (body s f k c z a) (body s f k c z b) < volume.real (body s f k c z b)) :
    let H := body s f k c z
    let D := delta (H a) (H b)
    FP.dist s f ≤ overflow f s k c (augment (H b)) +
      (amplitude f s c (M f*k^n*volume.real (H b)) +
        M f*(k*((b+c)/(b-a)))^n*D * (4*mass n s b + mass n s c)) := by
  intro H D
  let W := augment (H b)
  let m := M f*k^n*volume.real (H b)
  let r := M f*(k*((b+c)/(b-a)))^n*D
  obtain ⟨hW,h₀,hlevel⟩ := rough_corrected hf hc hk z ha hb hab hsmall
  obtain ⟨hi,hd⟩ := affine_cost hf hn hs hk hc hc' hW h₀ z
  obtain ⟨hj,hj'⟩ := error_int hf hs hc hb.1.le m r
  refine hd.trans (add_le_add_left (le_trans ?_ hj'.le) _)
  apply setIntegral_mono_on hi hj measurableSet_Ioi
  intro y hy
  have hm := hlevel (T s y) (MT.T_mem s hy)
  simp only [BP.K,time_T] at hm
  have hp := mul_pos hf.M_eq.1 (Real.exp_pos (-y))
  refine (mul_le_mul_of_nonneg_right hm hp.le).trans ?_
  rw [add_mul,amplitude_eq hf]
  apply add_le_add le_rfl
  change (4*(k*(b+c)*(T s y+b)/(b-a))^n+(k*(T s y+c))^n*((b+c)/(b-a))^n) *
    D * _ ≤ r*(4*weight n s b y + weight n s c y)
  unfold r weight BP.high
  simp only [div_pow,mul_pow]
  exact le_of_eq (by ring)

end Planar.JGTV
