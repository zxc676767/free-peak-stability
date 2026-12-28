import JGTVRepair
import JGTVMass

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

variable {η ε : ℝ}

def allowance (n : ℕ) (s a b c η : ℝ) :=
  4*(1+stretch n a b)*c^(n+1) + 5*stretch n a b*mass n s b*η

theorem allowance_nn (hs : 0<1+(n:ℝ)*s)
    (hb : 0<b) (hab : a<b) (hc : 0≤c) (hη : 0≤η) :
    0 ≤ allowance n s a b c η := by
  have hp := sub_pos.mpr hab
  have hm := mass_positive hs hb.le
  unfold allowance stretch
  positivity

theorem uniform_small (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hk : 0<k) (hc : 0≤c) (h₁ : c≤1/4) (h₂ : -s*c ≤ 1/2)
    (hcb : c≤b) (z : Space n) (ha : a ∈ BP.interval s) (hb : b ∈ BP.interval s)
    (hab : a<b) (hclose : delta (body s f k c z a) (body s f k c z b) ≤
      η * volume.real (body s f k c z b))
    (hamp : amplitude f s c (M f*k^n*volume.real (body s f k c z b)) ≤ ε) (hη : η<1) :
    FP.dist s f ≤ ε + (1+ε)/mass n s 0 * allowance n s a b c η := by
  let H := body s f k c z
  let V := volume.real (H b)
  let D := delta (H a) (H b)
  let L := stretch n a b
  let v := M f*k^n*V
  have hm := hf.M_eq.1
  have hV : 0<V := (body_solid hf hk hc z hb).pos
  have hv : 0<v := mul_pos (mul_pos hm (pow_pos hk n)) hV
  have hd : D ≤ η*V := hclose
  have hd' : D < V := hd.trans_lt (mul_lt_of_lt_one_left hV hη)
  have hη' : 0≤η := nonneg_of_mul_nonneg_left ((delta_nn _ _).trans hd) hV
  have hj := mass_positive hs hb.1.le
  have hj' := mass_positive hs hc
  obtain ⟨hL,hLs⟩ := stretch_bounds hb.1 hab hc hcb n
  have hL' : 0<L := hL
  have hr := geometric hf hn hs hk hc (by linarith only [h₂]) z ha hb hab hd'
  have h₃ : overflow f s k c (augment (H b)) ≤ v*(4*(1+L)*c^(n+1)) := by
    refine (overflow_le hf hk hc h₁ h₂ _).trans ?_
    have hv' : volume.real (augment (H b)) ≤ (1+L)*V :=
      hull_control hf hk hc hcb z ha hb hab hd'
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv' (by positivity : 0≤4*(M f*k^n))) (pow_nonneg hc (n+1)))
    exact le_of_eq (by unfold v;ring)
  have h₄ : M f*(k*((b+c)/(b-a)))^n*D * (4*mass n s b + mass n s c) ≤
      v*(5*L*mass n s b*η) := by
    have hJ : 4*mass n s b+mass n s c ≤ 5*mass n s b :=
      by linarith only [mass_mono hs hc hcb]
    rw [mul_pow,← mul_assoc]
    exact (mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hLs (mul_pos hm (pow_pos hk n)).le)
        hd (delta_nn _ _) (by positivity)) hJ (by positivity) (by positivity)).trans_eq
          (by unfold v L; ring)
  have hcost : FP.dist s f ≤ ε + v * allowance n s a b c η := by
    refine hr.trans ((add_le_add h₃ (add_le_add hamp h₄)).trans_eq ?_)
    unfold allowance L
    ring
  have hv' : v ≤ (1+ε)/mass n s 0 := (scale_control hf hs hc hv.le).trans
    (div_le_div_of_nonneg_right (add_le_add_left hamp 1) (mass_positive hs le_rfl).le)
  exact hcost.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right hv' (allowance_nn hs hb.1 hab hc hη')) _)

end Planar.JGTV
