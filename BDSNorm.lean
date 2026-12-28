import BDSBase
import BBYFit
import BBYKernel
import BCJBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BDS
open Ref XT YH ICZ BCL
variable {N : ℕ} {s c h r t u v d z : ℝ} {f g : ℝ → ℝ}


def rate (N : ℕ) (s : ℝ) (f : ℝ → ℝ) (y : ℝ) := w N s y*f (T s y)⁻¹

def Pay (N : ℕ) (s : ℝ) (f : ℝ → ℝ) (u : ℝ) : Prop :=
  IntegrableOn (rate N s f) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ), rate N s f y)=u*FG.J N s 0

theorem Pay.congr (hf : Pay N s f u) (he : ∀ X>0, f X=g X) : Pay N s g u := by
  have h : EqOn (rate N s f) (rate N s g) (Ioi (0:ℝ)) := by
    intro y hy
    rw [rate,rate,he _ (inv_pos.mpr (T_pos s hy))]
  exact ⟨hf.1.congr_fun h measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi h).symm.trans hf.2⟩

theorem Pay.scale (hf : Pay N s f u) (r : ℝ) : Pay N s (fun X => r*f X) (r*u) := by
  have he : rate N s (fun X => r*f X) = fun y => r*rate N s f y := by
    funext y
    rw [rate,rate,mul_left_comm]
  rw [Pay,he]
  exact ⟨hf.1.const_mul r,by rw [integral_const_mul,hf.2,mul_assoc]⟩

theorem Pay.add (hf : Pay N s f u) (hg : Pay N s g v) :
    Pay N s (fun X => f X+g X) (u+v) := by
  have he : rate N s (fun X => f X+g X) = rate N s f+rate N s g := by
    funext y
    simp only [Pi.add_apply,rate,mul_add]
  rw [Pay,he]
  refine ⟨hf.1.add hg.1,?_⟩
  simp only [Pi.add_apply,integral_add hf.1 hg.1,hf.2,hg.2,add_mul]

theorem Pay.sub (hf : Pay N s f u) (hg : Pay N s g v) :
    Pay N s (fun X => f X-g X) (u-v) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem split (ha : Pay N s (fun X => f X+g X) u)
    (hb : Pay N s (fun X => f X-g X) v) :
    Pay N s f ((u+v)/2) ∧ Pay N s g ((u-v)/2) := by
  rw [show (u+v)/2=1/2*(u+v) by ring,show (u-v)/2=1/2*(u-v) by ring]
  exact ⟨((ha.add hb).scale (1/2)).congr (by intros;ring),
    ((ha.sub hb).scale (1/2)).congr (by intros;ring)⟩

theorem total {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ} {C : ι → ℝ}
    (hf : ∀ i, Pay N s (F i) (C i)) (m : ι → ℝ) :
    Pay N s (fun X => ∑ i, m i*F i X) (∑ i, m i*C i) := by
  have he : rate N s (fun X => ∑ i, m i*F i X) =
      fun y => ∑ i, rate N s (fun X => m i*F i X) y := by
    funext y
    simp only [rate,Finset.mul_sum]
  rw [Pay,he]
  have hi (i : ι) (_ : i∈Finset.univ) := ((hf i).scale (m i)).1
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => ((hf i).scale (m i)).2)

end Planar.BDS
