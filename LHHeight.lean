import KGProfile
import LHSurface

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}
namespace Frame
open KG
variable {w : ℝ} {S : Set E} {p : E}

theorem cap (Q : KG.Profile S) (hv : volume.real S=1) (hx : x∈Icc (0:ℝ) 1) :
    Q.width*(Q.hi x+Q.lo x)≤4 := by
  let J := Icc (x/2) ((1+x)/2)
  have hj : J⊆Icc (0:ℝ) 1 := Icc_subset_Icc (by linarith only [hx.1]) (by linarith only [hx.2])
  let f := fun x => Q.hi x+Q.lo x
  have hh : IntegrableOn f (Icc 0 1) := Q.intHi.add Q.intLo
  have hf : ConcaveOn ℝ (Icc 0 1) f := Q.concaveHi.add Q.concaveLo
  have hn (x) (hx : x∈Icc (0:ℝ) 1) : 0≤f x := by unfold f;linarith only [Q.edge x hx]
  have hm (y) (hy : y∈J) : f x/2≤f y := by
    have ht : 2*y-x ∈ Icc (0:ℝ) 1 := by constructor <;> linarith only [hy.1,hy.2]
    have h := hf.2 hx ht (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    simp only [smul_eq_mul,show 1/2*x+1/2*(2*y-x)=y by ring] at h
    have hn' := hn _ ht
    unfold f at h hn' ⊢
    linarith! only [h,hn']
  have hl : IntegrableOn (fun _ => f x/2) J :=
    integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top)
  have he := (setIntegral_mono_on hl (hh.mono_set hj) measurableSet_Icc hm).trans
    (setIntegral_mono_set hh ((ae_restrict_mem measurableSet_Icc).mono hn)
      (Eventually.of_forall hj))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,
    max_eq_left (by linarith : 0≤(1+x)/2-x/2)] at he
  have ha : (∫ t in Icc (0:ℝ) 1, f t)*Q.width=1 := Q.area.trans hv
  change Q.width*f x≤4
  unfold f at he ha ⊢
  linarith! only [ha,mul_le_mul_of_nonneg_right he Q.pos.le]

end Frame

end Planar.LH
