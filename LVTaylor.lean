import LVCenter

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0} {F : Space n → Space n}
  {u w : Space n} {R D P : ℝ}

variable {φ : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}
    {L : ℝ≥0} {M : ℝ}

theorem taylor (hd : ∀ x, HasFDerivAt φ (G x) x) (hl : LipschitzWith L G)
    (x y : Space n) :
    |φ y-φ x-G x (y-x)| ≤ L * ‖y-x‖^2 := by
  let s := closedBall x ‖y-x‖
  let f := fun z => φ z-G x z
  let F := fun z => G z-G x
  have h (z) (_ : z∈s) : HasFDerivWithinAt f (F z) s z :=
    ((hd z).sub (G x).hasFDerivAt).hasFDerivWithinAt
  have h₁ (z) (hz : z∈s) : ‖F z‖ ≤ (L:ℝ)*‖y-x‖ := by
    apply hl.norm_sub_le_of_le
    rw [← dist_eq_norm]
    exact mem_closedBall.mp hz
  have h₂ := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    h h₁ (mem_closedBall_self (norm_nonneg _)) (show y∈s by simp [s,dist_eq_norm])
  rwa [Real.norm_eq_abs,show f y - f x = φ y-φ x-G x (y-x) by
    unfold f; rw [map_sub];ring,mul_assoc,←sq] at h₂

theorem Transport.taylor_integral (h : Transport A C X Y) (w : Space n)
    (hd : ∀ x, HasFDerivAt φ (G x) x) (hl : LipschitzWith L G) :
    |(∫ x in C, φ (X x-w)) - (∫ x in C, φ x) -
      (∫ x in C, G x (disp X w x))| ≤
      (L:ℝ)*(∫ x in C, ‖disp X w x‖^2) := by
  have hf : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hi : IntegrableOn (fun x => φ (X x-w)) C :=
    (hf.comp (h.lx.continuous.sub continuous_const)).continuousOn.integrableOn_compact h.c.compact
  have hj : IntegrableOn φ C :=
    hf.continuousOn.integrableOn_compact h.c.compact
  have hk : IntegrableOn (fun x => G x (disp X w x)) C :=
    (hl.continuous.clm_apply (h.lip w).continuous).continuousOn.integrableOn_compact h.c.compact
  have hs : IntegrableOn (fun x => ‖disp X w x‖^2) C :=
    ((h.lip w).continuous.norm.pow 2).continuousOn.integrableOn_compact h.c.compact
  have hu : IntegrableOn (fun x => φ (X x-w) - φ x) C := hi.integrable.sub hj.integrable
  rw [← integral_sub hi hj,← integral_sub hu hk,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hu.integrable.sub hk.integrable).abs
      (hs.integrable.const_mul _) (fun x => ?_))
  have he := taylor hd hl x (X x-w)
  rwa [show X x-w-x = disp X w x by unfold disp;abel] at he

theorem Transport.test (h : Transport A C X Y) {E : ℝ}
    (hs : (∫ x in C, ‖disp X w x‖^2) ≤ E*(volume.real C-1))
    (hd : ∀ x, HasFDerivAt φ (G x) x) (hl : LipschitzWith L G)
    (hp : ∀ x∈A, |φ (x-w)| ≤ M) :
    |(∫ x in A, φ (x-w)) - (∫ x in C, φ x) -
      (∫ x in C, G x (disp X w x))| ≤
      (M+L*E)*(volume.real C-1) := by
  have hf : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hp' := h.pair (φ:=fun x => φ (x-w)) (hf.comp
    (continuous_id'.sub continuous_const)) hp
  rw [abs_sub_comm] at hp'
  have ht := (h.taylor_integral w hd hl).trans (mul_le_mul_of_nonneg_left hs
    (NNReal.coe_nonneg _))
  have aux (x y z u : ℝ) : |x-z-u| ≤ |x-y| + |y-z-u| := by
    rw [show x-z-u=x-y+(y-z-u) by ring]
    exact abs_add_le _ _
  exact (aux _ _ _ _).trans ((add_le_add hp' ht).trans_eq (by ring))

end Planar.LV

