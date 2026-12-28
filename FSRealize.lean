import FSCut
import FSCalibration

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

variable {δ η r : ℝ} {f g : Space 1 → ℝ}
open V.Free

namespace Chart
variable (X : Chart s f)

theorem norm :
    X.h+(X.L.u+X.J.u)/(1+s) = 1 := by
  have hL := (X.L.mix.param X.hs).2.2.2.1
  have hJ := (X.J.mix.param X.hs).2.2.2.1
  rw [h,Arm.a,Arm.a,Arm.u,Arm.u,add_div,add_add_add_comm,hL,hJ]
  exact (stats X.hf X.hs X.L.mix.adm X.J.mix.adm X.total).1

theorem usum : X.L.u+X.J.u = (1+s)*(1-X.h) := by
  rw [mul_comm]
  exact (div_eq_iff X.hs.ne').mp (by linarith only [X.norm])

theorem fitted (hh : X.h < 1) :
    ∃ g : Space 1 → ℝ, Law s g ∧ BL.ProfileOf g (high s X.c) ∧ M g=M f ∧
      BL.tv f g = armDiff s X.L.R X.L.a X.L.u/2 + armDiff s X.J.R X.J.a X.J.u/2 := by
  obtain ⟨ha,hu,_⟩ := X.L.mix.param X.hs
  obtain ⟨hb,hv,_⟩ := X.J.mix.param X.hs
  have hp : 0 < X.L.u+X.J.u := X.usum.symm ▸ mul_pos X.hs (sub_pos.mpr hh)
  rw [c,← X.usum]
  exact X.realize _ _ _ _ ha hb hu hv X.norm hp

theorem lifted (hh : X.h < 1) (hg : Law s g) (hp : BL.ProfileOf g (high s X.c)) (hy : 0<y) :
    V.lift g y = Real.exp (-y)*(X.L.a+X.L.u*T s y+(X.J.a+X.J.u*T s y)) := by
  have hs := X.hs
  have hc : 0 ≤ X.c := div_nonneg
    (add_nonneg (X.L.mix.param hs).1 (X.J.mix.param hs).1) (mul_pos hs (sub_pos.mpr hh)).le
  have hd : 0 < X.c+1/(1+s) := by positivity
  have he : BP.high s X.c = (fun t => X.c+1*T s t) := by ext;simp [BP.high,add_comm]
  have hm : (X.L.u+X.J.u)*(X.c+1/(1+s))=1 := by
    rw [mul_add,c,← X.usum,mul_div_cancel₀ _ (show X.L.u+X.J.u ≠ 0 by
      rw [X.usum];exact (mul_pos hs (sub_pos.mpr hh)).ne'),← mul_div_assoc,mul_one]
    exact X.norm
  rw [V.lift,← pR_eq hg one_pos,pR,radius_power hg one_pos,K_T,hp y hy,he,FSO.line_mass hs]
  congr 1
  rw [div_eq_iff hd.ne',add_add_add_comm X.L.a,← h,← add_mul]
  have ht : X.h = (X.L.u+X.J.u)*X.c := by
    rw [c,X.usum,mul_div_cancel₀ _ (mul_pos hs (sub_pos.mpr hh)).ne']
  rw [ht]
  linear_combination -(X.c+T s y)*hm

theorem exact_pressure (hh : X.h < 1) (hg : Law s g) (hp : BL.ProfileOf g (high s X.c))
    (hm : M g=M f) (hd : 0 < δ) :
    FL.pressure g (M f*Real.exp (-δ)) - FL.pressure f (M f*Real.exp (-δ)) =
      cut s δ X.L + cut s δ X.J := by
  have hi : IntegrableOn (V.lift f) (Ioc 0 δ) := by
    rw [show V.lift f = pR 1 s (BP.radius s f) from funext fun y => (pR_eq X.hf one_pos y).symm]
    exact (pR_mass X.hf one_pos).1.mono_set Ioc_subset_Ioi_self
  have hj : IntegrableOn (V.lift g) (Ioc 0 δ) := by
    rw [show V.lift g = pR 1 s (BP.radius s g) from funext fun y => (pR_eq hg one_pos y).symm]
    exact (pR_mass hg one_pos).1.mono_set Ioc_subset_Ioi_self
  have hu (U : Arm s) : IntegrableOn (fun y => Real.exp (-y)*(U.a+U.u*T s y-U.R (T s y))) (Ioc 0 δ) := by
    have hk : IntegrableOn (fun y => Real.exp (-y)*U.R (T s y)) I := by
      simpa only [noise_iff,integrableOn_Ici_iff_integrableOn_Ioi,pow_zero,mul_one]
        using adm_int U.mix.adm X.hs (Nat.zero_le 2)
    simp_rw [mul_sub]
    exact IntegrableOn.mono_set ((FSO.line_int X.hs U.a U.u).sub hk) Ioc_subset_Ioi_self
  rw [FL.pressure_lift X.hf hd,← hm,FL.pressure_lift hg hd,← integral_sub hj hi,
    cut,cut,← integral_add (hu X.L) (hu X.J)]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro y hy
  simp only [Pi.sub_apply,Pi.add_apply,X.lifted hh hg hp hy.1]
  rw [V.lift,← pR_eq X.hf one_pos,pR,pow_one,← X.total _ (PR.time_mem s hy.1)]
  ring

end Chart

end Planar.FS
