import FSChart
import FSEarly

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

def cut (s δ : ℝ) (U : Arm s) :=
  ∫ y in Ioc (0:ℝ) δ, Real.exp (-y)*(U.a+U.u*T s y-U.R (T s y))

theorem cut_noise (f : ℝ → ℝ) (δ : ℝ) :
    (∫ y in Ioc (0:ℝ) δ, f y ∂noise) =
      ∫ y in Ioc (0:ℝ) δ, Real.exp (-y)*f y := by
  rw [← integral_indicator measurableSet_Ioc,noise_int,integral_Ici_eq_integral_Ioi,
    show (fun y => Real.exp (-y)*(Ioc (0:ℝ) δ).indicator f y) =
      (Ioc (0:ℝ) δ).indicator (fun y => Real.exp (-y)*f y) by
        ext y; by_cases hy : y ∈ Ioc (0:ℝ) δ <;> simp [hy],
    setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right Ioc_subset_Ioi_self]

theorem cut_eq (hs : 0 < 1+s) (U : Arm s) (δ : ℝ) :
    cut s δ U = ∫ u in I, early s (U.A u) δ := by
  have hi : Integrable (Function.uncurry (fun u y => -residual s (U.A u) y))
      ((volume.restrict I).prod (noise.restrict (Ioc 0 δ))) := by
    apply (U.mix.prod_int hs).neg.mono_measure
    rw [Measure.prod_restrict,Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_mono (Set.prod_mono Subset.rfl (subset_univ _)) le_rfl
  unfold early cut
  simp_rw [← cut_noise]
  rw [integral_integral_swap (f:=fun u y => -residual s (U.A u) y) hi]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro y hy
  dsimp only
  rw [integral_neg,← U.mix.residual_eq hs hy.1,neg_sub]
  rfl

theorem cut_lower (hs : 0 < 1+s) (U : Arm s) (hb' : b < 1/2)
    (he : ∀ l:ℝ, 0≤l → l≤δ → b*energy s l ≤ early s l δ) :
    b*cost s U.R - 2*tailE s δ U.A ≤ cut s δ U := by
  have hi : Integrable (Function.uncurry (fun u y => -residual s (U.A u) y))
      ((volume.restrict I).prod (noise.restrict (Ioc 0 δ))) := by
    apply (U.mix.prod_int hs).neg.mono_measure
    rw [Measure.prod_restrict,Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_mono (Set.prod_mono Subset.rfl (subset_univ _)) le_rfl
  have hj : IntegrableOn (fun u => early s (U.A u) δ) I := by
    simp_rw [early,← cut_noise]
    exact hi.integral_prod_left
  rw [cut_eq hs,(U.mix.cost hs).2,tailE,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((U.mix.cost hs).1.const_mul b) ((U.mix.tail_int hs δ).const_mul 2)]
  apply integral_mono (((U.mix.cost hs).1.const_mul b).sub ((U.mix.tail_int hs δ).const_mul 2)) hj
  intro u
  change b * energy s (U.A u) - 2 * away s δ (U.A u) ≤ early s (U.A u) δ
  by_cases hu : δ ≤ U.A u
  · rw [away,if_pos hu]
    have hn : 0 ≤ energy s (U.A u) := by unfold energy;positivity
    have hh : -energy s (U.A u) ≤ early s (U.A u) δ := early_lower hs (U.mix.nn _) δ
    linarith only [hh,hn,mul_le_mul_of_nonneg_right hb'.le hn]
  rw [away,if_neg hu,mul_zero,sub_zero]
  exact he _ (U.mix.nn _) (le_of_not_ge hu)

end Planar.FS
