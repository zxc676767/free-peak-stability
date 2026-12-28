import FSArm

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s : ℝ}

open CX
variable {l δ : ℝ}

/-- Signed loss of the hinge compared to its fitted line on the first
part of the information axis. -/
def early (s l δ : ℝ) :=
  ∫ y in Ioc (0:ℝ) δ, Real.exp (-y)*(-residual s l y)

theorem early_abs (hs : 0 < 1+s) (l δ : ℝ) : |early s l δ| ≤ penalty s l := by
  have hp : IntegrableOn (fun y => Real.exp (-y)*|residual s l y|) (Ici 0) :=
    (noise_iff _).mp (residual_int hs l).abs
  rw [early,← Real.norm_eq_abs,penalty,noise_int]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
  exact setIntegral_mono_set hp (ae_of_all _ (fun _ => by positivity))
    (Eventually.of_forall fun _ hx => hx.1.le)

theorem early_lower (hs : 0 < 1+s) (hl : 0 ≤ l) (δ : ℝ) :
    -(Real.exp (-((1+s)*l))*l^2) ≤ early s l δ :=
  (neg_le_neg (penalty_le hs hl)).trans (abs_le.mp (early_abs hs l δ)).1

theorem early_tail (hs : 0 < 1+s) (hl : 0 ≤ l) (hd : 0 ≤ δ) :
    early s l δ = ∫ y in Ioi δ, Real.exp (-y)*residual s l y := by
  have h₀ : (∫ y, residual s l y ∂noise) = 0 := by
    change (∫ y, FSH.bent s l y - FSH.line s l y ∂noise) = 0
    rw [integral_sub (FSH.bent_int hs l) (FSH.line_int hs l),FSH.balance hs hl,sub_self]
  have hi : IntegrableOn (fun y => Real.exp (-y)*residual s l y) (Ioi 0) :=
    ((noise_iff _).mp (residual_int hs l)).mono_set Ioi_subset_Ici_self
  rw [noise_int,integral_Ici_eq_integral_Ioi,← Ioc_union_Ioi_eq_Ioi hd,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hd))] at h₀
  unfold early
  simp_rw [mul_neg,integral_neg]
  exact neg_eq_of_add_eq_zero_right h₀

end Planar.FS
