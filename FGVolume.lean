import FGSeries
import VBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
open BP Ref Center
variable {n m : ℕ} {s x z t : ℝ}

open ND Dimension

/-- Direct transfer from the actual level volumes, with arbitrary volume
scale V. Probability normalization determines the peak. -/
theorem volume_rules {f : Space n → ℝ} {P : ℝ → ℝ} {V₀ : ℝ}
    (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hf : Law s f)
    (hp : ∀ y > 0, volume.real (level f y) = V₀*P y) :
    M f * V₀ * BP.moment 1 P 0 = 1 ∧
    V.errorV s f = vgap n s (BP.moment 1 P) := by
  let F := BP.radius s f ∘ T s
  have hm : BP.moment n F 0 = 1 :=
    (pR_mass_eq n s (BP.radius s f)).symm.trans (pR_mass hf hn).2
  have hF : BL.ProfileOf f F := by
    intro y _
    rw [hm,div_one]
    exact (show F y ^ n = _ by
      unfold F
      rw [Function.comp_apply,radius_power hf hn,K_T]).symm
  have he (i : ℕ) : BP.moment n F i = M f * V₀ * BP.moment 1 P i := by
    rw [BP.moment,BP.moment,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only [F,Function.comp_apply]
    rw [radius_power hf hn,K_T,hp y hy,pow_one]
    ring
  have h₀ := (he 0).symm.trans hm
  have hnz : M f * V₀ ≠ 0 := left_ne_zero_of_mul (h₀.trans_ne one_ne_zero)
  refine ⟨h₀,?_⟩
  rw [V.errorV,(BL.moments hf hn hs hF).2,BP.var,BP.avg,he 0,he 1,he 2,
    mul_div_mul_left _ _ hnz,mul_div_mul_left _ _ hnz,vgap]
  ring

end Planar.FG
