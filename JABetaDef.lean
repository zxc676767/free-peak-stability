import JAAux

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


def betaD (a b u : ℝ) :=
  u^(a-1) * (1-u)^(b-1) * Real.Gamma (a+b) / (Real.Gamma a * Real.Gamma b)

def betaLaw (a b : ℝ) := (volume.restrict (Ioo (0:ℝ) 1)).withDensity
  (fun x => ENNReal.ofReal (betaD a b x))

theorem betaD_meas (a b : ℝ) : Measurable (betaD a b) := by unfold betaD;fun_prop

theorem lin_beta (a b : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ u, g u ∂betaLaw a b) =
      ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (betaD a b u) * g u :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (betaD_meas a b).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _

theorem beta_scale (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (ht : t ∈ Ioo (0:ℝ) 1) :
    x * (density a (x*t) * density b (x-x*t)) = density (a+b) x * betaD a b t := by
  have he : x-x*t = x*(1-t) := by ring
  have h : x^(a+b-1) = x * (x^(a-1) * x^(b-1)) := by
    rw [←Real.rpow_add hx,show a+b-1 = (a-1+(b-1))+1 by ring,
      Real.rpow_add hx,Real.rpow_one,mul_comm]
  unfold density betaD
  rw [he,Real.mul_rpow hx.le ht.1.le,Real.mul_rpow hx.le (sub_nonneg.mpr ht.2.le),h]
  have hg := Real.Gamma_pos_of_pos (add_pos ha hb)
  have h₁ := Real.Gamma_pos_of_pos ha
  have h₂ := Real.Gamma_pos_of_pos hb
  have he' : Real.exp (-(x*t)) * Real.exp (-(x*(1-t))) = Real.exp (-x) := by
    rw [← Real.exp_add];congr 1;ring
  rw [←he']
  field_simp
  ring

end Planar.JA
