import JWPivot

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
structure Ray (l : ℝ → ℝ) : Prop where
  slope : allowed l
  integrable : Integrable (fun r => R 2 r * l r) unit

theorem Ray.affine (hx : 0 ≤ x) (y : ℝ) : Ray (fun r => x+y*r) := by
  constructor
  · intro r hr s hs hrs
    rw [div_le_div_iff₀ hs.1 hr.1]
    dsimp only
    linarith only [mul_le_mul_of_nonneg_left hrs hx]
  · exact ((show Continuous (fun r => R 2 r*(x+y*r)) by unfold R; fun_prop
      ).integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem Ray.cost_int {l : ℝ → ℝ} (hl : Ray l) (d : ℝ) :
    Integrable (fun r => R 2 r * fee d (l r)) unit := by
  letI : SFinite unit := by unfold unit; infer_instance
  letI : SFinite pos := by unfold pos; infer_instance
  have hi (n : ℕ) : Integrable (pdf n) pos := pdf_int n
  have h₁ := ((R_int 2).mul_prod (hi 2)).const_mul d
  have h₂ := (hl.integrable.mul_prod (hi 3)).const_mul 3
  apply (h₁.sub h₂).abs.integral_prod_left.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
  have h : 0 ≤ R 2 r := by norm_num [R]; linarith [hr.1]
  unfold fee
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  change |d*(R 2 r*pdf 2 t) - 3*(R 2 r*l r*pdf 3 t)| = _
  rw [show d*(R 2 r*pdf 2 t)-3*(R 2 r*l r*pdf 3 t) =
    R 2 r*(d*pdf 2 t-3*l r*pdf 3 t) by ring,abs_mul,abs_of_nonneg h]

theorem Ray.integral {l : ℝ → ℝ} (hl : Ray l) (c d : ℝ) :
    Integrable (fun r => R 2 r * excess c d (l r)) unit := by
  have he : (fun r => R 2 r * excess c d (l r)) =
      fun r => R 2 r * fee d (l r) - ((c*d)*R 2 r-(3*c)*(R 2 r*l r)) := by
    ext r
    unfold excess
    ring
  rw [he]
  exact (hl.cost_int d).sub (((R_int 2).const_mul _).sub (hl.integrable.const_mul _))
end Planar.JW
