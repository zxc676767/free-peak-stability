import OPGlobal
import OPDefect
import OPOffset
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension JS JGTV ND Ref
variable {n m : ℕ} {s u v y a t c E : ℝ}
  {f : Space n → ℝ}

open LU
variable {F : ℕ → Space (m+2) → ℝ} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {o w : ℕ → Space (m+2)} {z : Space (m+2)}
  {K : Set (Space (m+2))} {C : ℕ → Set (Space (m+2))}
  {g : NJ.Dir (m+2) → ℝ}

variable {x b d : ℝ}


def residualMagnitude (s u v : ℝ) (f : Space (m+2) → ℝ) (E : ℝ) :=
  (∫ y in Ioi (0:ℝ), |bills s u v f y-full m s u v y*E|)+offsetCost s u v f

/-- Exact limiting remainder in the integrated estimate. The two positive
parts are the normalized weighted L¹ mismatch from the predicted profile
and the scalar offset contribution. -/
theorem remainder
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      C (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : OQ.FiniteTest K 0 2 g E) (hE' : 0≤E) :
    Tendsto (fun j => residualMagnitude s u v (F j) E) atTop
      (𝓝 (1-(∫ y in Ioi (0:ℝ), full m s u v y)*E)) := by
  have hn : 0<m+2 := by omega
  have hm := (OQ.finite_iff hal.body (OQ.good_two hal.square)).mp hE
  have hr := (full_finite hs h hf he hal hE hE').1
  rw [←integral_mul_const]
  refine defect_limit (F:=fun j => bills s u v (F j)) (p:=fun j => offsetCost s u v (F j))
    measurableSet_Ioi hr (fun y hy => mul_nonneg (full_nn hs h hy) hE')
    ?_ (fun y hy => all_bills hs h hf he hal hm hy) ((budget_converges hn hs h).comp hf)
  filter_upwards [hf.eventually (bills_limit hn hs h (by norm_num : (1:ℝ)<2)),
    hf.eventually (near_data _ _)] with j hj hF
  exact ⟨hj.1,fun _ _ => bills_nn hF.2 _ _ _⟩

theorem saturated_iff
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      C (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : OQ.FiniteTest K 0 2 g E) (hE' : 0≤E) :
    (∫ y in Ioi (0:ℝ), full m s u v y)*E=1 ↔
    (Tendsto (fun j => ∫ y in Ioi (0:ℝ), |bills s u v (F j) y-full m s u v y*E|)
      atTop (𝓝 0) ∧ Tendsto (fun j => offsetCost s u v (F j)) atTop (𝓝 0)) := by
  have ht := remainder hs h hf he hal hE hE'
  constructor
  · intro h₀
    rw [h₀,sub_self] at ht
    have hp : ∀ᶠ j in atTop, 0≤offsetCost s u v (F j) := by
      have hn : 0<m+2 := by omega
      filter_upwards [hf.eventually (near_data _ _),hf.eventually (near_cross hn hs h)]
        with j hj hk
      exact div_nonneg (mul_nonneg (V.coeff_pos hn hs).le (pow_nonneg hk.2.1 _)) hj.2.le
    exact ⟨squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
      (hp.mono fun _ hj => le_add_of_nonneg_right hj) ht,
      squeeze_zero' hp (Eventually.of_forall fun _ => le_add_of_nonneg_left
        (integral_nonneg fun _ => abs_nonneg _)) ht⟩
  rintro ⟨h₀,h₁⟩
  have hv := h₀.add h₁
  rw [add_zero] at hv
  exact (sub_eq_zero.mp (tendsto_nhds_unique ht hv)).symm

end Planar.OP
