import OTSharp
import OPResolution
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OT
open Dimension ND BP Ref CX JS
variable {s u v y x : ℝ} {m n : ℕ}

open OP
variable {F : ℕ → Space (m+2) → ℝ} {E : ℝ} {β : ℕ → ℝ}


def constant (s u v : ℝ) := 4*(T s u*T s v/(T s v-T s u))^2

theorem sharp_nn (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) (hy : 0<y) :
    0≤sharpWeight m s u v y := by
  have ht := target_pos hs
  have h₁ := T_pos s h.lo
  have h₂ := T_pos s (h.lo.trans h.hi)
  have h₃ := T_pos s hy
  unfold sharpWeight prefactor
  positivity

theorem sharp_budget (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s)) (hE : 0≤E)
    (hl : ∀ y>0, Lower (fun j => bills s u v (F j) y) (sharpWeight m s u v y*E)) :
    constant s u v*E≤1 ∧
    Tendsto (fun j => (∫ y in Ioi (0:ℝ), |bills s u v (F j) y-sharpWeight m s u v y*E|)+
      offsetCost s u v (F j)) atTop (𝓝 (1-constant s u v*E)) := by
  have hn : 0<m+2 := by omega
  obtain ⟨hi,he⟩ := sharp_integral hs h
  have hp (y) (hy : y ∈ Ioi (0:ℝ)) := mul_nonneg (sharp_nn hs h hy) hE
  have hh : ∀ᶠ j in atTop, IntegrableOn (bills s u v (F j)) (Ioi 0) ∧
      (∀ y∈Ioi (0:ℝ), 0≤bills s u v (F j) y) := by
    filter_upwards [hf.eventually (bills_limit hn hs h (by norm_num : (1:ℝ)<2)),
      hf.eventually (near_data _ _)] with j hj hF
    exact ⟨hj.1,fun _ _ => bills_nn hF.2 _ _ _⟩
  unfold constant
  rw [←he,←integral_mul_const]
  refine ⟨integrate_lower measurableSet_Ioi (hi.mul_const E) hp hh hl ?_,
    defect_limit measurableSet_Ioi (hi.mul_const E) hp hh hl
      ((budget_converges hn hs h).comp hf)⟩
  exact fun _ hc => (hf.eventually (bills_limit hn hs h hc)).mono fun _ hj => hj.2

theorem sharp_saturation (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s)) (hE : 0≤E)
    (hl : ∀ y>0, Lower (fun j => bills s u v (F j) y) (sharpWeight m s u v y*E)) :
    constant s u v*E=1 ↔
    (Tendsto (fun j => ∫ y in Ioi (0:ℝ), |bills s u v (F j) y-sharpWeight m s u v y*E|)
      atTop (𝓝 0) ∧ Tendsto (fun j => offsetCost s u v (F j)) atTop (𝓝 0)) := by
  have ht := (sharp_budget hs h hf hE hl).2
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


end Planar.OT