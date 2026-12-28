import OPRates
import OPFatou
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


theorem full_measurable (m : ℕ) (s u v : ℝ) : Measurable (full m s u v) := by
  have ht := (T_continuous s).measurable
  have hc : Measurable (cap s u v) := by
    refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ ?_
    · exact ((measurable_const.sub ht).mul measurable_const).div measurable_const
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ ?_
    · exact ((ht.sub measurable_const).mul measurable_const).div measurable_const
    exact ((measurable_const.sub ht).mul (ht.sub measurable_const)).div ht
  have hf : Continuous (conversion (m+2) s u v) := by
    unfold conversion q
    have := T_continuous s
    fun_prop
  exact hf.measurable.mul (measurable_const.mul hc)

theorem full_nn (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) (hy : 0<y) :
    0≤full m s u v y := by
  refine mul_nonneg ?_ (mul_nonneg (amplitude_pos hs h).le (cap_nn h hy))
  have h₁ := target_pos hs
  have h₂ := T_pos s hy
  unfold conversion
  positivity

theorem full_integrated (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s)) (hE : 0≤E)
    (hl : ∀ y>0, Lower (fun j => bills s u v (F j) y) (full m s u v y*E)) :
    IntegrableOn (fun y => full m s u v y*E) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ), full m s u v y)*E≤1 := by
  have hn : 0<m+2 := by omega
  have hp (y) (hy : y ∈ Ioi (0:ℝ)) := mul_nonneg (full_nn hs h hy) hE
  have hh : ∀ᶠ j in atTop, IntegrableOn (bills s u v (F j)) (Ioi 0) ∧
      (∀ y∈Ioi (0:ℝ), 0≤bills s u v (F j) y) ∧ (∫ y in Ioi (0:ℝ), bills s u v (F j) y)≤2 := by
    filter_upwards [hf.eventually (bills_limit hn hs h (by norm_num : (1:ℝ)<2)),
      hf.eventually (near_data _ _)] with j hj hF
    exact ⟨hj.1,fun _ _ => bills_nn hF.2 _ _ _,hj.2⟩
  have hi := integrable_lower measurableSet_Ioi
    ((full_measurable m s u v).mul measurable_const) hp hh hl
  refine ⟨hi,?_⟩
  rw [←integral_mul_const]
  exact integrate_lower measurableSet_Ioi hi hp (hh.mono fun _ hj => ⟨hj.1,hj.2.1⟩)
    hl (fun _ hc => (hf.eventually (bills_limit hn hs h hc)).mono fun _ hj => hj.2)

end Planar.OP
