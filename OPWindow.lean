import OPShift
import OPVary
import OPMin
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


def window (m : ℕ) (s u v y : ℝ) :=
  factorAt (m+2) s u v y *
    (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*alpha s u v 0 y*(1-alpha s u v 0 y))

theorem bills_sharp
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      C (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : OQ.Moving K 0 2 g E)
    (hy : y∈Ioo u v) (ha : a<window m s u v y*E) :
    ∀ᶠ j in atTop, a<bills s u v (F j) y := by
  have hn : 0<m+2 := by omega
  have hp := factor_pos hs h hy
  rw [window,mul_assoc] at ha
  obtain ⟨b,hb,hb'⟩ := exists_between ((div_lt_iff₀' hp).mpr ha)
  have hv := (varying_limit hn hs h y).comp hf
  have hv' := (hv.mul_const b).eventually_const_lt ((div_lt_iff₀' hp).mp hb)
  have hw := sharp_moving hal hE (alpha_inside h hy le_rfl)
    ((alpha_limit hn hs h (h.lo.trans hy.1)).comp hf) hb'
  filter_upwards [hv.eventually_const_lt hp,hv',hw,hf.eventually (near_data _ _),
    hf.eventually (near_cross hn hs h)] with j hj hj' ht hF hc
  exact hj'.trans_le ((mul_le_mul_of_nonneg_left ht.le hj.le).trans
    (bills_floor h hF.1 hc.1 hc.2.1 hF.2 hy (he j) (o j) (w j) z))

end Planar.OP

namespace Planar.OP
open Dimension JS JGTV ND Ref LU
variable {n m : ℕ} {s u v y a t c E : ℝ} {f : Space n → ℝ}
variable {F : ℕ → Space (m+2) → ℝ} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {o w : ℕ → Space (m+2)} {z : Space (m+2)}
  {K : Set (Space (m+2))} {C : ℕ → Set (Space (m+2))}
  {g : NJ.Dir (m+2) → ℝ}


theorem window_integrable (h : Roots (m+2) s u v) :
    IntegrableOn (window m s u v) (Ioo u v) := by
  have ht := (T_continuous s).continuousOn (s:=Icc u v)
  have hc : ContinuousOn (alpha s u v 0) (Icc u v) := by
    unfold alpha bracket
    exact (((continuousOn_const.sub ht).div_const _).mul continuousOn_const).div
      (ht.add continuousOn_const) (fun _ hy => by
        rw [add_zero]
        exact (T_pos s (h.lo.trans_le hy.1)).ne')
  have hf : Continuous (factorAt (m+2) s u v) := by
    unfold factorAt q
    have := T_continuous s
    fun_prop
  have hw : ContinuousOn (window m s u v) (Icc u v) :=
    hf.continuousOn.mul ((continuousOn_const.mul hc).mul (continuousOn_const.sub hc))
  exact (hw.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem window_positive (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) (hy : y∈Ioo u v) :
    0<window m s u v y := by
  have h₁ := factor_pos hs h hy
  obtain ⟨ha,hb⟩ := alpha_inside h hy (le_refl 0)
  have hc := sub_pos.mpr hb
  unfold window
  positivity

theorem window_bound
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      C (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : OQ.Moving K 0 2 g E) (hE' : 0≤E) :
    (∫ y in Ioo u v, window m s u v y)*E≤1 := by
  have hn : 0<m+2 := by omega
  let J := Ioo u v
  have hJ : J ⊆ Ioi 0 := fun _ hy => h.lo.trans hy.1
  rw [← integral_mul_const]
  refine integrate_lower (F:=fun j => bills s u v (F j)) measurableSet_Ioo
    ((window_integrable h).mul_const E) (fun _ hy => mul_nonneg
      (window_positive hs h hy).le hE') ?_ ?_ ?_
  · filter_upwards [hf.eventually (bills_limit hn hs h (by norm_num : (1:ℝ)<2)),
      hf.eventually (near_data _ _)] with j hj hF
    exact ⟨hj.1.mono_set hJ,fun _ _ => bills_nn hF.2 _ _ _⟩
  · exact fun _ hy _ ha => bills_sharp hs h hf he hal hE hy ha
  intro c hc
  filter_upwards [hf.eventually (bills_limit hn hs h hc),hf.eventually (near_data _ _)]
    with j hj hF
  exact (setIntegral_mono_set hj.1 (ae_of_all _ fun _ => bills_nn hF.2 _ _ _)
    (Eventually.of_forall hJ)).trans hj.2

theorem window_finite
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      C (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : OQ.FiniteTest K 0 2 g E) (hE' : 0≤E) :
    (∫ y in Ioo u v, window m s u v y)*E≤1 :=
  window_bound hs h hf he hal ((OQ.finite_iff hal.body (OQ.good_two hal.square)).mp hE) hE'

end Planar.OP
