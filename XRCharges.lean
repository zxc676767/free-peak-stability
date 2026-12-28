import XRPay
import XRCharts

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XR
open Dimension ND Ref BP BL PR LB LB.Patch
variable {A : Set KG.E} {S : KG.Profile A}
  {s c u t γ η L r B D d β H ρ α δ v p : ℝ} {F : Set E}
  {z x : E} {f : ℝ → E} {m : ℝ → ℝ} {Q : ℝ → Set ℝ} {U V : ℝ → ℝ}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

/-- The two rows compensate the horizontal displacement and change of
peak. All other boundary patches carry the ordinary quantile price. -/
def adjustment (S : KG.Profile A) (p t : ℝ) := 2*p/(S.width*S.hi t)

structure Prices (S : KG.Profile A) (s c p : ℝ) : Prop where
  short : Wall s c (p-adjustment S p 0)
  long : Ordinary s c (p-adjustment S p 1)

theorem prices (hs : 0<1+2*s) (hq : LB.QData s U V) (ha : LX.Peak U V c)
    (hl : 2*U c ≤ (U c+V (-c))*S.width*S.hi 0)
    (hr : 2*U c ≤ (U c+U (-c))*S.width*S.hi 1) :
    0<U c ∧ 0<S.hi 0 ∧ 0<S.hi 1 ∧ Prices S s c (U c) := by
  obtain ⟨hk,hkp,hR,_⟩ := PX.peak_data hs hq ha
  have hp := hk.trans hkp
  have hw := S.pos
  have hp' := mul_pos (show (0:ℝ)<2 by norm_num) hp
  have hl' := pos_of_mul_pos_right (hp'.trans_le hl) (mul_pos hR hw).le
  have hr' := pos_of_mul_pos_right (hp'.trans_le hr) (mul_pos (add_pos hp hk) hw).le
  have h₀ : adjustment S (U c) 0 ≤ U c+V (-c) := by
    rw [adjustment,div_le_iff₀ (mul_pos hw hl'),← mul_assoc]
    exact hl
  have h₁ : adjustment S (U c) 1 ≤ U c+U (-c) := by
    rw [adjustment,div_le_iff₀ (mul_pos hw hr'),← mul_assoc]
    exact hr
  obtain ⟨⟨_,hu⟩,⟨_,hv⟩⟩ := hq
  exact ⟨hp,hl',hr',wall_price hs hu hv ha.1 (by linarith only [h₀])
    (sub_le_self _ (div_pos hp' (mul_pos hw hl')).le),
    ordinary_price hs hu (Ioo_subset_Icc_self ha.1) (by linarith only [h₁])
      (sub_le_self _ (div_pos hp' (mul_pos hw hr')).le)⟩

def edges (S : KG.Profile A) (p δ η : ℝ) (z : E) (φ : ℝ) :=
  (S.hi 0-δ)*(-adjustment S p 0*z 0-φ) +
  (S.hi 1-δ-δ)*(-adjustment S p 1*far S η z-φ)

theorem pay (h : Anchored S) (H : Fine S δ L) (M : Control S B η z)
    (hF : PR.Solid F) (h₀ : 0∈F) (hs : 0<1+2*s) (hg : 0<γ) (h₁ : γ≤1)
    (hm : Shadow s c p m) (hB : 0<B) (hp : Prices S s c p)
    (hi : Integrable (bill s m A γ η z F)) :
    edges S p δ η z (tax s B L γ) ≤ ∫ x, bill s m A γ η z F x := by
  let C := {x : E | x 0 ≤ L}
  have hc : MeasurableSet C := measurableSet_le (LB.proj 0).measurable measurable_const
  let G := bill s m A γ η z F
  have hn := bill_nn hm hg A η z F
  have hleft (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) (y : ℝ) (hy : y∈Icc (-L) L) :
      r • bottom (1-(S.hi 0-δ)) y ∈ C := by
    change r*y ≤ L
    exact (mul_le_mul_of_nonneg_left hy.2 hr.1.le).trans (mul_le_of_le_one_left H.pos.le hr.2)
  have hl := wall S.compact hF h₀ hs hg h₁ hm (fun _ hr => valid_left h H M hg hr)
    (by linarith only [H.low,H.small] : 0<S.hi 0-δ) H.pos hB hp.short hc hleft hi
  have hr : (S.hi 1-δ-δ)*((p-adjustment S p 1-p)*far S η z-tax s B L γ) ≤
      ∫ x in Cᶜ, G x := by
    apply rows (L:=L) false hi hn hc.compl (fun _ y => S.width-y) (fun _ => reflect _)
    · intro q _ y hy
      change ¬ S.width-y ≤ L
      linarith only [H.width,hy.2]
    · linarith only [H.high]
    intro q hq
    exact regular S.compact hF.compact hs hg hm (valid_right h H M hg hq) H.pos hB hp.long
  rw [show p-adjustment S p 0-p= -adjustment S p 0 by ring] at hl
  rw [show p-adjustment S p 1-p= -adjustment S p 1 by ring] at hr
  exact (add_le_add hl hr).trans_eq (integral_add_compl hc hi)

end Planar.XR
