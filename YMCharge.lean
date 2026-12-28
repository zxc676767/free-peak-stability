import ZZSlice
import YRParam
import YFResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YM
open Ref YR
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {W : ℕ → Set (Space (m+2))} {β y t s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


variable {n : ℕ} {f g : Space n → ℝ} {c D : ℝ}

def charged (f g : Space n → ℝ) (D c y : ℝ) :=
  XU.density f g D y - c*ZZ.signedLoss f g D y

theorem budget (hf : Law s f) (hg : Law s g) (hd : 0<D) (hc : c∈Ioo (-1:ℝ) 1) :
    IntegrableOn (charged f g D c) (Ioi 0) ∧
    (∀ y>0, 0≤charged f g D c y) ∧
    (∫ y in Ioi 0, charged f g D c y) ≤ 2*BL.tv f g/(M f*D) := by
  obtain ⟨hi,he,hu⟩ := ZZ.signed_int hf hg hd
  have ht := XU.density_int hf hg D
  have hj : Integrable (charged f g D c) := ht.sub (hi.const_mul _)
  have hp (y) : 0≤charged f g D c y := by
    refine sub_nonneg.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hc.1.le,hc.2.le⟩)).trans (hu y)
  refine ⟨hj.integrableOn,fun _ _ => hp _,(setIntegral_le_integral hj
    (Eventually.of_forall hp)).trans_eq ?_⟩
  unfold charged
  rw [integral_sub ht (hi.const_mul _),integral_const_mul,he,mul_zero,sub_zero]
  unfold XU.density
  rw [integral_div,(HI.height_tv hf.M_eq.1 hf hg).2]

theorem at_shell {f g : Space (m+2) → ℝ} {u d₀ : ℝ} {A : Set (Space (m+2))}
    (hf : Law s f) (hg : Law s g) (x : Space (m+2))
    (hp : 0<T s y+2*u+u*d₀*β)
    (he : HI.slice g (M f) y = shell A ((u*d₀) • x) (T s y+2*u+u*d₀*β)) :
    let U := trial s u d₀ f β x y
    charged f g (u*d₀) c y = (Real.exp (-y)*(T s y+2*u+u*d₀*β)^(m+2)) *
      ((delta U A-c*(volume.real U-volume.real A))/(u*d₀)) := by
  intro U
  have hm := hf.M_eq.1
  rw [charged,XU.density,HI.gap_slice hm hf hg,ZZ.signedLoss,
    show HI.slice f (M f) y=level f y from rfl,he,←shell_trial f x hp,
    delta_shell _ _ _ hp,shell_vol _ _ hp.le,shell_vol _ _ hp.le]
  unfold U
  rw [mul_left_comm _ (M f),mul_div_mul_left _ _ hm.ne']
  ring

end Planar.YM
