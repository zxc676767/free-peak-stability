import XTRigidity

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.XT
open Ref
variable {n : ℕ} {s t m B y z : ℝ} {e : ℕ → ℝ → ℝ}

theorem unique (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hB : 0≤B) {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioi 0)) (hp : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤f y)
    (h : ∀ y z : ℝ, 0<y → y<z →
      B*((T s y)⁻¹-(T s z)⁻¹) ≤ f y/w n s y + f z/w n s z) :
    (∫ y in Ioi 0, f y) = B*spread n s ↔ f =ᵐ[volume.restrict (Ioi 0)] optimum n s B := by
  refine ⟨?_,fun h₀ => (integral_congr_ae h₀).trans (opt_mass n s B)⟩
  intro he
  have hl := (rigidity (e:=fun _ => f) hn hs (Eventually.of_forall fun _ => hi)
    (Eventually.of_forall fun _ => hp)
    (fun y z hy hz _ hr => Eventually.of_forall fun _ => hr.le.trans (h y z hy hz)) hB).mp
      (by rw [←he];exact tendsto_const_nhds)
  have hz : (∫ y in Ioi 0, |f y-optimum n s B y|) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hl
  have ht := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
    (hi.sub (opt_int hn hs B)).abs).mp hz
  filter_upwards [ht] with y hy
  exact sub_eq_zero.mp (abs_eq_zero.mp hy)

theorem loss_cont (n : ℕ) (s m : ℝ) : ContinuousOn (loss n s m) (Ioi 0) := by
  intro y hy
  exact ((w_cont n s).continuousAt.mul
    (((T_continuous s).continuousAt.inv₀ (T_pos s hy).ne').sub continuousAt_const).abs).continuousWithinAt

/-- The volume-weighted median is the unique optimal scalar. -/
theorem median_optimal (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (m : ℝ) :
    spread n s ≤ (∫ y in Ioi 0, loss n s m y) ∧
    ((∫ y in Ioi 0, loss n s m y)=spread n s ↔ m=median n s) := by
  have hi := loss_int hn hs m
  have hp : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤loss n s m y :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
      mul_nonneg (w_pos n s hy).le (abs_nonneg _)
  have h : ∀ y z : ℝ, 0<y → y<z →
      1*((T s y)⁻¹-(T s z)⁻¹) ≤ loss n s m y/w n s y + loss n s m z/w n s z := by
    intro y z hy hz
    rw [loss,loss,mul_div_cancel_left₀ _ (w_pos n s hy).ne',
      mul_div_cancel_left₀ _ (w_pos n s (hy.trans hz)).ne']
    linarith only [le_abs_self ((T s y)⁻¹-m),neg_le_abs ((T s z)⁻¹-m)]
  have hb := (isLeast hn hs zero_le_one).2 ⟨loss n s m,hi,hp,h,rfl⟩
  rw [one_mul] at hb
  refine ⟨hb,?_,fun h₀ => by rw [h₀];rfl⟩
  intro he
  have he' := (unique hn hs zero_le_one hi hp h).mp (by rw [one_mul];exact he)
  have h₁ : loss n s m =ᵐ[volume.restrict (Ioi 0)] loss n s (median n s) := by
    filter_upwards [he'] with y hy
    simpa only [optimum,one_mul] using hy
  have ht := (cut_spec hs).1
  have h₂ := Measure.eqOn_open_of_ae_eq h₁ isOpen_Ioi (loss_cont _ _ _) (loss_cont _ _ _) ht
  have h₃ : (T s (cut n s))⁻¹-m=0 := by
    have h₄ := mul_left_cancel₀ (w_pos n s ht).ne' h₂
    simpa only [median,sub_self,abs_zero,abs_eq_zero] using h₄
  exact (sub_eq_zero.mp h₃).symm

end Planar.XT
