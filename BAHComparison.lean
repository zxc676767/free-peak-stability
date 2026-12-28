import BAHClip
import BAHResidue

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAH
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v y B C t : ℝ} {f g : Space n → ℝ}
  {F G : ℕ → Space n → ℝ} {τ : ℕ → ℝ} {L : ℝ → ℝ} {j : ℕ}

variable {A : ℝ}

/-- A moving positive error is allowed, in addition to a single envelope. -/
theorem full_height {R : ℕ → ℝ → ℝ} {E : ℝ → ℝ}
    (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s)) (ht : ClockBound s u v F τ B)
    (hg : ∀ᶠ j in atTop, Fit s (F j) (G j) (τ j))
    (hp : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun j => term s F G j y) atTop (𝓝 (L y)))
    (he : IntegrableOn E (Ioi 0)) (he' : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0<E y)
    (hr : ∀ᶠ j in atTop, IntegrableOn (R j) (Ioi 0) ∧ ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),
      0≤R j y ∧ term s F G j y ≤ E y+R j y)
    (hz : Tendsto (fun j => ∫ y in Ioi 0, R j y) atTop (𝓝 0)) :
    IntegrableOn L (Ioi 0) ∧
    Tendsto (fun j => BL.tv (F j) (G j)/rate s F j) atTop (𝓝 ((∫ y in Ioi 0, L y)/2)) := by
  have hu : ∀ᶠ j in atTop, IntegrableOn (term s F G j) (Ioi 0) ∧
      ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤term s F G j y := by
    filter_upwards [hf.eventually (near_data n s),hg] with j hj hk
    exact ⟨((HI.height_tv hj.1.M_eq.1 hj.1 hk.1).1.div_const _).integrableOn,
      Eventually.of_forall fun _ => div_nonneg (HI.gap_nn ..) (Real.sqrt_nonneg _)⟩
  obtain ⟨hi,hp'⟩ := moving_limit he he' hu hp hr hz
  have hv := (hp'.add (cap_limit hn hs h hf ht hg)).div_const 2
  rw [add_zero] at hv
  refine ⟨hi,hv.congr' ?_⟩
  filter_upwards [hf.eventually (near_data n s),hg] with j hj hk
  obtain ⟨hi',heq⟩ := HI.height_tv hj.1.M_eq.1 hj.1 hk.1
  have h₀ := integral_add_compl (measurableSet_Ioi (a:=(0:ℝ))) hi'
  rw [compl_Ioi,heq] at h₀
  simp only [term,integral_div,←add_div,h₀]
  ring

def Dominated (s u v : ℝ) (F G : ℕ → Space n → ℝ) (τ : ℕ → ℝ) (C A : ℝ) :=
  ∀ᶠ j in atTop, ∀ y, 0<y → y ≠ -τ j →
    term s F G j y ≤ envelope n s C y + A*residue s u v F j y

/-- All-height comparison for actual, possibly nonpolyhedral inputs. -/
theorem comparison (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s)) (ht : ClockBound s u v F τ B)
    (hg : ∀ᶠ j in atTop, Fit s (F j) (G j) (τ j))
    (hp : ∀ y, 0<y → Tendsto (fun j => term s F G j y) atTop (𝓝 (L y)))
    (hd : Dominated s u v F G τ C A) (hC : 0<C) (hA : 0≤A) :
    IntegrableOn L (Ioi 0) ∧
    Tendsto (fun j => BL.tv (F j) (G j)/rate s F j) atTop (𝓝 ((∫ y in Ioi 0, L y)/2)) := by
  obtain ⟨hr,hz⟩ := residue_limit hn hs h hf
  refine full_height (R:=fun j y => A*residue s u v F j y) hn hs h hf ht hg
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => hp y hy) (envelope_int hs C) ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hp' := T_pos s (show 0<y from hy)
    unfold envelope
    positivity
  · filter_upwards [hr,hd] with j h₁ h₂
    refine ⟨h₁.const_mul _,?_⟩
    have hn' : ∀ᵐ y : ℝ, y≠ -τ j := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hn'] with y hy hne
    exact ⟨mul_nonneg hA (residue_nn ..),h₂ y hy hne⟩
  simpa only [integral_const_mul,mul_zero] using hz.const_mul A

theorem upper (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s)) (ht : ClockBound s u v F τ B)
    (hg : ∀ᶠ j in atTop, Fit s (F j) (G j) (τ j))
    (hp : ∀ y, 0<y → Tendsto (fun j => term s F G j y) atTop (𝓝 (L y)))
    (hd : Dominated s u v F G τ C A) (hC : 0<C) (hA : 0≤A) {c : ℝ}
    (hc : (∫ y in Ioi 0, L y)/2<c) :
    ∀ᶠ j in atTop, FP.dist s (F j)/rate s F j<c := by
  have hl := (comparison hn hs h hf ht hg hp hd hC hA).2
  filter_upwards [hg,hl.eventually_lt_const hc] with j hj hj'
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (FP.upper hj.1 hj.2.1)
    (Real.sqrt_nonneg _)) hj'

end Planar.BAH