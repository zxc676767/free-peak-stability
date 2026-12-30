import Z8LSlopes
noncomputable section
open MeasureTheory Filter Set
namespace Planar.Z8L
open QC Z8E
set_option maxHeartbeats 900000

variable {x y t r k d m a b w : ℝ} {n : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L U : Ω → ℝ}

/-- Unnormalized coupling of the two Jordan parts. The common
threshold and the signs of the first moments are enough. -/
structure Ordered (μ : Measure Ω) (L U : Ω → ℝ) (d : ℝ) : Prop where
  lo : Integrable L μ
  hi : Integrable U μ
  lower : (∫ z, L z ∂μ) ≤ 0
  upper : 0 ≤ (∫ z, U z ∂μ)
  gap : (∫ z, U z ∂μ) - (∫ z, L z ∂μ) = d
  cut : ∃ r, ∀ᵐ z ∂μ, L z ≤ r ∧ r ≤ U z

def directed (μ : Measure Ω) (L U : Ω → ℝ) (t : ℝ) :=
  (∫ z, kernel t (U z) ∂μ) - (∫ z, kernel t (L z) ∂μ)

theorem Ordered.reflect (h : Ordered μ L U d) :
    Ordered μ (fun z => -U z) (fun z => -L z) d := by
  refine ⟨h.hi.neg,h.lo.neg,?_,?_,?_,?_⟩
  · rw [integral_neg]
    exact neg_nonpos.mpr h.upper
  · rw [integral_neg]
    exact neg_nonneg.mpr h.lower
  · rw [integral_neg,integral_neg]
    linarith only [h.gap]
  obtain ⟨r,hr⟩ := h.cut
  exact ⟨-r,hr.mono (fun _ he => ⟨neg_le_neg he.2,neg_le_neg he.1⟩)⟩

variable [IsFiniteMeasure μ]

theorem Ordered.integrate (h : Ordered μ L U d) (hb : ∀ r, PairBound t r k) :
    directed μ L U t ≤ d*k := by
  obtain ⟨r,hr⟩ := h.cut
  obtain ⟨A,B,ha,hb,he⟩ := hb r
  have i₁ := kernel_integrable h.hi t
  have i₂ := kernel_integrable h.lo t
  have i₃ : Integrable (fun z => U z-L z) μ := h.hi.sub h.lo
  have i₄ : Integrable (fun z => k*(U z-L z)+A*L z) μ :=
    (i₃.const_mul k).add (h.lo.const_mul A)
  have hp := integral_mono_ae (i₁.sub i₂) (i₄.sub (h.hi.const_mul B))
    (hr.mono (fun z hz => he (L z) (U z) hz.1 hz.2))
  simp only [Pi.sub_apply] at hp
  rw [integral_sub i₁ i₂,integral_sub i₄ (h.hi.const_mul B),
    integral_add (i₃.const_mul k) (h.lo.const_mul A),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub h.hi h.lo,h.gap] at hp
  unfold directed
  linarith only [hp,mul_nonpos_of_nonneg_of_nonpos ha h.lower,mul_nonneg hb h.upper]

theorem Ordered.covariance (h : Ordered μ L U d) (t : ℝ) :
    Covariance d t (directed μ L U t) := by
  refine ⟨fun ht => h.integrate (sec_bound ht),?_,?_,
    fun ht _ hk hl => h.integrate (line_bound ht hk hl)⟩
  · rintro rfl
    have he := h.integrate (peak_bound 0)
    rw [leftD,first,JH.Phi_zero,neg_zero] at he
    linarith only [he]
  intro _
  have he := h.integrate (peak_bound t)
  rw [leftD,first,←Phi_minus] at he
  exact he

theorem Ordered.reflected_covariance (h : Ordered μ L U d) (t : ℝ) :
    Covariance d t (directed μ (fun z => -U z) (fun z => -L z) t) :=
  h.reflect.covariance t

end Planar.Z8L