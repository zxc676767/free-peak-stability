import Z9Result
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace Planar.Z9
open Z9S Z8L ND Dimension
set_option maxHeartbeats 1400000
variable {D P Q : Measure ℝ} {p q h k X : ℝ → ℝ} {a b m w t x y : ℝ}

open Z8C JI Z7D
variable {n : ℕ} {f : Space n → ℝ}
theorem same_input (hn : 0 < n) (hf : Law 0 f) :
    Raw f ∧ varentropy f = BL.variance f ∧ rawKol f = QC.kol f := by
  have hc := centered_shannon hf hn (by simp)
  have he : varentropy f = BL.variance f := by
    rw [varentropy,BL.variance]
    exact integral_congr_ae (hc.pow_const 2)
  refine ⟨⟨hf.nonneg,hf.mass,hf.shape.2.1 rfl⟩,he,?_⟩
  rw [rawKol,he,QC.kol]
  congr 1
  funext t
  have ht : (sampling f).real
      {x | (-Real.log (f x)-shannon f)/Real.sqrt (BL.variance f) ≤ t} =
      QC.cdf f t := by
    rw [QC.cdf,Measure.real,Measure.real]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hc] with x hx
    change ((-Real.log (f x)-shannon f)/Real.sqrt (BL.variance f) ≤ t) =
      ((information f x-BL.mean f)/Real.sqrt (BL.variance f) ≤ t)
    rw [hx]
  rw [ht]

def rawOK (C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, Raw f → 0 < varentropy f →
    rawKol f ≤ C*(1/Real.sqrt n+(1-varentropy f/n))

theorem raw_least : IsLeast {C | rawOK C} best := by
  constructor
  · intro n hn f hf hv
    exact (raw_strict hn hf hv).le
  intro c hc
  apply least.2
  intro n hn f hf hv
  obtain ⟨hr,he,hk⟩ := same_input hn hf
  have hu := hc n hn f hr (he.symm ▸ hv)
  rw [he,hk] at hu
  exact hu

theorem raw_gap (hn : 0 < n) (hf : Raw f) (hv : Real.sqrt n < varentropy f) :
    rawKol f ≤ 0.53*(1/Real.sqrt n+(1-varentropy f/n)) := by
  obtain ⟨u,hu,he,hk,_⟩ := raw_transfer hn hf
  rw [hk,he]
  rw [he] at hv
  exact gap n hn u hu hv

open JA

/- The unregularized statements use the original densities throughout. -/
def rawRatios (n : ℕ) : Set ℝ :=
  {x | ∃ f : Space n → ℝ, Raw f ∧ 0 < varentropy f ∧ x = rawRatio f}

theorem raw_ratios_eq (hn : 0 < n) : rawRatios n = ratios n := by
  ext x
  constructor
  · rintro ⟨u,hu,hv,rfl⟩
    obtain ⟨p,hp,he,_,hr,_⟩ := raw_transfer hn hu
    exact ⟨p,hp,he ▸ hv,hr⟩
  rintro ⟨u,hu,hv,rfl⟩
  obtain ⟨hr,he,hk⟩ := same_input hn hu
  refine ⟨u,hr,he.symm ▸ hv,?_⟩
  rw [rawRatio,he,hk]
  rfl

theorem raw_dimensional :
    Tendsto (fun n => sSup (rawRatios n)) atTop (𝓝 best) := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := optimum
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [raw_ratios_eq hn]

/-- Lower quantile of standardized information for the original density. -/
def rawQuantile (f : Space n → ℝ) (u : ℝ) : ℝ :=
  sInf {x | u ≤ rawCdf f x}

theorem raw_quantile_eq {p : Space n → ℝ} (hp : Law 0 p)
    (hc : rawCdf f = QC.cdf p) (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    rawQuantile f u = quantile (Z8A.law p) u := by
  have he : {x | u ≤ rawCdf f x} = Ici (quantile (Z8A.law p) u) := by
    ext x
    rw [Set.mem_setOf_eq, mem_Ici, Z8A.qle hp hu, hc]
  rw [rawQuantile, he, csInf_Ici]

/-- Cancel the profile scale to give the formula for the
standardized quantile of the truncated exponential. -/
theorem extremal_formula (ha : 0 < a) (u : ℝ) :
    extremal a u =
      (max (a + Real.log u) 0 - (a-1+Real.exp (-a))) /
      Real.sqrt (1-2*a*Real.exp (-a)-Real.exp (-a)^2) := by
  have he : cap a u = max (a + Real.log u) 0 / a := by
    rw [cap,add_comm (Real.log u)]
    rcases le_total (a + Real.log u) 0 with h|h
    · rw [max_eq_right h,zero_div,max_eq_right (div_nonpos_of_nonpos_of_nonneg h ha.le)]
    rw [max_eq_left h,max_eq_left (div_nonneg h ha.le)]
  rw [extremal,edge,he,Z8C.M,V,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq ha.le]
  rw [div_div_div_cancel_right₀ ha.ne',one_div,inv_mul_eq_div,div_div_div_cancel_right₀ ha.ne']
  ring

variable {N : ℕ → ℕ} {g : ∀ j, Space (N j) → ℝ}

def rawStrong (g : ∀ j, Space (N j) → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun j => ∫ u, (rawQuantile (g j) u - extremal a u)^2 ∂unitM)
    atTop (𝓝 0)

theorem raw_strong_iff (ha : 0 < a) (hn : ∀ j, 0 < N j)
    (hf : ∀ j, Raw (g j)) (hv : ∀ j, 0 < varentropy (g j)) :
    rawWeak g a ↔ rawStrong g a := by
  choose p hp he _hd _hr hc using fun j => raw_transfer (hn j) (hf j)
  have h₁ : ∀ j, 0 < BL.variance (p j) := fun j => (he j) ▸ hv j
  have hw : rawWeak g a ↔ Weak p a := by simp only [rawWeak,Weak,hc]
  have hi (j : ℕ) : (∫ u, (rawQuantile (g j) u - extremal a u)^2 ∂unitM) =
      ∫ u, discrepancy (p j) a u ∂unitM := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    dsimp only [discrepancy]
    rw [raw_quantile_eq (hp j) (hc j) u hu]
  rw [hw, weak_iff_strong hn hp h₁ ha]
  simp only [rawStrong,Strong,hi]

theorem raw_classification_full (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hn : ∀ j, 0 < N j) (hf : ∀ j, Raw (g j)) (hv : ∀ j, 0 < varentropy (g j)) :
    Tendsto (fun j => rawRatio (g j)) atTop (𝓝 best) ↔
      Tendsto N atTop atTop ∧ rawWeak g a ∧ rawStrong g a ∧
      Tendsto (fun j => varentropy (g j)) atTop (𝓝 0) := by
  rw [raw_iff ha hm hn hf hv]
  refine ⟨fun ⟨hN,hw⟩ => ⟨hN,hw,(raw_strong_iff ha hn hf hv).mp hw,?_⟩,
    fun h => ⟨h.1,h.2.1⟩⟩
  choose p hp he _hd _hr hc using fun j => raw_transfer (hn j) (hf j)
  have h₁ : ∀ j, 0 < BL.variance (p j) := fun j => (he j) ▸ hv j
  have hw' : Weak p a := by simpa only [rawWeak,Weak,hc] using hw
  simp only [he]
  exact hw'.small hp h₁ ha

end Planar.Z9
#print axioms Planar.Z9.raw_least
#print axioms Planar.Z9.raw_gap
#print axioms Planar.Z9.raw_ratios_eq
#print axioms Planar.Z9.raw_dimensional
#print axioms Planar.Z9.raw_quantile_eq
#print axioms Planar.Z9.extremal_formula
#print axioms Planar.Z9.raw_strong_iff
#print axioms Planar.Z9.raw_classification_full
