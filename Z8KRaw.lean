import Z8KVerified
import Z7DVersion
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension JA
set_option maxHeartbeats 1200000
variable {n : ℕ} {f : Space n → ℝ} {a t C : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1
variable {X B : ℝ → ℝ} {u v p m b : ℝ}

open JI Z7D
variable {N : ℕ → ℕ} {g : ∀ j, Space (N j) → ℝ}

def Raw (f : Space n → ℝ) : Prop := (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1 ∧
  ConcaveOn ℝ (positive f) (fun x => Real.log (f x))
def rawCdf (f : Space n → ℝ) (t : ℝ) := (sampling f).real
    {x | (-Real.log (f x) - shannon f) / Real.sqrt (varentropy f) ≤ t}
def rawRatio (f : Space n → ℝ) :=
  rawKol f / (1/Real.sqrt n + (1-varentropy f/n))
def rawWeak (g : ∀ j, Space (N j) → ℝ) (a : ℝ) : Prop :=
  ∀ x ≠ edge a, Tendsto (fun i => rawCdf (g i) x) atTop
    (𝓝 (unitM.real {u | extremal a u ≤ x}))

theorem raw_transfer (hn : 0 < n) (h : Raw f) :
    ∃ g : Space n → ℝ, Law 0 g ∧ varentropy f = BL.variance g ∧
      rawKol f = QC.kol g ∧ rawRatio f = ratio g ∧ rawCdf f = QC.cdf g := by
  obtain ⟨hf,hm,hs⟩ := h
  obtain ⟨g,hg,he⟩ := usc_version hf hm hs
  have hp : sampling f = sampling g :=
    withDensity_congr_ae (he.symm.mono fun _ hx => congrArg ENNReal.ofReal hx)
  have hh : shannon f = shannon g := by
    unfold shannon
    congr 1
    exact integral_congr_ae (he.symm.mono fun _ hx => by dsimp; rw [hx])
  have ha : 0 < 1+(n:ℝ)*0 := by simp
  have hc : (fun x => -Real.log (f x)-shannon f) =ᵐ[sampling g]
      (fun x => information g x-BL.mean g) := by
    refine EventuallyEq.trans ?_ (centered_shannon hg hn ha)
    rw [EventuallyEq,sampling,ae_withDensity_iff hg.usc.measurable.ennreal_ofReal]
    filter_upwards [he] with x hx _
    rw [hx,hh]
  have he' : varentropy f = BL.variance g := by
    rw [varentropy,hp,BL.variance]
    exact integral_congr_ae (hc.pow_const 2)
  have hh₀ : rawCdf f = QC.cdf g := by
    funext t
    rw [rawCdf,hp,he']
    have he'' : (sampling g).real
        {x | (-Real.log (f x)-shannon f)/Real.sqrt (BL.variance g) ≤ t} =
        QC.cdf g t := by
      rw [QC.cdf,Measure.real,Measure.real]
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [hc] with x hx
      change ((-Real.log (f x)-shannon f)/Real.sqrt (BL.variance g) ≤ t) =
        ((information g x-BL.mean g)/Real.sqrt (BL.variance g) ≤ t)
      rw [hx]
    exact he''

  have hd : rawKol f = QC.kol g := by
    change (⨆ t, |rawCdf f t - QC.Phi t|) = _
    rw [hh₀]
    rfl
  exact ⟨g,hg,he',hd,by rw [rawRatio,hd,he'];rfl,hh₀⟩

theorem raw_verified_strict (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hn : 0 < n) (hf : Raw f) (hv : 0 < varentropy f)
    (hl : varentropy f ≤ Real.sqrt n ∨ varentropy f/n ≤ 25/36) :
    rawRatio f < Z8B.score a := by
  obtain ⟨g,hg,he,_,hr,_⟩ := raw_transfer hn hf
  rw [hr]
  rw [he] at hv hl
  exact covered_strict checked_boxes ha hm hn hg hv hl

theorem raw_classification (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hn : ∀ j, 0 < N j) (hf : ∀ j, Raw (g j))
    (hv : ∀ j, 0 < varentropy (g j))
    (h : (∀ᶠ j in atTop, varentropy (g j) ≤ Real.sqrt (N j) ∨
      varentropy (g j)/N j ≤ 25/36) ∨ SteinData) :
    Tendsto (fun j => rawRatio (g j)) atTop (𝓝 (Z8B.score a)) ↔
      Tendsto N atTop atTop ∧ rawWeak g a ∧
      Tendsto (fun j => varentropy (g j)) atTop (𝓝 0) := by
  choose p hp he _hd hr hc using fun j => raw_transfer (hn j) (hf j)
  have h₁ : ∀ j, 0 < BL.variance (p j) := fun j => (he j) ▸ hv j
  simp only [hr, he, rawWeak, hc]
  change Tendsto (fun j => ratio (p j)) atTop _ ↔ _ ∧ Weak p a ∧ _
  have eq : Tendsto (fun j => ratio (p j)) atTop (𝓝 (Z8B.score a)) ↔
      Tendsto N atTop atTop ∧ Weak p a := by
    rcases h with h|h
    · apply covered_criterion checked_boxes ha hm hn hp h₁
      filter_upwards [h] with j hj
      rw [he j] at hj
      exact hj
    exact h.gap.classification hn hp h₁ ha hm
  rw [eq]
  exact ⟨fun ⟨hN,hw⟩ => ⟨hN,hw,hw.small hp h₁ ha⟩, fun h => ⟨h.1,h.2.1⟩⟩

end Planar.Z8C
