import Z9Close
import Z8KRaw
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace Planar.Z9
open Z9S Z8L ND Dimension
set_option maxHeartbeats 1400000
variable {D P Q : Measure ℝ} {p q h k X : ℝ → ℝ} {a b m w t x y : ℝ}

open JA
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1
variable {Y W r : ℝ → ℝ} {S : Set ℝ}

open Z8C JI Z7D
variable {n : ℕ} {f : Space n → ℝ}
variable {N : ℕ → ℕ} {g : ∀ j, Space (N j) → ℝ}

/-- The sharp coefficient is a least element of the admissible set. -/
theorem optimum :
    ∃ a : ℝ, a ∈ Ioo 0 (1/4) ∧ Z8B.test a = TG.K ∧
    IsMaxOn Z8B.score (Ioi 0) a ∧ best = Z8B.score a ∧
    best ∈ Ioo 0.53039086412 0.53039086413 ∧
    (∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, Law 0 f →
      0 < BL.variance f → ratio f < best) ∧
    Tendsto (fun n => sSup (ratios n)) atTop (𝓝 best) :=
  pair_data.stein.optimal

theorem least : IsLeast {c | Acceptable c} best := by
  refine ⟨best_admissible,?_⟩
  intro c hc
  obtain ⟨a,ha,_,_,he,_⟩ := optimum
  rw [he]
  by_contra! h
  obtain ⟨p,H⟩ := exists_limit ha.1
  obtain ⟨n, hn, hp, hv, hu⟩ := (H.exceeds ha.1 h).exists
  exact not_le.mpr hu (hc n hn _ hp hv)

theorem strict (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f) :
    QC.kol f < best * cost f := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := optimum
  exact (div_lt_iff₀ (cost_pos hn hf)).mp (h n hn f hf hv)

theorem raw_strict (hn : 0 < n) (hf : Raw f) (hv : 0 < varentropy f) :
    rawKol f < best * (1/Real.sqrt n+(1-varentropy f/n)) := by
  obtain ⟨u,hu,he,hk,_⟩ := raw_transfer hn hf
  rw [hk,he]
  rw [he] at hv
  exact strict hn hu hv

theorem classification (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j)) (hv : ∀ j, 0 < BL.variance (g j)) :
    Tendsto (fun j => ratio (g j)) atTop (𝓝 best) ↔
      Tendsto N atTop atTop ∧ Weak g a ∧ Strong g a ∧
      Tendsto (fun j => BL.variance (g j)) atTop (𝓝 0) := by
  rw [(gap.global ha hm).1,gap.classification hn hf hv ha hm]
  exact ⟨fun ⟨hN,hw⟩ => ⟨hN,hw,hw.strong hn hf hv ha,hw.small hf hv ha⟩,
    fun ⟨hN,hw,_⟩ => ⟨hN,hw⟩⟩

theorem raw_iff (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hn : ∀ j, 0 < N j) (hf : ∀ j, Raw (g j)) (hv : ∀ j, 0 < varentropy (g j)) :
    Tendsto (fun j => rawRatio (g j)) atTop (𝓝 best) ↔
      Tendsto N atTop atTop ∧ rawWeak g a := by
  choose p hp he _hd hr hc using fun j => raw_transfer (hn j) (hf j)
  have h₁ : ∀ j, 0 < BL.variance (p j) := fun j => (he j) ▸ hv j
  simp only [hr,rawWeak,hc,(gap.global ha hm).1]
  exact gap.classification hn hp h₁ ha hm

theorem realization :
    ∃ p : ∀ n, Space n → ℝ, (∀ n, 0 < n → Law 0 (p n)) ∧
    Tendsto (fun n => BL.variance (p n)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, 0 < BL.variance (p n)) ∧
    Tendsto (fun n => ratio (p n)) atTop (𝓝 best) := by
  obtain ⟨a,ha,_,hm,he,_⟩ := optimum
  obtain ⟨p,H,h₁,h₂,h₃⟩ := sharp_sequence ha.1 hm
  rw [he]
  exact ⟨p,H.law,h₁,h₂,h₃⟩
end Planar.Z9

#print axioms Planar.Z9.optimum
#print axioms Planar.Z9.least
#print axioms Planar.Z9.raw_strict
#print axioms Planar.Z9.classification
#print axioms Planar.Z9.raw_iff
#print axioms Planar.Z9.realization
