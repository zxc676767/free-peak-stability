import ODTest
import ODSolid
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

variable {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}


def Samples (A : ℕ → ℝ → ℝ) (B : ℝ → ℝ) :=
  ∀ k : ℕ → ℕ, StrictMono k → ∀ (Y : ℕ → ℝ) (y : ℝ), 0<y → Tendsto Y atTop (𝓝 y) →
    Tendsto (fun i => A (k i) (Y i)) atTop (𝓝 (B y))

theorem Samples.cont {A : ℕ → ℝ → ℝ} {B : ℝ → ℝ} (h : Samples A B) :
    ContinuousOn B (Ioi 0) := by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_continuousAt]
  intro y
  apply tendsto_iff_seq_tendsto.mpr
  intro Z hZ
  let Y := fun j => (Z j).1
  have hY (j) : 0<Y j := (Z j).2
  have ht := (continuous_subtype_val.tendsto y).comp hZ
  have hy : 0<y.1 := y.2
  have hf (j : ℕ) : ∃ᶠ i in atTop, |A i (Y j)-B (Y j)|<1/((j:ℝ)+1) := by
    have he := (h id strictMono_id _ (Y j) (hY j) tendsto_const_nhds)
    simpa only [id_eq,Real.dist_eq] using
      (Metric.tendsto_nhds.mp he (1/((j:ℝ)+1)) (by positivity)).frequently
  obtain ⟨k,hk,h₁⟩ := extraction_forall_of_frequently hf
  have hz : Tendsto (fun j => |A (k j) (Y j)-B (Y j)|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun j => (h₁ j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := (h k hk Y y.1 hy ht).sub ((tendsto_zero_iff_abs_tendsto_zero (fun j => A (k j) (Y j)-B (Y j))).mpr hz)
  change Tendsto (B ∘ Y) atTop (𝓝 (B y.1))
  simpa [Function.comp_def] using hh

theorem Samples.uniform {A : ℕ → ℝ → ℝ} {B : ℝ → ℝ} (h : Samples A B)
    {S : Set ℝ} (hs : IsCompact S) (hi : S ⊆ Ioi 0) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ j in atTop, ∀ y∈S, |A j y-B y|<ε := by
  by_contra H
  have h' : ∃ᶠ j in atTop, ∃ y∈S, ε≤|A j y-B y| := by
    by_contra hf
    rw [not_frequently] at hf
    exact H (hf.mono fun _ h₁ y hy => lt_of_not_ge fun hh => h₁ ⟨y,hy,hh⟩)
  obtain ⟨k,hk,hY⟩ := extraction_of_frequently_atTop h'
  choose Y h₁ h₂ using hY
  obtain ⟨x,hx,l,hl,ht⟩ := hs.tendsto_subseq h₁
  have hu := h (k ∘ l) (hk.comp hl) (Y ∘ l) x (hi hx) ht
  have hv := (h.cont x (hi hx)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall fun j => hi (h₁ (l j))⟩)
  have hh := (hu.sub hv).abs
  rw [sub_self,abs_zero] at hh
  obtain ⟨j,hj⟩ := (hh.eventually_lt_const he).exists
  exact not_lt.mpr (h₂ (l j)) hj

end Planar.OD
