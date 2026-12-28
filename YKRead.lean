import YKScalar
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YK
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β k₀ δ ε M : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F G : Dir n → ℝ} {ω : Dir n} {p : Dual n}

/-- First variation of radial volume relative to the common reference family. -/
def Reads (K : Set (Space n)) (A H : ℕ → Set (Space n)) (d : ℕ → ℝ)
    (F : Dir n → ℝ) : Prop :=
  Tendsto (fun j => ∫ ω, errorAt (A j) (H j) K (d j) F ω ∂σ n) atTop (𝓝 0)

theorem Reads.limit (h : Reads K S H d F) :
    Tendsto (fun j => ∫ ω, |(power (S j) ω-power (H j) ω)/d j-
      (n:ℝ)*power K ω*F ω| ∂σ n) atTop (𝓝 0) := h

theorem read_int (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (ha : PR.Solid A) (hz : 0∈interior A) (hb : PR.Solid B) (hw : 0∈interior B)
    (δ : ℝ) (hf : MemLp F 2 (σ n)) : Integrable (errorAt A B K δ F) (σ n) := by
  have ht := ((power_mass hn ha hz).1.sub (power_mass hn hb hw).1).div_const δ
  change Integrable (fun ω => |(power A ω-power B ω)/δ-(n:ℝ)*power K ω*F ω|) (σ n)
  simpa only [mul_assoc] using (ht.sub ((QC.rate_int hk hi hf).const_mul (n:ℝ))).abs

variable {V W : ℕ → Set (Space n)} {U : Dir n → ℝ}

theorem step (h₁ : Reads K S H d F) (h₂ : Reads K J H d G)
    (h₃ : ∀ᶠ j in atTop, Integrable (errorAt (S j) (H j) K (d j) F) (σ n) ∧
      Integrable (errorAt (J j) (H j) K (d j) G) (σ n))
    (h₄ : ∀ᶠ j in atTop, ∀ ω, errorAt (V j) (W j) K (d j) U ω ≤
      errorAt (S j) (H j) K (d j) F ω+errorAt (J j) (H j) K (d j) G ω) :
    Reads K V W d U := by
  unfold Reads at *
  have ht := h₁.add h₂
  rw [zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ ht
  filter_upwards [h₃,h₄] with j hj hj'
  rw [←integral_add hj.1 hj.2]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (hj.1.add hj.2) (Eventually.of_forall hj')

theorem reduce (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hh : ∀ j, PR.Solid (H j)) (hj : ∀ j, PR.Solid (J j))
    (hS : Near K S) (hH : Near K H) (hJ : Near K J) (hd : ∀ j, 0<d j)
    (hf : MemLp F 2 (σ n)) (hg : MemLp G 2 (σ n))
    (h₁ : Reads K S H d F) (h₂ : Reads K J H d G) :
    Reads K S J d (F-G) ∧ Reads K (fun j => S j ∩ J j) H d (F⊓G) := by
  obtain ⟨_,_,hs'⟩ := PC.inner hk hi hs hS
  obtain ⟨_,_,hh'⟩ := PC.inner hk hi hh hH
  obtain ⟨_,_,hj'⟩ := PC.inner hk hi hj hJ
  have ht : ∀ᶠ i in atTop, Integrable (errorAt (S i) (H i) K (d i) F) (σ n) ∧
      Integrable (errorAt (J i) (H i) K (d i) G) (σ n) := by
    filter_upwards [hs',hh',hj'] with i h₃ h₄ h₅
    exact ⟨read_int hn hk hi (hs i) h₃.1 (hh i) h₄.1 _ hf,
      read_int hn hk hi (hj i) h₅.1 (hh i) h₄.1 _ hg⟩
  constructor
  · refine step h₁ h₂ ht ?_
    filter_upwards [hs',hj'] with i h₃ h₄
    exact fun ω => (three (hs i) h₃.1 (hj i) h₄.1 hk hi (hd i) (H i) F G ω).1
  refine step h₁ h₂ ht ?_
  filter_upwards [hs',hj'] with i h₃ h₄
  exact fun ω => (three (hs i) h₃.1 (hj i) h₄.1 hk hi (hd i) (H i) F G ω).2.1

end Planar.YK
