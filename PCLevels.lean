import OXJoint
import PCUniversal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NJ OQ OX
variable {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {d l a₀ b₀ : ℕ → ℝ} {E : ℝ} {R₀ : ℕ → Trial m}
  {F : Dir (m+2) → ℝ}


def phase (s τ a : ℝ) := 1/2+τ/(T s a+2*τ)
theorem phase_in (s : ℝ) (hτ : 0<τ) (ha : 0<a) : phase s τ a∈Ioo (0:ℝ) 1 := by
  have ht := T_pos s ha
  have hh : 0<T s a+2*τ := by positivity
  unfold phase
  constructor
  · positivity
  rw [add_comm,←lt_sub_iff_add_lt,div_lt_iff₀ hh]
  linarith only [ht]

theorem sections {f : Space (m+2) → ℝ} (P : Trial m) (hτ : 0<τ)
    (hf : ∀ y≥0, level f y=T s y • OQ.mid P.A P.B + τ • ((2:ℝ) • P.B))
    (ha : 0<a) :
    sectionAt s τ a f=ON.segment P.A P.B (phase s τ a) := by
  have h := OU.layer_normalize P.G.H.left P.G.H.right
    (show (1/2:ℝ)∈Ioo 0 1 by constructor <;> norm_num)
    (T_pos s ha).le hτ (show OQ.mid P.A P.B=ON.segment P.A P.B (1/2) from rfl)
    (show (2:ℝ) • P.B=(1-(1/2:ℝ))⁻¹ • P.B by norm_num)
  rw [show τ/(1-1/2)=2*τ by ring] at h
  rw [sectionAt,hf _ ha.le]
  exact h

def window (s : ℝ) := (T s 3-T s 2)/(T s 4 + 2)^2
theorem window_pos (s : ℝ) : 0<window s :=
  div_pos (sub_pos.mpr (T_strict s (by norm_num))) (pow_pos
    (add_pos (T_pos s (by norm_num)) (by norm_num)) _)

theorem separation_bounds (s : ℝ) (hτ : 0<τ) (ht : τ<1)
    (ha : a∈Ioo (1:ℝ) 2) (hb : b∈Ioo (3:ℝ) 4) :
    window s ≤ separation s τ a b ∧ separation s τ a b ≤ T s 4/(T s 1)^2 := by
  have h₁ := T_pos s zero_lt_one
  have he := T_strict s ha.1
  have hf := T_strict s ha.2
  have hg := T_strict s hb.1
  have hh := T_strict s hb.2
  have hi := T_strict s (by norm_num : (2:ℝ)<3)
  have hA := h₁.trans he
  have hB := hA.trans (hf.trans (hi.trans hg))
  have hu : 0<T s a+2*τ := by positivity
  have hv : 0<T s b+2*τ := by positivity
  unfold OX.separation window
  constructor
  · rw [sq]
    apply div_le_div₀ (sub_nonneg.mpr (hf.trans (hi.trans hg)).le) (sub_le_sub hg.le hf.le)
      (mul_pos hu hv)
    exact mul_le_mul (by linarith) (by linarith) hv.le (by linarith)
  rw [sq]
  apply div_le_div₀ (hB.trans hh).le (by linarith only [hh,hA])
    (mul_pos h₁ h₁)
  exact mul_le_mul (by linarith) (by linarith) h₁.le hu.le

theorem uniform_parameters {W : ℕ → ℝ → ℝ}
    (h : ∀ t : ℕ → ℝ, (∀ j, t j∈Ioo (0:ℝ) 1) →
      Tendsto (fun j => W j (t j)) atTop (𝓝 u))
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {t : ℕ → ℝ} (ht : ∀ j, t j∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => W (p j) (t j)) atTop (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he (j) : ∃ v∈Ioo (0:ℝ) 1, dist (W j v) u<ε →
      ∀ w∈Ioo (0:ℝ) 1, dist (W j w) u<ε := by
    by_cases hj : ∀ w∈Ioo (0:ℝ) 1, dist (W j w) u<ε
    · exact ⟨1/2,by constructor <;> norm_num,fun _ => hj⟩
    push_neg at hj
    obtain ⟨w,hw,hh⟩ := hj
    exact ⟨w,hw,fun h => (not_lt.mpr hh h).elim⟩
  choose v hv hh using he
  filter_upwards [hp.eventually (Metric.tendsto_nhds.mp (h v hv) ε hε)] with j hj
  exact hh _ hj _ (ht _)

end Planar.PC