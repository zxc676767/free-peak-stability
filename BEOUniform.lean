import BEOStable
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEO
open Dimension NP NJ OP OQ
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}

/-- Only the comparison sequence V needs a common integrable envelope.
The sequence U itself may have unbounded spikes. -/
structure Close (U V : ℕ → Dir n → ℝ) : Prop where
  int : ∀ j, Integrable (U j) (σ n)
  bound : Bounded V
  error : Tendsto (fun j => ∫ ω, |U j ω-V j ω| ∂σ n) atTop (𝓝 0)

theorem refl (h : Bounded V) : Close V V :=
  ⟨h.int,h,by simp⟩

theorem Close.mass (h : Close U V) :
    ∃ D>0, ∀ᶠ j in atTop, (∫ ω, |U j ω| ∂σ n) ≤ D := by
  obtain ⟨D,hD,hv⟩ := h.bound.dom
  refine ⟨|(∫ ω, D ω ∂σ n)|+1,by positivity,?_⟩
  filter_upwards [h.error.eventually_lt_const one_pos] with j hj
  have hi : Integrable (fun ω => |U j ω-V j ω|) (σ n) := ((h.int j).sub (h.bound.int j)).abs
  have ht := add_le_add (le_abs_self (∫ ω, D ω ∂σ n)) hj.le
  rw [← integral_add hD hi] at ht
  refine (integral_mono_ae (h.int j).abs (hD.add hi) ?_).trans ht
  filter_upwards [hv] with ω hω
  change |U j ω| ≤ D ω+|U j ω-V j ω|
  have hh := abs_add_le (V j ω) (U j ω-V j ω)
  rw [add_sub_cancel] at hh
  exact hh.trans (add_le_add (hω j) le_rfl)

theorem Flow.compare [Nontrivial (Space n)] (h : Flow K S C M)
    (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hf : Close U V) (hz : ∀ᶠ j in atTop, ‖Z j‖ ≤ R) :
    Tendsto (fun j => fit s c (S j) (U j) (M j) (Z j).1 (Z j).2-
      fit s c K (V j) C (Z j).1 (Z j).2) atTop (𝓝 0) := by
  obtain ⟨H,_,hw⟩ := OR.bound_power h.body h.sets h.near (Eventually.of_forall h.origin)
  have h₀ := (hf.error.const_mul H).mul_const (cap n s c)
  rw [mul_zero,zero_mul] at h₀
  have h₁ : Tendsto (fun j => fit s c (S j) (U j) (M j) (Z j).1 (Z j).2-
      fit s c (S j) (V j) (M j) (Z j).1 (Z j).2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (hw.mono fun j hj =>
      fit_lip hn hs hc (h.sets j) (h.origin j) (hf.int j) (hf.bound.int j) (h.masks j)
        hj _ _) h₀
  simpa only [sub_add_sub_cancel,zero_add] using h₁.add (h.stable hn hs hc hf.bound hz)

theorem Flow.uniform [Nontrivial (Space n)] (h : Flow K S C M)
    (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hf : Close U V) (hR : 0≤R) {e : ℝ} (he : 0<e) :
    ∀ᶠ j in atTop, ∀ z : ℝ × Space n, ‖z‖≤R →
      |fit s c (S j) (U j) (M j) z.1 z.2-fit s c K (V j) C z.1 z.2| < e := by
  let Q := fun j (z : ℝ × Space n) =>
    |fit s c (S j) (U j) (M j) z.1 z.2-fit s c K (V j) C z.1 z.2| < e
  have hw (j) : ∃ z : ℝ × Space n, ‖z‖≤R ∧ (Q j z → ∀ w, ‖w‖≤R → Q j w) := by
    by_cases H : ∀ w, ‖w‖≤R → Q j w
    · exact ⟨0,by simpa using hR,fun _ => H⟩
    push_neg at H
    obtain ⟨z,hz,hz'⟩ := H
    exact ⟨z,hz,fun hh => False.elim (hz' hh)⟩
  choose Z hZ hz using hw
  have hh := (h.compare hn hs hc hf (Eventually.of_forall hZ)).abs
  rw [abs_zero] at hh
  exact (hh.eventually_lt_const he).mono fun j hj => hz j hj

end Planar.BEO
