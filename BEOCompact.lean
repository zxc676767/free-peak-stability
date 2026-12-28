import BEOUniform
import BEOAttain
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEO
open Dimension NP NJ OP OQ
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}

variable [Nontrivial (Space n)]

theorem Flow.barrier (h : Flow K S C M) (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (L : ℝ) :
    ∃ R>0, ∀ᶠ j in atTop, ∀ z : ℝ × Space n,
      fit s c (S j) 0 (M j) z.1 z.2 ≤ L → ‖z‖ < R := by
  obtain ⟨R,hR,hR'⟩ := zero_ball hn hs hc h.body h.center h.mask (L+1)
  have hf : Close (fun _ => (0:Dir n → ℝ)) (fun _ => 0) :=
    refl (fixed (integrable_zero ..))
  refine ⟨R,hR,?_⟩
  filter_upwards [h.uniform hn hs hc hf hR.le one_pos] with j hj
  intro z hz
  by_contra! ht
  let r := R/‖z‖
  have hp := hR.trans_le ht
  have hr : 0<r := div_pos hR hp
  have hl : r≤1 := (div_le_one hp).mpr ht
  have hm : ‖r • z‖=R := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact div_mul_cancel₀ _ hp.ne'
  have h₁ := (abs_le.mp (hj (r • z) hm.le).le).1
  rw [zero_hom _ _ _ _ _ hr.le] at h₁
  have h₂ := (mul_le_of_le_one_left (fit_nonneg hn hs hc (S j) 0 (M j) z.1 z.2) hl).trans hz
  exact not_lt_of_ge hm.ge (hR' (r • z) (by linarith only [h₁,h₂]))

theorem Flow.compact (h : Flow K S C M) (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hf : Close U V) :
    ∃ R>0, ∀ᶠ j in atTop, ∀ z : ℝ × Space n,
      fit s c (S j) (U j) (M j) z.1 z.2 ≤ fit s c (S j) (U j) (M j) 0 0 → ‖z‖ < R := by
  obtain ⟨D,_,hd⟩ := hf.mass
  obtain ⟨H,hH,hw⟩ := OR.bound_power h.body h.sets h.near (Eventually.of_forall h.origin)
  obtain ⟨R,hR,hb⟩ := h.barrier hn hs hc (2*(H*D*cap n s c))
  refine ⟨R,hR,?_⟩
  filter_upwards [hd,hw,hb] with j hj hj' hu
  intro z hz
  exact hu z (control hn hs hc (h.sets j) (h.origin j) (hf.int j) (h.masks j) hH hj' hj hz)

theorem Flow.minimizers (h : Flow K S C M) (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hf : Close U V) :
    ∃ (Z : ℕ → ℝ × Space n) (R : ℝ), (∀ᶠ j in atTop, ‖Z j‖ ≤ R) ∧
      ∀ j, fit s c (S j) (U j) (M j) (Z j).1 (Z j).2=value s c (S j) (U j) (M j) := by
  choose Z hZ using fun j =>
    attained hn hs hc (h.sets j) (h.origin j) (hf.int j) (h.masks j)
  obtain ⟨R,_,hR⟩ := h.compact hn hs hc hf
  refine ⟨Z,R,?_,hZ⟩
  filter_upwards [hR] with j hj
  exact (hj _ ((hZ j).trans_le (value_le hn hs hc _ _ _ 0 0))).le

end Planar.BEO
