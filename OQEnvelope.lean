import OQObserve

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

open NJ NP
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T L : ℕ → Set (Space (m+2))}

variable {k : ℕ} {z : Space (m+2)} {f : Dir (m+2) → ℝ} {E : ℝ}

theorem good_one {W : Dir n → ℝ} (h : Integrable W (σ n)) : Good 1 W := by
  refine ⟨h.1.aemeasurable,fun R => ?_⟩
  simpa only [pow_one] using (integrable_const R).add h.abs

theorem good_two {W : Dir n → ℝ} (h : MemLp W 2 (σ n)) : Good 2 W := by
  refine ⟨h.1.aemeasurable,fun R => ?_⟩
  have hh := (memLp_const R (μ:=σ n) (p:=2)).add h.norm
  have hi := (memLp_two_iff_integrable_sq_norm hh.1).mp hh
  simpa only [Pi.add_apply,Real.norm_eq_abs,sq_abs] using hi

def error (k : ℕ) (X Y Z : Set (Space n)) (z : Space n) (a : ℝ) (f : Dir n → ℝ) :=
  ∫ ω, loss k X Y Z z a f ω ∂σ n

/-- E is a lower bound on the relaxation using arbitrary support
differences on a moving base body. The target lives on the fixed radial
sphere. Only the base and the trace must approximate their targets. -/
def Moving (X : Set (Space (m+2))) (z : Space (m+2)) (k : ℕ)
    (f : Dir (m+2) → ℝ) (E : ℝ) :=
  ∀ c<E, ∃ ε>0, ∀ Y Z W : Set (Space (m+2)), PR.Solid Y → PR.Solid Z → PR.Solid W →
    z∈interior Y → hausdorffDist X Y<ε → error k Y Z W z 1 f<ε → c≤Q Y Z W

/-- Same test with the base held fixed. -/
def Fixed (X : Set (Space (m+2))) (z : Space (m+2)) (k : ℕ)
    (f : Dir (m+2) → ℝ) (E : ℝ) :=
  ∀ c<E, ∃ ε>0, ∀ Z W : Set (Space (m+2)), PR.Solid Z → PR.Solid W →
    error k X Z W z 1 f<ε → c≤Q X Z W

/-- Lower bound tested exclusively on finite ridge energies of genuine
polytopal pairs. Both endpoints are close, and the step is small. -/
def FiniteTest (X : Set (Space (m+2))) (z : Space (m+2)) (k : ℕ)
    (f : Dir (m+2) → ℝ) (E : ℝ) :=
  ∀ c<E, ∃ ε>0, ∀ A B : Set (Space (m+2)), ∀ G : Data A B,
    ∀ a∈Ioo (0:ℝ) ε, ∀ t∈Ioo (0:ℝ) 1, z∈interior (ON.segment A B t) →
    hausdorffDist X A<ε → hausdorffDist X B<ε →
    error k (ON.segment A B t) A B z a f<ε → c≤G.energy a t

theorem Moving.fixed (hx : PR.Solid X) (hz : z∈interior X)
    (h : Moving X z k f E) : Fixed X z k f E := by
  intro c hc
  obtain ⟨ε,he,hb⟩ := h c hc
  exact ⟨ε,he,fun Z W hZ hW => hb X Z W hx hZ hW hz (by rwa [hausdorffDist_self_zero])⟩

theorem centers (hx : PR.Solid X) (hz : z∈interior X)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near X S) :
    ∀ᶠ j in atTop, z∈interior (S j) :=
  (MD.inside hx.compact hx.nonempty hs hS isCompact_singleton (singleton_subset_iff.mpr hz)).mono
    fun _ hj => hj (mem_singleton z)

theorem Near.move (hx : PR.Solid X) (hy : PR.Solid Y) (h : Near X S) (hle : hausdorffDist Y X<ε) :
    ∀ᶠ j in atTop, hausdorffDist Y (S j)<ε := by
  have hf := hausdorffEdist_ne_top_of_nonempty_of_bounded hy.nonempty hx.nonempty
    hy.compact.isBounded hx.compact.isBounded
  filter_upwards [Tendsto.eventually_lt_const (sub_pos.mpr hle) h] with j hj
  exact (hausdorffDist_triangle hf).trans_lt (by linarith only [hj])

end Planar.OQ
