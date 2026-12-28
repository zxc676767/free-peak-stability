import NATest
import FPBase
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NA
open Dimension ND Ref JS HG HI
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

/-- Infimum over all optimal-mean laws, without fixing their peaks. -/
def value (s u v a : ℝ) (A B : Set (Space n)) :=
  sInf {c : ℝ | ∃ g : Space n → ℝ, Law s g ∧ BL.mean g = Center.mu n s ∧
    cost s u v a A B g = c}

def read (s u v : ℝ) (f : Space n → ℝ) := value s u v (M f) (level f u) (level f v)

theorem read_le (hf : Law s f) (hg : Law s g) (he : BL.mean g = Center.mu n s) :
    read s u v f ≤ cost s u v (M f) (level f u) (level f v) g := by
  refine csInf_le ?_ ⟨g,hg,he,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨q,_,_,rfl⟩
  exact cost_nn hf.M_eq.1 .. 

theorem le_read (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hb : ∀ g : Space n → ℝ, Law s g → BL.mean g = Center.mu n s →
      b ≤ cost s u v (M f) (level f u) (level f v) g) : b ≤ read s u v f := by
  obtain ⟨_,_,_,_,_,_,hg,_,he,_⟩ := TD.attained hf hn hs
  refine le_csInf ⟨_,_,hg,he,rfl⟩ ?_
  rintro _ ⟨q,hq,hq',rfl⟩
  exact hb q hq hq'

theorem value_bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (h : Cross s u v (profile s f) (secant s u v f)) :
    |read s u v f - FP.dist s f| ≤ JS.residual s u v f/2 := by
  rw [abs_le]
  constructor
  · suffices FP.dist s f - JS.residual s u v f/2 ≤ read s u v f by linarith
    apply le_read hn hs hf
    intro g hg he
    linarith only [FP.upper (f:=f) hg he,
      (abs_le.mp (cost_bound hn hs hf h hg).2).1]
  · suffices read s u v f - JS.residual s u v f/2 ≤ FP.dist s f by linarith
    apply FP.lower hf hn hs
    intro g hg he
    linarith only [read_le (u:=u) (v:=v) hf hg he,
      (abs_le.mp (cost_bound hn hs hf h hg).2).2]

theorem uniform (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∃ C > 0, ∀ᶠ f in near n s,
      |read s u v f - FP.dist s f| ≤ C * V.errorV s f ∧
      ∀ g, Law s g → |cost s u v (M f) (level f u) (level f v) g - BL.tv f g|
        ≤ C * V.errorV s f := by
  obtain ⟨C,hC,hb⟩ := near_bound hn hs h
  refine ⟨C/2,by positivity,?_⟩
  filter_upwards [near_data n s,near_cross hn hs h,hb] with f hf h₁ h₂
  have he : JS.residual s u v f/2 ≤ C/2 * V.errorV s f := by linarith only [h₂.2.1]
  exact ⟨(value_bound hn hs hf.1 h₁.2.2).trans he,
    fun _ hg => (cost_bound hn hs hf.1 h₁.2.2 hg).2.trans he⟩
end Planar.NA
